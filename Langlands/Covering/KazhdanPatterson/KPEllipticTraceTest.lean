import Langlands.Covering.KazhdanPatterson.KPEllipticTraceCharacter
import Langlands.Covering.KazhdanPatterson.KPCompactCharacterTrace
import Langlands.Representation.AffineGeneric.TestFunction
import Langlands.BaseChange.OrbitalIntegralPositivity

/-! # Translated powers of compact characters detecting elliptic orbits -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace Langlands.KazhdanPatterson
open GeneralLinear JacquetLanglands AffineGeneric Filter _root_.Topology HarmonicAnalysis Hecke
  MeasureTheory BaseChange TraceFormula QuotientIntegration
open scoped Classical ComplexOrder
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
namespace EllipticTrace
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
local notation "G" => GeneralLinear (m+1) F

/-- A translate of the power of a compact character, with both tests cuspidal. -/
def IsTranslatedPower (n : ℕ) (φ : SchwartzBruhat G) : Prop :=
  ∃ (H : Subgroup G) (q : G) (f l : SchwartzBruhat G),
    IsOpen (H : Set G) ∧ IsCompact (H : Set G) ∧ H ≤ iwahoriRadical m ∧
    IsKPCharacterTest H f ∧ IsKPCharacterTest H l ∧ (∀ g ∈ H, l g = f g ^ n) ∧
    HasVanishingConstantTerms (f : G → ℂ) ∧ HasVanishingConstantTerms (l : G → ℂ) ∧
    φ = TestFunction.leftTranslate q l

private theorem truncate (H : Subgroup G) (ho : IsOpen (H : Set G)) (hc : IsCompact (H : Set G))
    (η : G → ℂ) (hη : IsLocallyConstant η) (h1 : η 1 = 1)
    (hm : ∀ g ∈ H, ∀ h ∈ H, η (g*h) = η g * η h) :
    ∃ f : SchwartzBruhat G, IsKPCharacterTest H f ∧ ∀ g ∈ H, f g = η g := by
  have hcl := H.isClosed_of_isOpen ho
  have hl : IsLocallyConstant ((H : Set G).indicator η) := by
    rw [IsLocallyConstant.iff_eventually_eq] at hη ⊢
    intro g
    by_cases hg : g ∈ H
    · filter_upwards [ho.mem_nhds hg, hη g] with h hh he
      rw [Set.indicator_of_mem hh, Set.indicator_of_mem (show g ∈ (H : Set G) from hg), he]
    · filter_upwards [hcl.isOpen_compl.mem_nhds hg] with h hh
      rw [Set.indicator_of_notMem (show h ∉ (H : Set G) from hh),
        Set.indicator_of_notMem (show g ∉ (H : Set G) from hg)]
  let f : SchwartzBruhat G := ⟨_,hl,HasCompactSupport.intro' hc hcl
    (fun _ hx => Set.indicator_of_notMem hx _)⟩
  have hi (g) (hg : g ∈ H) : f g = η g := Set.indicator_of_mem (s := (H : Set G)) hg _
  have hz (g) (hg : g ∉ H) : f g = 0 := Set.indicator_of_notMem (s := (H : Set G)) hg _
  refine ⟨f,⟨(hi 1 H.one_mem).trans h1,hz,?_⟩,hi⟩
  intro g hg x
  by_cases hx : x ∈ H
  · rw [hi _ (H.mul_mem hg hx),hi g hg,hi x hx,hm g hg x hx]
  · rw [hz x hx,mul_zero,hz _ (fun h => hx ((H.mul_mem_cancel_left hg).mp h))]

private theorem vanish {H : Subgroup G} {f : SchwartzBruhat G} (hf : IsKPCharacterTest H f)
    (h : ∀ B : BlockShape (m+1), 2 ≤ B.length → ∀ x : G,
      ∃ u ∈ B.unipotentSubgroup F, x*u*x⁻¹ ∈ H ∧ f (x*u*x⁻¹) ≠ 1) :
    HasVanishingConstantTerms (f : G → ℂ) := by
  let _ : MeasurableSpace G := borel _
  have _ : BorelSpace G := ⟨rfl⟩
  intro B hB μ _
  let U := B.unipotentSubgroup F
  constructor
  · intro x y
    let t := (Homeomorph.mulLeft x).trans (Homeomorph.mulRight y)
    have ht : IsClosedEmbedding (fun u : U => t u.val) :=
      t.isClosedEmbedding.comp (B.isClosed_unipotentSubgroup F).isClosedEmbedding_subtypeVal
    exact (f.continuous.comp ht.continuous).integrable_of_hasCompactSupport
      (f.hasCompactSupport.comp_isClosedEmbedding ht)
  intro x y
  obtain ⟨u,hu,hz,hn⟩ := h B hB x
  let a := fun v : U => f (x * (v : G) * y)
  have he : (fun v : U => a (⟨u,hu⟩ * v)) = fun v => f (x*u*x⁻¹) * a v := by
    funext v
    change f (x * (u * v.val) * y) = _
    rw [show x * (u * v.val) * y = x*u*x⁻¹ * (x*v.val*y) by group, hf.2.2 _ hz]
  have hk := integral_mul_left_eq_self (μ := μ) a (⟨u,hu⟩ : U)
  rw [he, integral_const_mul] at hk
  by_contra hne
  exact hn ((mul_eq_right₀ hne).mp hk)

end EllipticTrace
open EllipticTrace

def KPEllipticTraceTestStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (m n : ℕ), n ≠ 0 → ∀ q : GeneralLinear (m+1) F, IsRegularElliptic q →
    ∀ U ∈ 𝓝 q, ∃ φ : SchwartzBruhat (GeneralLinear (m+1) F),
      IsTranslatedPower n φ ∧ tsupport (φ : GeneralLinear (m+1) F → ℂ) ⊆ U ∧
      letI : MeasurableSpace (GeneralLinear (m+1) F) := borel _
      haveI : BorelSpace (GeneralLinear (m+1) F) := ⟨rfl⟩
      ∀ (μ : Measure (GeneralLinear (m+1) F)) [μ.IsHaarMeasure]
        (μq : Measure (glCentralizer q)) [μq.IsHaarMeasure] [μq.IsMulRightInvariant]
        (ν : Measure (LeftQuotient (glCentralizer q))),
        IsCompatible (glCentralizer q) μ μq ν → 0 < orbitalIntegral q ν φ

theorem kpEllipticTraceTest : KPEllipticTraceTestStatement := by
  intro F _ _ _ _ _ m n hn q hq U hU
  let G := GeneralLinear (m+1) F
  have hV : (fun g => q*g) ⁻¹' U ∈ 𝓝 (1 : G) :=
    (continuous_const.mul continuous_id).continuousAt (by simpa using hU)
  obtain ⟨H,η,ho,hc,hH,hsub,hη,h1,hm,ht,hw⟩ :=
    kpEllipticTraceCharacter F m n (by exact_mod_cast hn) q hq _ hV
  obtain ⟨f,hf,hfe⟩ := truncate H ho hc η hη h1 hm
  obtain ⟨l,hl,hle⟩ := truncate H ho hc (fun g => η g ^ n)
    (hη.comp (· ^ n)) (by rw [h1,one_pow]) (by
      intro g hg x hx
      rw [hm g hg x hx,mul_pow])
  refine ⟨TestFunction.leftTranslate q l, ⟨H,q,f,l,ho,hc,hH,hf,hl,?_,?_,?_,rfl⟩,?_,?_⟩
  · intro g hg
    rw [hle g hg, hfe g hg]
  · apply vanish hf
    intro B hB x
    obtain ⟨u,hu,hz,hw'⟩ := hw B hB x
    refine ⟨u,hu,hz,?_⟩
    rw [hfe _ hz]
    exact fun h => hw' (by rw [h,one_pow])
  · apply vanish hl
    intro B hB x
    obtain ⟨u,hu,hz,hw'⟩ := hw B hB x
    exact ⟨u,hu,hz,by rw [hle _ hz]; exact hw'⟩
  · rw [TestFunction.tsupport_eq_support]
    intro g hg
    rw [Function.mem_support, TestFunction.leftTranslate_apply] at hg
    have hh : q⁻¹*g ∈ H := Classical.byContradiction fun hz => hg (hl.2.1 _ hz)
    simpa only [Set.mem_preimage, mul_inv_cancel_left] using hsub hh
  · intro μ hμ μq _ _ ν hν
    let hc' : IsClopen (H : Set G) := ⟨H.isClosed_of_isOpen ho,ho⟩
    let b := TestFunction.leftTranslate q (TestFunction.characteristic hc' hc)
    have he : twistedOrbitFunction (MonoidHom.id _) q (TestFunction.leftTranslate q l) =
        twistedOrbitFunction (MonoidHom.id _) q b := by
      funext y
      induction y using Quotient.inductionOn with
      | h z =>
        change TestFunction.leftTranslate q l (z⁻¹*q*z) = b (z⁻¹*q*z)
        simp only [b,TestFunction.leftTranslate_apply,TestFunction.characteristic_apply]
        by_cases hz : q⁻¹*(z⁻¹*q*z) ∈ (H : Set G)
        · rw [Set.indicator_of_mem hz,hle _ hz,ht,one_pow]
          rw [mul_inv_cancel_left,Units.val_mul,Units.val_mul,Matrix.trace_mul_cycle,
            Units.mul_inv,one_mul]
        · rw [Set.indicator_of_notMem hz,hl.2.1 _ hz]
    rw [orbitalIntegral, twistedOrbitalIntegral, he]
    apply orbitalIntegralPositivity F (m+1) μ hμ b q hq.isRegularSemisimple _ _ μq ν hν
    · intro x
      simp only [b,TestFunction.leftTranslate_apply,TestFunction.characteristic_apply]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    · simp only [b,TestFunction.leftTranslate_apply,TestFunction.characteristic_apply,
        inv_mul_cancel,Set.indicator_of_mem (show (1 : G) ∈ (H : Set G) from H.one_mem)]
      exact zero_lt_one

#check KPEllipticTraceTestStatement
end Langlands.KazhdanPatterson
