import Langlands.Covering.KazhdanPatterson.KPScaledPowerImage
import Langlands.Covering.KazhdanPatterson.KPEllipticTraceTest

/-! # Two compact character tests at scales related by the degree -/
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
open private radical_nhds nonzero_near character_choice small_smul smallGroup
  scaledDifference coord_mem coord_mul from Langlands.Covering.KazhdanPatterson.KPEllipticTraceCharacter
open private truncate vanish from Langlands.Covering.KazhdanPatterson.KPEllipticTraceTest

/-- A translate of the source test of a power map between two small groups. -/
def IsScaledTest (n : ℕ) (W : Set G) (φ : SchwartzBruhat G) : Prop :=
  ∃ (H J : Subgroup G) (q : G) (l f : SchwartzBruhat G),
    IsOpen (H : Set G) ∧ IsCompact (H : Set G) ∧ (H : Set G) ⊆ W ∧ H ≤ iwahoriRadical m ∧
    IsOpen (J : Set G) ∧ IsCompact (J : Set G) ∧ J ≤ iwahoriRadical m ∧
    (fun x : G => x^n) '' (H : Set G) = (J : Set G) ∧
    IsKPCharacterTest H l ∧ IsKPCharacterTest J f ∧ (∀ x ∈ H, l x = f (x^n)) ∧
    HasVanishingConstantTerms (l : G → ℂ) ∧ HasVanishingConstantTerms (f : G → ℂ) ∧
    φ = TestFunction.leftTranslate q l

private theorem scaled_characters (q : G) (hq : IsRegularElliptic q) :
    ∃ η : Matrix (Fin (m+1)) (Fin (m+1)) F → ℂ, IsLocallyConstant η ∧
    ∀ᶠ t : F in 𝓝 0, t ≠ 0 → ∃ (H : Subgroup G) (f : SchwartzBruhat G),
      (H : Set G) = {g : G | IsIwahoriRadical (scaledDifference t g)} ∧
      IsOpen (H : Set G) ∧ IsCompact (H : Set G) ∧ H ≤ iwahoriRadical m ∧
      IsKPCharacterTest H f ∧ HasVanishingConstantTerms (f : G → ℂ) ∧
      (∀ g ∈ H, f g = η (scaledDifference t g)) ∧
      ∀ g ∈ H, Matrix.trace (q*g).val = Matrix.trace q.val → f g = 1 := by
  let M := Matrix (Fin (m+1)) (Fin (m+1)) F
  let R := {X : M | IsIwahoriRadical X}
  have hR : R ∈ 𝓝 (0 : M) := radical_nhds
  obtain ⟨z,hz,hz0⟩ := nonzero_near (kpEllipticTraceDirections F m q hq R hR)
  obtain ⟨ψ,hψ,hzψ⟩ := character_choice 1 (by simp) z hz0
  let L := fun X : M => Matrix.trace (q.val * X)
  have hc : Continuous L := (continuous_const.mul continuous_id).matrix_trace
  have hsmall : {X : M | ψ (L X) = 1} ∈ 𝓝 (0 : M) := by
    exact hc.continuousAt (x := 0) (U := {z : F | ψ z = 1}) (by
      change ∀ᶠ y in 𝓝 (L 0), ψ y = 1
      simpa [L] using hψ.eventually_eq (0 : F))
  refine ⟨ψ ∘ L,hψ.comp_continuous hc,?_⟩
  filter_upwards [small_smul hR,small_smul hsmall] with t hs hs' ht
  let H := smallGroup t ht hs
  let η := fun g : G => ψ (L (scaledDifference t g))
  have hH : H ≤ iwahoriRadical m := fun _ hg => coord_mem ht hs hg
  have hcoord : Continuous (scaledDifference (m := m) t) := by unfold scaledDifference; fun_prop
  have ho : IsOpen (H : Set G) := by
    refine Subgroup.isOpen_of_mem_nhds H (g := 1) ?_
    exact hcoord.continuousAt (x := 1) (U := R) (by simpa [scaledDifference] using hR)
  have hcompact := isCompact_iwahoriRadical.of_isClosed_subset (H.isClosed_of_isOpen ho) hH
  have hm : ∀ g ∈ H, ∀ u ∈ H, η (g*u) = η g * η u := by
    intro g hg u hu
    have hg' : IsIwahoriRadical (scaledDifference t g) := hg
    have hu' : IsIwahoriRadical (scaledDifference t u) := hu
    have he : ψ (L (scaledDifference t g * (u.val-1))) = 1 := by
      have h := hs' _ (hg'.isIwahoriOrder.mul_radical hu')
      change ψ (L (t • (scaledDifference t g * scaledDifference t u))) = 1 at h
      rwa [← mul_smul_comm,show t • scaledDifference t u = u.val-1 by rw [scaledDifference,smul_inv_smul₀ ht]] at h
    unfold η
    rw [coord_mul]
    have hadd : ∀ A B : M, L (A+B) = L A + L B := fun _ _ => by simp [L,mul_add]
    rw [hadd,hadd,AddChar.map_add_eq_mul,he,mul_one,AddChar.map_add_eq_mul]
  obtain ⟨f,hf,hfe⟩ := truncate H ho hcompact η (hψ.comp_continuous (hc.comp hcoord))
    (by simp [η,L,scaledDifference]) hm
  refine ⟨H,f,rfl,ho,hcompact,hH,hf,?_,hfe,?_⟩
  · apply vanish hf
    intro B hB x
    obtain ⟨X,hX,hL,hD⟩ := hz B hB x
    obtain ⟨u,hu,he⟩ := hD t
    have he' : scaledDifference t (x*u*x⁻¹) = X := by rw [scaledDifference,he,add_sub_cancel_left,inv_smul_smul₀ ht]
    have hmem : x*u*x⁻¹ ∈ H := show IsIwahoriRadical (scaledDifference t (x*u*x⁻¹)) from he'.symm ▸ hX
    refine ⟨u,hu,hmem,?_⟩
    rw [hfe _ hmem]
    simpa only [η,he',L,hL,pow_one] using hzψ
  · intro g hg htr
    rw [hfe g hg]
    rw [Units.val_mul] at htr
    simp [η,L,scaledDifference,mul_sub,Matrix.trace_sub,htr]

end EllipticTrace
open EllipticTrace
open private EllipticTrace.nonzero_near from Langlands.Covering.KazhdanPatterson.KPEllipticTraceCharacter

def KPScaledTraceTestStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (m n : ℕ), n ≠ 0 → ∀ q : GeneralLinear (m+1) F, IsRegularElliptic q →
    ∀ W ∈ 𝓝 (1 : GeneralLinear (m+1) F), ∀ U ∈ 𝓝 q, ∃ φ : SchwartzBruhat (GeneralLinear (m+1) F),
      IsScaledTest n W φ ∧ tsupport (φ : GeneralLinear (m+1) F → ℂ) ⊆ U ∧
      letI : MeasurableSpace (GeneralLinear (m+1) F) := borel _
      haveI : BorelSpace (GeneralLinear (m+1) F) := ⟨rfl⟩
      ∀ (μ : Measure (GeneralLinear (m+1) F)) [μ.IsHaarMeasure]
        (μq : Measure (glCentralizer q)) [μq.IsHaarMeasure] [μq.IsMulRightInvariant]
        (ν : Measure (LeftQuotient (glCentralizer q))),
        IsCompatible (glCentralizer q) μ μq ν → 0 < orbitalIntegral q ν φ

theorem kpScaledTraceTest : KPScaledTraceTestStatement := by
  intro F _ _ _ _ _ m n hn q hq W hW U hU
  let G := GeneralLinear (m+1) F
  have hV : (fun g => q*g) ⁻¹' U ∈ 𝓝 (1 : G) :=
    (continuous_const.mul continuous_id).continuousAt (by simpa using hU)
  obtain ⟨η,hη,hφ⟩ := scaled_characters q hq
  have hn' : (n : F) ≠ 0 := by exact_mod_cast hn
  have ht : Tendsto (fun t : F => (n : F)*t) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun t : F => (n : F)*t) := by fun_prop
    simpa only [mul_zero] using hc.tendsto 0
  obtain ⟨s,⟨h₁,h₂,h₃,h₄⟩,hs⟩ := EllipticTrace.nonzero_near (hφ.and ((ht.eventually hφ).and
    ((kpScaledPowerImage F m n hn' η hη).and (small_scaled (inter_mem hW hV)))))
  obtain ⟨H,l,hH,ho,hc,hi,hl,hvl,hle,hlq⟩ := h₁ hs
  obtain ⟨J,f,hJ,hjo,hjc,hji,hf,hvf,hfe,_⟩ := h₂ (mul_ne_zero hn' hs)
  obtain ⟨him,he⟩ := h₃ hs
  have hpow : (fun x : G => x^n) '' (H : Set G) = (J : Set G) := by rw [hH,hJ]; exact him
  have hsub (x : G) (hx : x ∈ H) : x ∈ W ∩ (fun g => q*g) ⁻¹' U :=
    h₄ hs x (Set.ext_iff.mp hH x |>.mp hx)
  refine ⟨TestFunction.leftTranslate q l,⟨H,J,q,l,f,ho,hc,fun x hx => (hsub x hx).1,hi,hjo,hjc,hji,
    hpow,hl,hf,?_,hvl,hvf,rfl⟩,?_,?_⟩
  · intro x hx
    have hx' : x^n ∈ (J : Set G) := by rw [← hpow]; exact ⟨x,hx,rfl⟩
    rw [hle _ hx,hfe _ hx']
    apply Eq.symm
    apply he x
    change x ∈ (H : Set G) at hx
    rw [hH] at hx
    exact hx
  · rw [TestFunction.tsupport_eq_support]
    intro g hg
    rw [Function.mem_support, TestFunction.leftTranslate_apply] at hg
    have hh : q⁻¹*g ∈ H := Classical.byContradiction fun hz => hg (hl.2.1 _ hz)
    simpa only [Set.mem_preimage, mul_inv_cancel_left] using (hsub _ hh).2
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
        · rw [Set.indicator_of_mem hz,hlq _ hz]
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

#check KPScaledTraceTestStatement
end Langlands.KazhdanPatterson
