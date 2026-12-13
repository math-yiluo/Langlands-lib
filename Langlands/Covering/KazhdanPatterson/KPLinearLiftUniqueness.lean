import Langlands.Covering.KazhdanPatterson.KPStarCharacterTransform
import Langlands.Covering.KazhdanPatterson.KPEllipticPowerFibre
import Langlands.Covering.KazhdanPatterson.KPEllipticStarScalarProof
import Langlands.BaseChange.OrdinaryWeylDifferential
import Langlands.BaseChange.TwistedCharacterRegularValues
import Langlands.BaseChange.EllipticDiscreteTraceSeparationProof
import Langlands.JacquetLanglands.LocalValueComparison

/-! # Uniqueness of essentially square-integrable linear lifts -/

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands MeasureTheory HarmonicAnalysis

attribute [local instance] trivialCoefficientAction

/-- Separation on regular elliptic elements whose `n`-th powers remain regular elliptic. -/
theorem kp_separation_of_elliptic_power (F : Type) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    (r n : ℕ) [NeZero n] (hr : 0 < r)
    {W₁ W₂ : Type} [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    (π₁ : Representation ℂ (GeneralLinear r F) W₁) (π₂ : Representation ℂ (GeneralLinear r F) W₂)
    (h₁ : IsAdmissible π₁) (h₂ : IsAdmissible π₂)
    (hi₁ : π₁.IsIrreducible) (hi₂ : π₂.IsIrreducible)
    (he₁ : IsEssentiallySquareIntegrable π₁) (he₂ : IsEssentiallySquareIntegrable π₂) :
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    (∀ x : GeneralLinear r F, IsRegularElliptic x → IsRegularElliptic (x ^ n) →
      ∃ b, HasCharacterValue π₁ h₁ x b ∧ HasCharacterValue π₂ h₂ x b) →
    Nonempty (π₁.Equiv π₂) := by
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  intro h
  let _ : MeasurableSpace (GeneralLinear r F) := borel _
  have _ : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
  let μ : Measure (GeneralLinear r F) := Measure.haar
  have hd : ∀ f : SchwartzBruhat (GeneralLinear r F), IsEllipticSupported f →
      Character.distribution μ π₁ h₁ f = Character.distribution μ π₂ h₂ f := by
    intro f hf
    refine eq_of_hasLocalValue_of_support μ _ _ f fun x hx => ?_
    have he := hf x hx
    obtain ⟨a, ha⟩ := ordinaryRegularSemisimpleCharacterValues_charZero F r π₁ h₁ hi₁ x he.1
    obtain ⟨b, hb⟩ := ordinaryRegularSemisimpleCharacterValues_charZero F r π₂ h₂ hi₂ x he.1
    obtain ⟨U, hU, hxU, hvalU⟩ := ha μ
    obtain ⟨V, hV, hxV, hvalV⟩ := hb μ
    obtain ⟨y, ⟨hy, hyU, hyV⟩, hyn⟩ := exists_kp_elliptic_pow_mem (n := n) he
      ((isOpen_regularElliptic F r).inter (hU.inter hV)) ⟨he, hxU, hxV⟩
    obtain ⟨d, hd₁, hd₂⟩ := h y hy hyn
    have hab : a = b := ((hd₁ μ).unique ⟨U, hU, hyU, hvalU⟩).symm.trans
      ((hd₂ μ).unique ⟨V, hV, hyV, hvalV⟩)
    exact ⟨a, ha μ, hab.symm ▸ hb μ⟩
  obtain ⟨_, e⟩ := ellipticDiscreteTraceSeparation F r hr μ PUnit.{1} (fun _ => W₂) W₁
    (fun _ => π₂) π₁ (fun _ => h₂) h₁ (fun _ => hi₂) hi₁ (fun _ => he₂) he₁
    (fun _ => 1) (fun f hf => by rw [Fintype.sum_unique, one_mul]; exact hd f hf)
  exact e

open NormalizedTwoCocycle.Extension (projection)
open Classification (HasScalarCharacter)

/-- The elliptic character formula for the Steinberg realization of the twisted cover. -/
theorem IsKPCharacterLift.elliptic {F : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    {n : ℕ} [NeZero n] {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
    {H : Fˣ →* Fˣ →* rootsOfUnity n F} {r : ℕ} {c : ℤ}
    {hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F)}
    {ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F}
    {D : LocalSplitData (projection ((steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul
      (determinantTwist H c)))}
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {πt : Representation ℂ ((steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul
      (determinantTwist H c)).Extension V}
    {π : Representation ℂ (GeneralLinear r F) W} {ω : Fˣ →* ℂˣ}
    (h : IsKPCharacterLift hn (steinbergKPCocycle hc ψ n hn hA H 0) H c D ε πt π)
    (hζ : (primitiveRoots n F).Nonempty)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (hr : 0 < r) (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y)
    (hω : HasScalarCharacter π GeneralLinear.scalar ω) (htr : ∀ z : rootsOfUnity n F, ω z = 1)
    {x : GeneralLinear r F} (hx : IsRegularElliptic (x ^ n)) :
    let K := steinbergKPCocycle hc ψ n hn hA H 0
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    ∀ {ht : IsAdmissible πt} {hp : IsAdmissible π} {a b : ℂ},
      HasCharacterValue πt ht (kpTwistedStarMap hn K H c x) a → HasCharacterValue π hp x b →
      (kpWeylDiscriminantFactor (x ^ n) : ℂ) * a =
        ((kpCharacterLiftConstant F r n c)⁻¹ : ℂ) * ((n : ℂ) * (kpWeylDiscriminantFactor x * b)) := by
  exact h.elliptic_of_star hζ hr hω htr hx
    (kpEllipticStarScalar F n hζ hn hA H hH r hr c hc ψ hψ x hx)

/-- Zou's Remark 3.3 for essentially square-integrable linear lifts of the full group. -/
theorem kpLinearLiftUniqueness : KPLinearLiftUniquenessStatement := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH r hr c hc ψ hψ K G D ε V _ _ πt
    W₁ _ _ π₁ W₂ _ _ π₂ ω₁ ω₂ he₁ hω₁ ht₁ he₂ hω₂ ht₂ hl₁ hl₂
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  have ⟨_, _, hi₁, ht, h₁, hv₁⟩ := hl₁
  have ⟨_, _, hi₂, _, h₂, hv₂⟩ := hl₂
  refine kp_separation_of_elliptic_power F r n hr π₁ π₂ h₁ h₂ hi₁ hi₂ he₁ he₂ ?_
  intro x hx hxn
  obtain ⟨a, b, ha, hb, _⟩ := hv₁ x hxn.1
  obtain ⟨_, d, _, hd, _⟩ := hv₂ x hxn.1
  have eq₁ := hl₁.elliptic hζ hH hr hψ hω₁ ht₁ hxn ha (hb x rfl)
  have eq₂ := hl₂.elliptic hζ hH hr hψ hω₂ ht₂ hxn ha (hd x rfl)
  have hc' : (kpCharacterLiftConstant F r n c : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (kpCharacterLiftConstant_pos F r n c).ne'
  have hd' : (kpWeylDiscriminantFactor x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (kpWeylDiscriminantFactor_pos hx.1).ne'
  have hbd : b x = d x := mul_left_cancel₀ hd' (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n))
    (mul_left_cancel₀ (inv_ne_zero hc') (eq₁.symm.trans eq₂)))
  exact ⟨b x, hb x rfl, hbd.symm ▸ hd x rfl⟩

end Langlands.KazhdanPatterson
