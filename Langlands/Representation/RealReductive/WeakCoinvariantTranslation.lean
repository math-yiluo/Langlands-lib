import Langlands.Representation.RealReductive.JacquetWeightAligned
import Langlands.Representation.RealReductive.JacquetWeightTransport
import Langlands.Representation.RealReductive.JacquetWeightFunctional
import Langlands.Representation.RealReductive.StrictCoinvariantEvaluation
import Langlands.Representation.RealReductive.NonnegativeCoinvariantUnitarity

/-! # Weak coinvariant bounds by comparison of translated parameters -/

noncomputable section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Langlands.RealReductive.GKModule

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Algebra.HarishChandra UniversalEnvelopingAlgebra JacquetTranslation
open Langlands.Archimedean
open scoped TensorProduct

universe u v w s
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {R : RealReductiveGroup A G}

local notation "L" => R.complexLieAlgebra

variable (hI : R.IsInnerType) (P : ParabolicPair R) (hP : P.IsMinimal)
  (X : GKModule.{u,v,w} R) (hadm : X.IsAdmissible) (hfg : X.IsFinitelyGenerated)
  (F : GKModule.{u,v,s} R) [FiniteDimensional ℂ F.Space]
  {K : LieSubalgebra ℂ R.complexLieAlgebra} (hK : IsSplitCartan K)
  {I : Type} [Fintype I] (b : Module.Basis I ℂ F.Space) (η : I → K →ₗ[ℂ] ℂ)
  (hb : ∀ i (h : K), F.lieAction h (b i) = η i h • b i)
  (lam : K →ₗ[ℂ] ℂ) (ψ : R.envelopingCenter →ₐ[ℂ] ℂ)
  (hX : HasSpecifiedInfinitesimalCharacter R X.lieAction ψ)
  (hs : X.HasStrictCoinvariants)

variable (χ : R.envelopingCenter →ₐ[ℂ] ℂ)
local notation "M" => X.translation F χ hI

include hadm in
private theorem exists_tensor_weight (θ : R.envelopingCenter → ℂ)
    {H : LieSubalgebra ℂ L} {Y : H} {ξ : H →ₗ[ℂ] ℂ}
    {q : Module.Dual ℂ (X.translation F θ hI).Space}
    (hq : IsCoinvariantWeight (X.translation F θ hI).lieAction Y ξ q) :
    ∃ p, IsCoinvariantWeight (tensorLieAction X.lieAction F.lieAction) Y ξ p := by
  let U := X.tensor F
  have hadmU : U.IsAdmissible := isAdmissibleGKModule_tensor hadm F.compatible.2.1
  have hfin : ∀ v, IsEnvelopingCenterFinite R U.lieAction v :=
    isEnvelopingCenterFinite_of_admissible R U.compatible hadmU
      (fun k z hz => innerTypeEnvelopingCenter A G R hI (k : G) z hz)
  let T : U.Space →ₗ[ℂ] (X.translation F θ hI).Space := generalizedEigenspaceProjection θ hfin
  have ht := U.isIntertwiner_generalizedEigenspaceProjection θ hI hfin
  exact ⟨_, hq.pullback T (fun x => ⟨x.val, generalizedEigenspaceProjection_subtype θ hfin x⟩) ht.2⟩

open private exists_functional from Langlands.Representation.RealReductive.JacquetWeightFunctional

/-- On images of positive split directions under an identification of the
two Cartans, strict positivity for a possible source parameter implies
nonnegativity for the target. -/
def HasTranslationSignComparison (P : ParabolicPair R)
    (H K : LieSubalgebra ℂ R.complexLieAlgebra) (hK : IsSplitCartan K)
    {I : Type} (η : I → K →ₗ[ℂ] ℂ) (lam : K →ₗ[ℂ] ℂ)
    (ψ : R.envelopingCenter →ₐ[ℂ] ℂ) : Prop :=
  ∀ (a : P.splitPart), a ∈ P.closedPositiveChamber → a ≠ 0 →
    ∀ (e : L ≃ₗ⁅ℂ⁆ L), H.map e.toLieHom = K →
    ∀ (Z : K), (Z : L) = e (splitElement P a) →
    ∀ i, highestWeightParameterCharacter hK (lam - η i) = ψ →
      0 < ((lam - η i) Z).re → 0 ≤ (lam Z).re

variable {H : LieSubalgebra ℂ R.complexLieAlgebra} (hH : IsSplitCartan H)
  (H₀ : H) (h₀ : (H₀ : R.complexLieAlgebra) = P.regularComplex)

include hP hadm hfg hb hX hs hH h₀ in
set_option maxHeartbeats 1500000 in
/-- A split eigenvalue on the translated quotient comes from evaluation of the
translated parameter, with strictly positive evaluation before translation.
The two parameters differ by a weight of the finite factor. -/
theorem exists_positive_source_weight
    (htarget : highestWeightParameterCharacter hK lam = χ)
    (hM : HasSpecifiedInfinitesimalCharacter R (M).lieAction χ)
    (a : P.splitPart) (ha : a ∈ P.closedPositiveChamber) (ha0 : a ≠ 0)
    (c : ℂ) (f : Module.Dual ℂ (M).Space) (hf : f ≠ 0) (hk : (M).nilradicalPower P 1 ≤ f.ker)
    (hc : ∀ x, f ((M).lieAction (splitElement P a) x) = c * f x) :
    ∃ (e : L ≃ₗ⁅ℂ⁆ L) (Z : K) (i : I), H.map e.toLieHom = K ∧ (Z : L) = e (splitElement P a) ∧
      highestWeightParameterCharacter hK (lam - η i) = ψ ∧
      0 < ((lam - η i) Z).re ∧ c = lam Z + (P.rho a : ℂ) := by
  have hfd := finiteDimensional_quotient_nilradicalPower_one P X
    (isNilradicalFinitelyGenerated hI P hP X hadm hfg)
  have hadmU : (X.tensor F).IsAdmissible := isAdmissibleGKModule_tensor hadm F.compatible.2.1
  have hadmM : (M).IsAdmissible := isAdmissibleGKModule_generalizedEigenspace R χ hI
    (X.tensor F).compatible hadmU
  have hfdM := finiteDimensional_quotient_nilradicalPower_one P M
    (isNilradicalFinitelyGenerated hI P hP M hadmM (X.isFinitelyGenerated_translation F χ hI hfg))
  have hscalar (z : R.envelopingCenter) (v : (M).Space) : lift ℂ (M).lieAction z.val v = χ z • v :=
    (LinearMap.congr_fun (hM z) v).trans (Module.algebraMap_end_apply _ _ _ _ _)
  obtain ⟨B⟩ := hH.nonempty_weightBasis
  obtain ⟨Y, hY, hd⟩ := exists_isRealRegular_dominant hH H₀
  let D : H := ⟨splitElement P a, split_mem P hH H₀ h₀ a⟩
  have hD : (D : L) = splitElement P a := rfl
  obtain ⟨q, ν, hq, hv, hp, hν⟩ := exists_functional P M hH B H₀ h₀ hd a D hD c f hf hk hc
  have hn := nilradical_le_positive P hH B H₀ h₀ hY hd
  have hrho := rho_split P hH B H₀ h₀ hY hd a D hD
  let Λ := ν - B.rho Y
  have hχ : highestWeightParameterCharacter hH Λ = χ := by
    apply MirrorTensor.central_eq hH hY B (M).lieAction χ _ ν q hq hp hν
    intro v
    apply mem_generalizedEigenspace.mpr
    intro z
    refine ⟨1, ?_⟩
    rw [pow_one, LinearMap.sub_apply, sub_eq_zero]
    exact hscalar z v
  have hadd : Λ + B.rho Y = ν := sub_add_cancel _ _
  have heval : (Λ + B.rho Y) D = c := by rwa [hadd]
  obtain ⟨e, hm, hΛ, hτ, hbasis⟩ := exists_jacquet_identification.{s} hH hK Λ lam (hχ.trans htarget.symm)
  let j := e.ofSubalgebras H K hm
  let τ := j.toLinearEquiv.dualMap
  have hΛ' : τ lam = Λ := hΛ
  obtain ⟨b', hb'⟩ := hbasis F.Space F.lieAction I b η hb
  obtain ⟨p, hp'⟩ := exists_tensor_weight hI X hadm F χ
    (show IsCoinvariantWeight (M).lieAction Y (Λ + B.rho Y) q by
      rw [hadd]
      exact ⟨hq, hp, hν⟩)
  obtain ⟨i, g, hg⟩ := hp'.exists_sub_weight b' (fun i => τ (η i)) hb'
  have hsub : Λ + B.rho Y - τ (η i) = τ (lam - η i) + B.rho Y := by
    rw [map_sub, hΛ', sub_add_eq_add_sub Λ (τ (η i)) (B.rho Y)]
  change IsCoinvariantWeight X.lieAction Y (Λ + B.rho Y - τ (η i)) g at hg
  rw [hsub] at hg
  refine ⟨e, j D, i, hm, congrArg e hD, ?_, ?_, ?_⟩
  · have hgen : ∀ x, x ∈ generalizedEigenspace X.lieAction ψ := by
      intro x
      apply mem_generalizedEigenspace.mpr
      intro z
      refine ⟨1, ?_⟩
      rw [pow_one, LinearMap.sub_apply, hX z, Module.algebraMap_end_apply,
        LinearMap.smul_apply, Module.End.one_apply, sub_self]
    have he := MirrorTensor.central_eq hH hY B X.lieAction ψ hgen _ g hg.ne hg.pos hg.cartan
    rw [add_sub_cancel_right] at he
    exact (hτ _).symm.trans he
  · have ht := HasStrictCoinvariants.lt_re_of_coinvariantWeight X P hs hP hn a ha ha0 D hD hg
    rw [LinearMap.add_apply, hrho, Complex.add_re, Complex.ofReal_re, lt_add_iff_pos_left] at ht
    exact ht
  · rw [← heval, LinearMap.add_apply, hrho, ← hΛ']
    rfl

include hP hadm hfg hb hX hs hH h₀ in
/-- Transfer strict bounds to weak bounds given a sign comparison for weights
on the specified Cartan at conjugates of split elements. -/
theorem hasWeakCoinvariantsAt_translation
    (htarget : highestWeightParameterCharacter hK lam = χ)
    (hM : HasSpecifiedInfinitesimalCharacter R (M).lieAction χ)
    (hsign : HasTranslationSignComparison P H K hK η lam ψ) : (M).HasWeakCoinvariantsAt P := by
  intro f hf hk ν hν a ha ha0
  obtain ⟨e, Z, i, hm, he, hi, hpos, heval⟩ := exists_positive_source_weight hI P hP X hadm hfg F
    hK b η hb lam ψ hX hs χ hH H₀ h₀ htarget hM a ha ha0 (ν a) f hf hk (hν a)
  rw [heval, Complex.add_re, Complex.ofReal_re]
  exact le_add_of_nonneg_left (hsign a ha ha0 e hm Z he i hi hpos)

end Langlands.RealReductive.GKModule
