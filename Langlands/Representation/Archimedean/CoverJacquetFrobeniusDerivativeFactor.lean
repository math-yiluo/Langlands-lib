import Langlands.Analysis.HilbertAdjointFactorization
import Langlands.Representation.Archimedean.CoverCompactRightWordHaar
import Langlands.Representation.Archimedean.CoverJacquetFrobeniusEquivariance
import Langlands.Representation.Archimedean.CoverMinimalCompactHaar
import Langlands.Representation.Archimedean.CoverMinimalInducedLieAction

/-! # Hilbert factorization through compact Frobenius derivatives -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000

noncomputable section

open Function Langlands.Analysis Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped InnerProductSpace

namespace Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 1100] Module.complexToReal NormedSpace.complexToReal

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* G} {hp : IsFiniteCentralCover p}
  {π : IrreducibleUnitaryHilbertRepresentation E (R.coverMaximalCompact p)}
  {P : ParabolicPair R} (d : CoverJacquetEigenquotient R p hp π P)
  [MeasurableSpace E] [BorelSpace E]
  (ν : Measure (R.coverMaximalCompact p)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (μ : Measure E) [μ.IsHaarMeasure] (hP : IsMinimalParabolicPair P)

local notation "K" => R.coverMaximalCompact p
local notation "𝔨" => R.realKAlgebra
local notation "W" => d.inducing.Space
local notation "τ" => d.inducing.action
local notation "H" => Lp W 2 ν
local notation "V" => (R.coverCompactFinitePart p hp π : Type _)
local notation "j" => R.coverCompactFiniteInclusion p hp π
local notation "s" => R.coverCompactFiniteKAction p hp π
local notation "c" => d.frobeniusCompactTest ν μ
local notation "D" => R.coverCompactRightWordDerivative p
local notation "J" => ContinuousMap.toLp (E := W) 2 ν ℂ

/-- The compact Frobenius function viewed in the space of continuous functions. -/
def frobeniusCompactTest : V →ₗ[ℂ] C(K, W) where
  toFun v := ⟨d.compactFrobenius v, d.continuous_compactFrobenius ν μ v⟩
  map_add' v x := ContinuousMap.ext fun k => congrFun (d.compactFrobenius.map_add v x) k
  map_smul' z v := ContinuousMap.ext fun k => congrFun (d.compactFrobenius.map_smul z v) k

theorem frobeniusCompactTest_apply (v : V) (k : K) :
    c v k = d.compactFrobenius v k := rfl

include hP in
/-- The compact Frobenius functions have all compact right derivatives. -/
theorem isSmoothAlong_frobeniusCompactTest (v : V) :
    IsSmoothAlong (R.compactOneParameter p) (c v) := by
  let F := d.frobeniusSectionAt ν μ hP d.normalizedExponent v
  let z := minimalCoverInducedCompactRestrictionEquiv p P hp τ hP d.normalizedExponent F
  have hz : (c v : K → W) = (inducedFamilyToCompactSmooth p hp P τ z).val := by
    funext k
    rw [inducedFamilyToCompactSmooth_apply, minimalCoverInducedCompactRestrictionEquiv_apply]
    exact (d.frobeniusSectionAt_compact ν μ hP d.normalizedExponent v k).symm
  exact hz ▸ (inducedFamilyToCompactSmooth p hp P τ z).property.1

private theorem frobeniusCompactTest_translate (k : K) (v : V) :
    c (s k v) = compactLeftTranslate k⁻¹ (c v) :=
  ContinuousMap.ext fun a => (d.compactFrobenius_translate k a v).symm

variable [CompactSpace (R.coverMaximalCompact p)] [SecondCountableTopology (R.coverMaximalCompact p)]

include hP in
/-- A finite family of Haar `L²` right words of the compact Frobenius function. -/
def frobeniusCompactDerivativeTests {n : ℕ} (word : Fin n → List 𝔨) :
    V →ₗ[ℂ] PiLp 2 (fun _ : Fin n => H) where
  toFun v := WithLp.toLp 2 (fun i => J (D (word i) (c v)))
  map_add' v x := by
    refine PiLp.ext fun i => ?_
    change J (D (word i) (c (v + x))) = J (D (word i) (c v)) + J (D (word i) (c x))
    rw [map_add, R.coverCompactRightWordDerivative_add p hp _ _
      (d.isSmoothAlong_frobeniusCompactTest ν μ hP v)
      (d.isSmoothAlong_frobeniusCompactTest ν μ hP x), map_add]
  map_smul' z v := by
    refine PiLp.ext fun i => ?_
    change J (D (word i) (c (z • v))) = z • J (D (word i) (c v))
    rw [map_smul, R.coverCompactRightWordDerivative_smul p hp z _
      (d.isSmoothAlong_frobeniusCompactTest ν μ hP v), map_smul]

private def normPreservingActionEquiv {A U : Type*} [Group A]
    [NormedAddCommGroup U] [NormedSpace ℂ U] (ρ : A →* (U →L[ℂ] U))
    (hρ : ∀ a x, ‖ρ a x‖ = ‖x‖) (a : A) : U ≃ₗᵢ[ℂ] U where
  toLinearEquiv :=
    { (ρ a).toLinearMap with
      invFun := ρ a⁻¹
      left_inv := fun x => by
        change ρ a⁻¹ (ρ a x) = x
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
      right_inv := fun x => by
        change ρ a (ρ a⁻¹ x) = x
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] }
  norm_map' := hρ a

set_option maxHeartbeats 800000 in
/-- A bound of the original Hilbert norm by finitely many compact derivative tests
gives an adjoint factor whose coordinates intertwine the compact actions. -/
theorem exists_frobeniusCompactDerivativeFactor {n : ℕ} (word : Fin n → List 𝔨)
    (C : ℝ) (hbound : ∀ v, ‖j v‖ ≤ C * ‖d.frobeniusCompactDerivativeTests ν μ hP word v‖) :
    ∃ B : π.Space →L[ℂ] PiLp 2 (fun _ : Fin n => H),
      (∀ v x, ⟪d.frobeniusCompactDerivativeTests ν μ hP word v, B x⟫_ℂ = ⟪j v, x⟫_ℂ) ∧
      ∀ (k : K) x i, B (π.action (k : E) x) i = compactLeftRegular ν k (B x i) := by
  let : T2Space G := R.t2Space
  let : T2Space E := hp.t2Space
  let : T2Space K := inferInstance
  let t := d.frobeniusCompactDerivativeTests ν μ hP word
  let a (k : K) : V ≃ₗ[ℂ] V := LinearMap.GeneralLinearGroup.toLinearEquiv ((s).asGroupHom k)
  let b₁ (k : K) : PiLp 2 (fun _ : Fin n => H) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Fin n => H) :=
    LinearIsometryEquiv.piLpCongrRight 2 fun _ =>
      normPreservingActionEquiv (compactLeftRegular ν) (norm_compactLeftRegular ν) k
  have hnorm (g : E) (x : π.Space) : ‖π.action g x‖ = ‖x‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), π.unitary]
  let b₂ (k : K) : π.Space ≃ₗᵢ[ℂ] π.Space := normPreservingActionEquiv π.action hnorm k
  have ht (k : K) (v : V) : t (a k v) = b₁ k (t v) := by
    refine PiLp.ext fun i => ?_
    change J (D (word i) (c (s k v))) = compactLeftRegular ν k (J (D (word i) (c v)))
    rw [compactLeftRegular_toLp, d.frobeniusCompactTest_translate ν μ,
      R.coverCompactRightWordDerivative_compactLeftTranslate p hp _
        (d.isSmoothAlong_frobeniusCompactTest ν μ hP v)]
  have hj (k : K) (v : V) : j (a k v) = b₂ k (j v) := rfl
  obtain ⟨B, hB, hK⟩ := Langlands.Analysis.exists_equivariant_adjoint_factor t j a b₁ b₂ ht hj C hbound
  exact ⟨B, hB, fun k x i => congrArg (fun y : PiLp 2 (fun _ : Fin n => H) => y i) (hK k x)⟩

end Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient
