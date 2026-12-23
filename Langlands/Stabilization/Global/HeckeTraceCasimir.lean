import Langlands.Stabilization.Spectral.CasimirCocharacter
import Langlands.Stabilization.Global.HeckeCasimir

/-! # Trace forms for signed adelic Casimirs -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct ComplexOrder
open Langlands.GroupScheme Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Algebra.HarishChandra Langlands.Algebra.LieCasimir
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open scoped Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Stabilization.Spectral

namespace CartanCasimir

local notation "K" => (ULift ℂ : Type)

theorem complexMatrix_lie {I : Type} [Fintype I] [DecidableEq I]
    {G : Langlands.GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    (ρ : MatrixRepresentation G I) (x y : Additive (lieKernel G K)) :
    complexMatrix ρ ⁅x, y⁆ =
      complexMatrix ρ x * complexMatrix ρ y - complexMatrix ρ y * complexMatrix ρ x := by
  let f : Matrix I I K →+* Matrix I I ℂ := ULift.ringEquiv.toRingHom.mapMatrix
  change f (ρ.kernelDifferential K ⁅x, y⁆) = f _ * f _ - f _ * f _
  rw [MatrixRepresentation.kernelDifferential_commutator, map_sub, map_mul, map_mul]

theorem of_trace_sum {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {H : LieSubalgebra ℂ L} {n : ℕ} (b : Module.Basis (Fin n) ℂ H) (hH : IsSplitCartan H)
    {P : Type*} [Fintype P] {I : P → Type*} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
    (c : P → ℂ) (hc : ∀ v, 0 ≤ c v)
    (T : ∀ v, L → Matrix (I v) (I v) ℂ)
    (hlie : ∀ v x y, T v ⁅x, y⁆ = T v x * T v y - T v y * T v x)
    (hr : ∀ v i, RealWeights (T v (b i).val).toLin')
    (B : LinearMap.BilinForm ℂ L) (hB : B.Nondegenerate)
    (he : ∀ x y, B x y = ∑ v, c v * Matrix.trace (T v x * T v y)) :
    ∃ D : CartanCasimir H, D.element.val = casimir B hB ∧ D.Nonnegative b := by
  have hS : B.IsSymm := by
    constructor
    intro x y
    rw [he, he]
    exact Finset.sum_congr rfl fun v _ => by rw [Matrix.trace_mul_comm]
  have hI (x y z : L) : B ⁅x, y⁆ z = B x ⁅y, z⁆ := by
    rw [he, he]
    apply Finset.sum_congr rfl
    intro v _
    rw [hlie, hlie, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm (T v y), Matrix.mul_assoc]
  let D := ofInvariant B hB hS hI hH
  refine ⟨D, rfl, D.nonnegative_of_trace_sum b c hc (fun v i => T v (b i).val) ?_ hr
    (fun i j => he _ _)⟩
  intro v i j _
  let := hH.isLieAbelian
  have hz : ⁅(b i).val, (b j).val⁆ = 0 :=
    congrArg Subtype.val (trivial_lie_zero H H (b i) (b j))
  have h0 : T v 0 = 0 := by
    have h := hlie v 0 0
    rwa [lie_zero, sub_self] at h
  apply sub_eq_zero.mp
  rw [← hlie, hz, h0]

end CartanCasimir

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {m : ℕ}

local notation "Place" => ArchimedeanGL.ComplexifiedPlace F
open scoped Classical

/-- A single nondegenerate weighted trace form for the signed squares,
expressed using algebraic representations at the complexified places. -/
def AdelicTwist.HasTraceCasimir (D : AdelicTwist F G)
    (Z : Fin m → smoothModel F D.dim) (J : Finset (Fin m)) : Prop :=
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := smoothChartedSpace F G D.smooth
  letI := smoothLieGroup F G D.smooth
  letI : LieGroup 𝓘(ℝ, smoothModel F D.dim) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  let L := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, smoothModel F D.dim) (InfiniteAdelicGroupPoints F G)
  letI : FiniteDimensional ℂ L := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] smoothModel F D.dim))
  ∃ (B : LinearMap.BilinForm ℂ L) (hB : B.Nondegenerate) (c : Place → ℂ) (n : Place → ℕ)
    (ρ : ∀ v, MatrixRepresentation (complexifiedPlaceGroup F G v) (Fin (n v))),
    (∀ v, 0 ≤ c v) ∧ casimir B hB = signedSquares D.smooth Z J ∧
    ∀ x y, B x y = ∑ v, c v * Matrix.trace
      (CartanCasimir.complexMatrix (ρ v) (complexifiedTangentCoordinates F D.smooth x v) *
       CartanCasimir.complexMatrix (ρ v) (complexifiedTangentCoordinates F D.smooth y v))

theorem AdelicTwist.HasTraceCasimir.hasCartanCasimir {D : AdelicTwist F G}
    {Z : Fin m → smoothModel F D.dim} {J : Finset (Fin m)}
    (ht : D.HasTraceCasimir Z J) : D.HasCartanCasimir Z J := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G D.smooth
  let := smoothLieGroup F G D.smooth
  let : LieGroup 𝓘(ℝ, smoothModel F D.dim) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  let L := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, smoothModel F D.dim) (InfiniteAdelicGroupPoints F G)
  let : FiniteDimensional ℂ L := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] smoothModel F D.dim))
  obtain ⟨B, hB, c, n, ρ, hc, he, hform⟩ := ht
  intro H r b hH hb
  rw [← he]
  apply CartanCasimir.of_trace_sum b hH c hc
    (fun v (x : L) => CartanCasimir.complexMatrix (ρ v)
      (complexifiedTangentCoordinates F D.smooth x v)) _ _ B hB hform
  · intro v x y
    rw [complexifiedTangentCoordinates_lie]
    exact CartanCasimir.complexMatrix_lie _ _ _
  · intro v i
    obtain ⟨χ, hχ⟩ := hb i v
    rw [hχ]
    exact CartanCasimir.realWeights_cocharacter _ _

end Langlands.Stabilization.Spectral
