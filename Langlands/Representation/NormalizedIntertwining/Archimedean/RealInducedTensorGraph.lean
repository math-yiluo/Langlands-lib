import Langlands.Representation.NormalizedIntertwining.Archimedean.RealCompactTensorEvaluation
import Langlands.Representation.RealReductive.Vogan.CompactGraphSubquotient

/-! # Subquotients of a finite tensor of real block induction -/
set_option autoImplicit false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear LeviTensor
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

variable {N : ℕ} {B : BlockShape N}
local notation "R" => glReal N
local notation "Mat" => Matrix (Fin N) (Fin N) ℝ

/-- The ambient direction corresponding to a real matrix. -/
def realBlockDirection (a : Mat) : (R).complexLieAlgebra :=
  (1 : ℂ) ⊗ₜ[ℝ] (⟨a, by rw [(generalLinearStructure N).1.2.2.2]; trivial⟩ : (R).lieAlgebra)

/-- Real block upper triangular directions in the complexified Lie algebra. -/
def realUpperDirections (B : BlockShape N) : Set (R).complexLieAlgebra :=
  realBlockDirection '' {a | a.BlockTriangular B.coordinateBlock}

theorem realUpperDirections_span (B : BlockShape N) (U : Submodule ℂ (R).complexLieAlgebra)
    (hp : realUpperDirections B ⊆ U)
    (hk : ∀ γ a, (R).harishChandraPair.IsTangent γ a → a ∈ U) (x : (R).complexLieAlgebra) : x ∈ U := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => exact U.add_mem hx hy
  | tmul z X =>
    have hmat (a : Mat) : a ∈ (R).lieAlgebra := by rw [(generalLinearStructure N).1.2.2.2]; trivial
    let Y : (R).lieAlgebra := ⟨compactPart B X.val, hmat _⟩
    have hy : Y ∈ (R).realKAlgebra := by
      rw [RealReductiveGroup.mem_realKAlgebra, glReal.dagger_apply]
      have h := skewAdjoint.mem_iff.mp (compactPart_mem_skewAdjoint B X.val)
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hu : (1 : ℂ) ⊗ₜ[ℝ] (X-Y) ∈ U := hp ⟨_, blockTriangular_sub_compactPart B X.val, rfl⟩
    have hv := hk _ _ ((R).isPairTangent_maximalCompactOneParameter hy)
    have h := U.smul_mem z (U.add_mem hu hv)
    rwa [← TensorProduct.tmul_add, sub_add_cancel, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h

variable (π π' : Blocks ℝ B) (s s' : Fin B.length → ℂ)
  (F : ModuleRep.{0,0,0} (glReal N).harishChandraPair)
  (i : kFiniteLeviProduct π' →ₗ[ℂ] ↥(kFiniteLeviProduct π) ⊗[ℂ] F.Space)
  (S : Submodule ℂ ((↥(kFiniteLeviProduct π) ⊗[ℂ] F.Space) × ↥(kFiniteLeviProduct π')))

/-- The normalized induction tensored with a pair module. -/
abbrev realInducedTensorModule := (realInducedPairModule π s).tensorProduct F
  (fun _ _ h => (show (glReal N).IsPairTangent _ _ from h).1)

local notation "V" => realInducedTensorModule π s F
local notation "Y" => realInducedPairModule π' s'
local notation "c" => LinearMap.rTensor F.Space (realInducedEvaluation π s)
local notation "d" => realInducedEvaluation π' s'

/-- The coefficient relation at the identity. -/
def realInducedTensorRelation : Submodule ℂ ((V).Space × (Y).Space) :=
  S.comap ((c).prodMap d)

local notation "T" => realInducedTensorRelation π π' s s' F S

theorem mem_realInducedTensorRelation (x : (V).Space) (y : (Y).Space) :
    (x,y) ∈ T ↔ (c x, d y) ∈ S := Iff.rfl

/-- A compact Levi map in a single-valued relation, with the local relation
preserved by block upper derivatives, yields a subquotient of the tensor. -/
def RealInducedTensorGraphStatement [FiniteDimensional ℂ F.Space] : Prop :=
  (∀ q x, i (compactLeviProductRep π' q x) = realLeviTensorAction π F q (i x)) →
  (∀ x, (i x,x) ∈ S) → (∀ x, (0,x) ∈ S → x = 0) →
  (∀ a : Mat, a.BlockTriangular B.coordinateBlock → ∀ x y, (c x,d y) ∈ S →
    (c ((V).lieAction (realBlockDirection a) x), d ((Y).lieAction (realBlockDirection a) y)) ∈ S) →
  (Y).OccursAsSubquotient V

set_option maxHeartbeats 1500000 in
theorem realInducedTensorGraph [FiniteDimensional ℂ F.Space] :
    RealInducedTensorGraphStatement π π' s s' F i S := by
  intro hK hdiag hinj hLie
  have ht (q : leviCompact ℝ B) (x : (Y).Space) :
      (i.comp d) ((Y).groupAction (realCompactLeviMap B q) x) =
        realLeviTensorAction π F q ((i.comp d) x) := by
    rw [LinearMap.comp_apply, realInducedEvaluation_levi, hK, LinearMap.comp_apply]
  obtain ⟨g, hg, he⟩ := realCompactTensorEvaluation π s Y F (i.comp d) ht
  refine ModuleRep.compactGraphSubquotient V Y T (realUpperDirections B) (realUpperDirections_span B)
    ?_ ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩ x y h
    rw [mem_realInducedTensorRelation] at h ⊢
    exact hLie a ha x y h
  · intro y hy
    apply realInducedEvaluation_separates
    intro k
    apply hinj
    have h : ((V).groupAction k 0, (Y).groupAction k y) ∈ T := hy k
    erw [map_zero, mem_realInducedTensorRelation, map_zero] at h
    exact h
  · intro y
    refine ⟨g y, ?_⟩
    intro k
    change (tensorKRepresentation (realInducedPairModule π s).groupAction F.groupAction k (g y),
      (Y).groupAction k y) ∈ T
    rw [← hg, mem_realInducedTensorRelation, show c (g ((Y).groupAction k y)) = i (d ((Y).groupAction k y))
      from LinearMap.congr_fun he _]
    exact hdiag _

#check RealInducedTensorGraphStatement
end Langlands.NormalizedIntertwining.Archimedean
