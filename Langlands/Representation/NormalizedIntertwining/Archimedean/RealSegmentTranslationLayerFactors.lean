import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationLayer
import Langlands.Representation.RealReductive.Vogan.BlockRealInfinitesimalParameter

/-!
# Diagonal weights of subquotients of a translation layer

The scalar central character of a finite-dimensional factor is computed by a
lowest-weight covector. A finite elimination argument detects its weight in
the exterior tensor coordinates even when the factor is a proper subquotient.
-/

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open Langlands.GeneralLinear Langlands.Geometric Langlands.Archimedean.Kostant
open JacquetTranslation UniversalEnvelopingAlgebra

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open private translationWeightForm_single from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationParabolicLine
open private covector_diagonal_basis from Langlands.Representation.Archimedean.MatrixLeviLowestWeight

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem weight_of_subquotient {J A S V : Type*} [Finite J]
    [AddCommGroup S] [Module ℂ S] [AddCommGroup V] [Module ℂ V]
    (i : S →ₗ[ℂ] (J → ℂ)) (hi : Function.Injective i)
    (q : S →ₗ[ℂ] V) (hq : Function.Surjective q)
    (f : Module.Dual ℂ V) (hf : f ≠ 0) (w : A → ℂ) (u : J → A → ℂ)
    (h : ∀ a x, ∃ y, (∀ j, i y j = u j a * i x j) ∧ f (q y) = w a * f (q x)) :
    ∃ j, ∀ a, w a = u j a := by
  classical
  let _ := Fintype.ofFinite J
  by_contra! hne
  have step (s : Finset J) : ∃ x, f (q x) ≠ 0 ∧ ∀ j ∈ s, i x j = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      have hn : ∃ v, f v ≠ 0 := by
        by_contra! he
        exact hf (LinearMap.ext he)
      obtain ⟨v, hv⟩ := hn
      obtain ⟨x, rfl⟩ := hq v
      exact ⟨x, hv, by simp⟩
    | @insert j s _ ih =>
      obtain ⟨x, hx, hz⟩ := ih
      obtain ⟨a, ha⟩ := hne j
      obtain ⟨y, hy, he⟩ := h a x
      refine ⟨y - u j a • x, ?_, ?_⟩
      · rw [map_sub, map_smul, map_sub, map_smul, he, smul_eq_mul, ← sub_mul]
        exact mul_ne_zero (sub_ne_zero.mpr ha) hx
      · intro k hk
        rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hy]
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact sub_self _
        · simp [hz k hk]
  obtain ⟨x, hx, hz⟩ := step Finset.univ
  have hzero : x = 0 := hi (by ext j; rw [map_zero]; exact hz j (Finset.mem_univ _))
  exact hx (by simp [hzero])

variable {n p m : ℕ} (e : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
  (he : ∀ i, e (σ i) = -e i) (Q : VoganThetaParabolic (glReal n))
  (hQ : ∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ X).BlockTriangular (OrderDual.toDual ∘ e))
  (hProjection : ∀ X : Q.lie,
    glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
      blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val))
  (B : BlockShape n) (r : ℤ)

local notation "L" => realSegmentTranslationLayerModule (p := p) (m := m) e σ hσ he Q hQ hProjection r
local notation "d" => realSegmentTranslationParabolicDiagonal e σ hσ Q hQ
local notation "N" => blockRanks B Unit
local notation "A" => DiagonalCoordinate (blockRanks B Unit)
local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (GLProd ℂ N))
local notation "J" => {v : TranslationTensorIndex n p m // realSegmentTranslationHeight e v = (r : ℝ)}

variable {S V : Type*} [AddCommGroup S] [Module ℂ S] [AddCommGroup V] [Module ℂ V]

/-- On each factor, allow a scalar shift on the diagonal unit of each block.
The two maps present a subquotient and the lifting condition expresses
compatibility of its actions with the diagonal units. -/
def RealSegmentTranslationLayerFactorsStatement
    [FiniteDimensional ℂ V] [Nontrivial V]
    (c : Fin B.length → ℂ) (π : GLProd ℂ N →ₗ⁅ℂ⁆ Module.End ℂ V) (χ : Z →ₐ[ℂ] ℂ)
    (i : S →ₗ[ℂ] (L).Space) (q : S →ₗ[ℂ] V) : Prop :=
  Function.Injective i → Function.Surjective q →
  (∀ a : A, ∀ x, ∃ y, i y = (L).lieAction (d (Pi.single (B.index a.1.2 a.2) 1)) (i x) ∧
    q y = π (glBasis ℂ N ⟨a.1, a.2, a.2⟩) (q x) - c a.1.2 • q x) →
  (∀ z : Z, lift ℂ π z = χ z • 1) →
  ∃ (v : J) (μ : ∀ a : Unit × Fin B.length, Fin (B.size a.2) → ℂ),
    (∀ a, Monotone fun j => (μ a j).re) ∧
    (∀ a j, μ a j = c a.2 + (translationIndexWeight v.val (B.index a.2 j) : ℂ)) ∧
    χ = matrixLeviDiagonalCharacter N μ

theorem realSegmentTranslationLayerFactors
    [FiniteDimensional ℂ V] [Nontrivial V]
    (c : Fin B.length → ℂ) (π : GLProd ℂ N →ₗ⁅ℂ⁆ Module.End ℂ V) (χ : Z →ₐ[ℂ] ℂ)
    (i : S →ₗ[ℂ] (L).Space) (q : S →ₗ[ℂ] V) :
    RealSegmentTranslationLayerFactorsStatement e σ hσ he Q hQ hProjection B r c π χ i q := by
  intro hi hq hLift hχ
  obtain ⟨μ, f, hf, hMono, hDiag, hμ⟩ := matrixLeviLowestWeight N π χ hχ
  let E := realSegmentTranslationLayerCoordinates (p := p) (m := m) e r
  have hw := weight_of_subquotient (E.toLinearMap.comp i) (E.injective.comp hi) q hq f hf
    (fun a : A => μ a.1 a.2 - c a.1.2)
    (fun (v : J) (a : A) => (translationIndexWeight v.val (B.index a.1.2 a.2) : ℂ)) (by
      intro a x
      obtain ⟨y, hy, heq⟩ := hLift a x
      refine ⟨y, ?_, ?_⟩
      · intro v
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hy]
        exact ((realSegmentTranslationLayer (p := p) (m := m) e σ hσ he Q hQ hProjection r).2
          _ (i x) v).trans (by rw [translationWeightForm_single])
      · rw [heq, map_sub, map_smul, covector_diagonal_basis N π f μ hDiag a, smul_eq_mul, sub_mul])
  obtain ⟨v, hv⟩ := hw
  refine ⟨v, μ, hMono, fun a j => ?_, hμ⟩
  exact (sub_eq_iff_eq_add'.mp (hv ⟨a, j⟩))

#check RealSegmentTranslationLayerFactorsStatement
end Langlands.NormalizedIntertwining.Archimedean
