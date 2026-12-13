import Langlands.Representation.RealReductive.Vogan.BlockRealLeviLie
import Langlands.Representation.RealReductive.Vogan.ThetaParabolicCenterProjection
import Langlands.Representation.Archimedean.DiagonalEnvelopingProjection

/-!
# Center projection for the paired real block parabolic

In the paired matrix coordinates the center projection is transported
from the block enveloping decomposition. It has the nilradical
congruence for coinduction and the usual diagonal polynomial formula.
-/

open Langlands.Algebra Langlands.Algebra.HarishChandra
open Langlands.GroupScheme.GeneralLinear Langlands.GeneralLinear Langlands.Geometric
open Langlands.Archimedean.Kostant UniversalEnvelopingAlgebra

noncomputable section

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
open private blockRealLeviInclusion_injective
  from Langlands.Representation.RealReductive.Vogan.BlockRealLeviLie

variable {n : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)

local notation "G" => GLProd ℂ (fun _ : Unit => n)
local notation "E" => glRealPairedLieMatrix σ hσ

/-- View the paired matrix coordinates as a matrix Lie algebra at one place. -/
def glRealPairedLieProduct : (glReal n).complexLieAlgebra ≃ₗ⁅ℂ⁆ G where
  toFun X _ := E X
  invFun x := (E).symm (x ())
  left_inv X := (E).symm_apply_apply X
  right_inv x := by funext a; cases a; exact (E).apply_symm_apply _
  map_add' X Y := funext fun _ => map_add E X Y
  map_smul' c X := funext fun _ => map_smul E c X
  map_lie' {X Y} := funext fun _ => (E).map_lie X Y

variable (B : BlockShape n) (e : Fin n → ℤ)
  (Q : VoganThetaParabolic (glReal n))
  (hQ : ∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ X).BlockTriangular (OrderDual.toDual ∘ e))
  (hProjection : ∀ X : Q.lie,
    glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
      blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val))
  (hGrade : ∀ i j, e i = e j ↔ blockIndex B i = blockIndex B j)

local notation "A" => GLProd ℂ (blockRanks B Unit)
local notation "E₁" => glRealPairedLieProduct σ hσ
local notation "D" => blockRealLeviLieEquiv B σ hσ e Q hQ hProjection hGrade
local notation "C𝔤" => LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping E₁)
local notation "C𝔩" => LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping D)
local notation "P" => RelativeEnvelopingDecomposition.centerProjection
  (blockEnvelopingDecomposition B (ι := Unit))

/-- Pull back the block matrix center projection to the actual parabolic. -/
def blockRealCenterProjection :
    (glReal n).envelopingCenter →ₐ[ℂ] Q.levi.group.envelopingCenter :=
  (C𝔩).toAlgHom.comp ((P).comp (C𝔤).toAlgHom)

local notation "p" => blockRealCenterProjection σ hσ B e Q hQ hProjection hGrade

include hQ hProjection in
private theorem parabolic_upperUnit_mem_ambientNilradical
    (hUpper : ∀ i j, blockIndex B i < blockIndex B j → e j < e i)
    (a : Coord (fun _ : Unit => n)) (ha : 0 < blockAdjointWeight B Unit a) :
    (E₁).symm (glBasis ℂ (fun _ : Unit => n) a) ∈ Q.ambientNilradical := by
  obtain ⟨⟨⟩, i, j⟩ := a
  have hij := hUpper i j ((blockAdjointWeight_pos_iff B ⟨(), i, j⟩).mp ha)
  let X := (E₁).symm (glBasis ℂ (fun _ : Unit => n) ⟨(), i, j⟩)
  have hX : E X = Matrix.single i j 1 := by
    change E ((E).symm (glBasis ℂ (fun _ : Unit => n) ⟨(), i, j⟩ ())) = _
    rw [LieEquiv.apply_symm_apply, glBasis_apply, unit, Pi.single_eq_same]
  have hXQ : X ∈ Q.lie := (hQ _).mpr (by
    rw [hX]
    intro r s hrs
    change e r < e s at hrs
    by_cases hri : i = r
    · subst r
      have hjs : j ≠ s := fun h => (not_lt_of_gt hij) (h ▸ hrs)
      simp [hjs]
    · simp [hri])
  let Y : Q.lie := ⟨X, hXQ⟩
  refine ⟨Y, ?_, rfl⟩
  change Q.projection Y = 0
  apply blockRealLeviInclusion_injective Q
  apply (E).injective
  change E (Q.levi.complexInclusion (Q.projection Y)) = E (Q.levi.complexInclusion 0)
  rw [hProjection, map_zero, map_zero]
  change blockDiagonalPart ℂ e (E X) = 0
  rw [hX]
  ext r s
  rw [blockDiagonalPart_apply, Matrix.zero_apply]
  by_cases hh : e r = e s
  · rw [ite_eq_left hh]
    by_cases hri : i = r
    · subst r
      have hjs : j ≠ s := fun h => (ne_of_gt hij) (h ▸ hh)
      simp [hjs]
    · simp [hri]
  · exact ite_eq_right hh

include hQ hProjection in
private theorem map_blockRightIdeal_mem_ambientNilradical
    (hUpper : ∀ i j, blockIndex B i < blockIndex B j → e j < e i)
    {u : UniversalEnvelopingAlgebra ℂ G}
    (hu : u ∈ UniversalEnveloping.positiveWeightRightIdeal
      (glBasis ℂ (fun _ : Unit => n)) (blockAdjointWeight B Unit)) :
    LieEnvelopingEquiv.enveloping (E₁).symm u ∈ generatorRightIdeal Q.ambientNilradical := by
  apply (Submodule.span_le.mpr ?_ : _ ≤
    (generatorRightIdeal Q.ambientNilradical).comap
      (LieEnvelopingEquiv.enveloping (E₁).symm).toLinearMap) hu
  rintro _ ⟨a, ha, v, rfl⟩
  change LieEnvelopingEquiv.enveloping (E₁).symm
    (ι ℂ (glBasis ℂ (fun _ : Unit => n) a) * v) ∈ generatorRightIdeal Q.ambientNilradical
  rw [map_mul, LieEnvelopingEquiv.enveloping_generator]
  exact generator_mul_mem_generatorRightIdeal Q.ambientNilradical
    (parabolic_upperUnit_mem_ambientNilradical σ hσ B e Q hQ hProjection hUpper a ha) _

include hQ hProjection hGrade in
private theorem blockRealLevi_enveloping_chart :
    (LieEnvelopingEquiv.map Q.levi.complexInclusion).comp
        (LieEnvelopingEquiv.enveloping D).toAlgHom =
      (LieEnvelopingEquiv.enveloping (E₁).symm).toAlgHom.comp
        (LieEnvelopingEquiv.map (blockMatrixInclusion B (ι := Unit)).toLieHom) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro X
  change LieEnvelopingEquiv.map Q.levi.complexInclusion
      (LieEnvelopingEquiv.enveloping D (ι ℂ X)) =
    LieEnvelopingEquiv.enveloping (E₁).symm
      (LieEnvelopingEquiv.map (blockMatrixInclusion B (ι := Unit)).toLieHom (ι ℂ X))
  rw [LieEnvelopingEquiv.enveloping_generator, LieEnvelopingEquiv.map_generator,
    LieEnvelopingEquiv.map_generator, LieEnvelopingEquiv.enveloping_generator]
  congr 1
  apply (E₁).injective
  change E₁ (Q.levi.complexInclusion (D X)) = E₁ ((E₁).symm (blockMatrixInclusion B X))
  rw [LieEquiv.apply_symm_apply]
  funext a
  cases a
  exact (blockRealLeviLie B σ hσ e Q hQ hProjection hGrade).1 X

/-- The matrix center projection realizes the nilradical congruence and
agrees with projection to the diagonal Cartan. -/
def BlockRealCenterProjectionStatement : Prop :=
  (∀ i j, blockIndex B i < blockIndex B j → e j < e i) →
  ∀ z : (glReal n).envelopingCenter,
    (z.val - LieEnvelopingEquiv.map Q.levi.complexInclusion (p z).val ∈
        generatorRightIdeal Q.ambientNilradical) ∧
    diagonalCenterPolynomial (fun _ : Unit => n) (C𝔤 z) =
      MvPolynomial.rename (blockDiagonalCoord B)
        (diagonalCenterPolynomial (blockRanks B Unit) ((C𝔩).symm (p z)))

theorem blockRealCenterProjection_eq :
    BlockRealCenterProjectionStatement σ hσ B e Q hQ hProjection hGrade := by
  intro hUpper z
  constructor
  · let z' := C𝔤 z
    have h := (blockEnvelopingDecomposition B (ι := Unit)).sub_centerProjection_mem z'
    rw [blockEnvelopingDecomposition_ideal] at h
    have hmem := map_blockRightIdeal_mem_ambientNilradical σ hσ B e Q hQ hProjection hUpper h
    rw [map_sub] at hmem
    have hchart := AlgHom.congr_fun
      (blockRealLevi_enveloping_chart σ hσ B e Q hQ hProjection hGrade) (P z').val
    change LieEnvelopingEquiv.map Q.levi.complexInclusion (p z).val =
      LieEnvelopingEquiv.enveloping (E₁).symm
        (LieEnvelopingEquiv.map (blockMatrixInclusion B (ι := Unit)).toLieHom (P z').val) at hchart
    rw [← hchart] at hmem
    have hz : LieEnvelopingEquiv.enveloping (E₁).symm z'.val = z.val := by
      change (LieEnvelopingEquiv.enveloping E₁).symm
        ((LieEnvelopingEquiv.enveloping E₁) z.val) = z.val
      exact AlgEquiv.symm_apply_apply _ _
    rwa [hz] at hmem
  · change diagonalCenterPolynomial (fun _ : Unit => n) (C𝔤 z) =
      MvPolynomial.rename (blockDiagonalCoord B)
        (diagonalCenterPolynomial (blockRanks B Unit) ((C𝔩).symm (C𝔩 (P (C𝔤 z)))))
    rw [AlgEquiv.symm_apply_apply]
    exact diagonalCenterPolynomial_blockProjection B (C𝔤 z)

end Langlands.RealReductive
