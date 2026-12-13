import Langlands.Representation.RealReductive.Vogan.BlockRealThetaParabolic
import Langlands.Representation.Archimedean.BlockEnvelopingProjection

/-!
# The complex Levi in real block coordinates

The Levi of the paired real parabolic has complex Lie algebra the
product of the diagonal matrix algebras. The inclusion and projection
are the corresponding block matrix operations.
-/

open Langlands.GroupScheme.GeneralLinear Langlands.GeneralLinear Langlands.Geometric
open Langlands.Archimedean.Kostant

noncomputable section

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (B : BlockShape n)

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "A" => GLProd ℂ (blockRanks B Unit)

private abbrev singlePlaceBlockInclusion : A →ₐ[ℂ] M :=
  (Pi.evalAlgHom ℂ (fun _ : Unit => M) ()).comp (blockMatrixInclusion B)

variable (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ) (e : Fin n → ℤ)
  (Q : VoganThetaParabolic (glReal n))
  (hQ : ∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ X).BlockTriangular (OrderDual.toDual ∘ e))
  (hProjection : ∀ X : Q.lie,
    glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
      blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val))
  (hGrade : ∀ i j, e i = e j ↔ blockIndex B i = blockIndex B j)

local notation "E" => glRealPairedLieMatrix σ hσ
local notation "J" => singlePlaceBlockInclusion B

include hGrade in
private theorem singlePlaceBlockInclusion_offBlock (x : A) (i j : Fin n) (h : e i ≠ e j) :
    J x i j = 0 := by
  obtain ⟨⟨a, i⟩, rfl⟩ := B.indexEquiv.surjective i
  obtain ⟨⟨b, j⟩, rfl⟩ := B.indexEquiv.surjective j
  change blockMatrixInclusion B x () (B.index a i) (B.index b j) = 0
  apply blockMatrixInclusion_apply_index_ne
  intro hab
  apply h
  exact (hGrade _ _).mpr (show blockIndex B (B.index a i) = blockIndex B (B.index b j) by
    simpa only [blockIndex_index] using hab)

include hGrade in
private theorem singlePlaceBlockInclusion_blockDiagonal (x : A) :
    blockDiagonalPart ℂ e (J x) = J x := by
  ext i j
  rw [blockDiagonalPart_apply]
  split
  · rfl
  · exact (singlePlaceBlockInclusion_offBlock B e hGrade x i j ‹e i ≠ e j›).symm

include hQ hGrade in
private theorem singlePlaceBlockInclusion_mem_lie (x : A) : (E).symm (J x) ∈ Q.lie := by
  apply (hQ _).mpr
  rw [LieEquiv.apply_symm_apply]
  intro i j hij
  exact singlePlaceBlockInclusion_offBlock B e hGrade x i j (ne_of_lt hij)

private def blockRealLeviFactorMap : A →ₗ⁅ℂ⁆ Q.levi.group.complexLieAlgebra :=
  Q.projection.comp
    { toLinearMap := ((E).symm.toLinearEquiv.toLinearMap.comp (J).toLinearMap).codRestrict
        Q.lie.toSubmodule (singlePlaceBlockInclusion_mem_lie B σ hσ e Q hQ hGrade)
      map_lie' := fun {x y} => Subtype.ext (by
        change (E).symm (J ⁅x, y⁆) = ⁅(E).symm (J x), (E).symm (J y)⁆
        rw [← LieEquiv.map_lie]
        exact congrArg (E).symm (LieHom.map_lie (J).toLieHom x y)) }

include hProjection in
private theorem blockRealLeviFactorMap_matrix (x : A) :
    E (Q.levi.complexInclusion (blockRealLeviFactorMap B σ hσ e Q hQ hGrade x)) = J x := by
  let y : Q.lie := ⟨(E).symm (J x), singlePlaceBlockInclusion_mem_lie B σ hσ e Q hQ hGrade x⟩
  change E (Q.levi.complexInclusion (Q.projection y)) = J x
  rw [hProjection]
  change blockDiagonalPart ℂ e (E ((E).symm (J x))) = J x
  rw [LieEquiv.apply_symm_apply, singlePlaceBlockInclusion_blockDiagonal B e hGrade]

private theorem blockRealLeviInclusion_injective : Function.Injective Q.levi.complexInclusion := by
  intro x y heq
  have h : Q.leviToLie x = Q.leviToLie y := Subtype.ext heq
  have hp := congrArg Q.projection h
  change Q.projection ⟨Q.levi.complexInclusion x, _⟩ =
    Q.projection ⟨Q.levi.complexInclusion y, _⟩ at hp
  simpa only [Q.projectionOnLevi] using hp

include hProjection in
private theorem blockRealLeviFactorMap_bijective :
    Function.Bijective (blockRealLeviFactorMap B σ hσ e Q hQ hGrade) := by
  constructor
  · intro x y h
    have hM := congrArg (fun z => E (Q.levi.complexInclusion z)) h
    rw [blockRealLeviFactorMap_matrix B σ hσ e Q hQ hProjection hGrade,
      blockRealLeviFactorMap_matrix B σ hσ e Q hQ hProjection hGrade] at hM
    funext a
    obtain ⟨⟨⟩, j⟩ := a
    ext u v
    have hj := congrArg (fun T : M => T (B.index j u) (B.index j v)) hM
    change blockMatrixInclusion B x () (B.index j u) (B.index j v) =
      blockMatrixInclusion B y () (B.index j u) (B.index j v) at hj
    simpa only [blockMatrixInclusion_apply_index] using hj
  · intro z
    let T : M := E (Q.levi.complexInclusion z)
    let x : A := fun a i j => T (B.index a.2 i) (B.index a.2 j)
    refine ⟨x, blockRealLeviInclusion_injective Q ((E).injective ?_)⟩
    change E (Q.levi.complexInclusion (blockRealLeviFactorMap B σ hσ e Q hQ hGrade x)) = T
    rw [blockRealLeviFactorMap_matrix B σ hσ e Q hQ hProjection hGrade]
    have hT : blockDiagonalPart ℂ e T = T := by
      have h := hProjection (Q.leviToLie z)
      change E (Q.levi.complexInclusion (Q.projection ⟨Q.levi.complexInclusion z, Q.leviInLie z⟩)) =
        blockDiagonalPart ℂ e T at h
      rw [Q.projectionOnLevi] at h
      exact h.symm
    ext i j
    obtain ⟨⟨a, i⟩, rfl⟩ := B.indexEquiv.surjective i
    obtain ⟨⟨b, j⟩, rfl⟩ := B.indexEquiv.surjective j
    by_cases hab : a = b
    · subst b
      exact blockMatrixInclusion_apply_index B x () a i j
    · have hne : e (B.index a i) ≠ e (B.index b j) := by
        intro heq
        exact hab (by simpa only [blockIndex_index] using (hGrade _ _).mp heq)
      change J x (B.index a i) (B.index b j) = T (B.index a i) (B.index b j)
      rw [singlePlaceBlockInclusion_offBlock B e hGrade x _ _ hne]
      have h := congrArg (fun N : M => N (B.index a i) (B.index b j)) hT
      simpa only [blockDiagonalPart_apply, ite_eq_right hne] using h

/-- The product of complex matrix Lie algebras in the diagonal blocks identifies
with the actual complex Levi of the paired real parabolic. -/
def blockRealLeviLieEquiv : A ≃ₗ⁅ℂ⁆ Q.levi.group.complexLieAlgebra :=
  LieEquiv.ofBijective (blockRealLeviFactorMap B σ hσ e Q hQ hGrade)
    (blockRealLeviFactorMap_bijective B σ hσ e Q hQ hProjection hGrade)

local notation "D" => blockRealLeviLieEquiv B σ hσ e Q hQ hProjection hGrade

/-- The Lie equivalence uses the actual block inclusion and block projection. -/
def BlockRealLeviLieStatement : Prop :=
  (∀ x : A, E (Q.levi.complexInclusion (D x)) = blockMatrixInclusion B x ()) ∧
  ∀ (X : Q.lie) (a : Unit × Fin B.length) (i j : Fin (B.size a.2)),
    (D).symm (Q.projection X) a i j = E X.val (B.index a.2 i) (B.index a.2 j)

theorem blockRealLeviLie :
    BlockRealLeviLieStatement B σ hσ e Q hQ hProjection hGrade := by
  constructor
  · exact blockRealLeviFactorMap_matrix B σ hσ e Q hQ hProjection hGrade
  · intro X a i j
    obtain ⟨⟨⟩, b⟩ := a
    have h := blockRealLeviFactorMap_matrix B σ hσ e Q hQ hProjection hGrade
      ((D).symm (Q.projection X))
    change E (Q.levi.complexInclusion (D ((D).symm (Q.projection X)))) =
      blockMatrixInclusion B ((D).symm (Q.projection X)) () at h
    rw [LieEquiv.apply_symm_apply, hProjection] at h
    have he := congrArg (fun T : M => T (B.index b i) (B.index b j)) h
    have hSame : e (B.index b i) = e (B.index b j) :=
      (hGrade _ _).mpr (by simp only [blockIndex_index])
    simpa only [blockDiagonalPart_apply, ite_eq_left hSame, blockMatrixInclusion_apply_index] using he.symm

end Langlands.RealReductive
