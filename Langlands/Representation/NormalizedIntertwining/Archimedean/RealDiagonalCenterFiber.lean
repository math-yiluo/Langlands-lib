import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalCenterSeparation
import Langlands.Algebra.MultisetOfFn

/-! # The diagonal parameters over a real infinitesimal character -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric
open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean.Kostant
open Langlands.Automorphic.ComplexPlaceParameter Langlands.Classification.SegmentProductCuspidalEmbedding
open LieEnvelopingEquiv (enveloping center)
open private singlePlaceDiagonalCharacter from Langlands.Representation.RealReductive.Vogan.BlockRealInfinitesimalParameter
open MvPolynomial
attribute [local instance 100] LieRing.ofAssociativeRing

variable {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin N)) (hσ : Function.Involutive σ)
  (μ : ∀ i, Fin (blockRanks B Unit i) → ℂ) (lam : Fin N → ℂ)
local notation "M" => blockRanks B Unit
local notation "e" => center (enveloping (realOrdinaryLieProduct N))

private theorem ordinary_unit (z : (glReal N).envelopingCenter) :
    center (enveloping (unitMatrixLieEquiv N)) (e z) = realOrdinaryMatrixCenter N z := by
  have he : (enveloping (unitMatrixLieEquiv N)).toAlgHom.comp
      (enveloping (realOrdinaryLieProduct N)).toAlgHom =
        (enveloping (realOrdinaryLieMatrix N)).toAlgHom := by
    apply UniversalEnvelopingAlgebra.hom_ext
    ext X
    simp only [LieHom.comp_apply,AlgHom.coe_toLieHom,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,LieEnvelopingEquiv.enveloping_generator]
    rfl
  exact Subtype.ext (DFunLike.congr_fun he z.val)

private theorem ordinary_character (z : (glReal N).envelopingCenter) :
    realPairedNormalizedCharacter σ hσ lam z =
      matrixLeviDiagonalCharacter (fun _ : Unit => N) (fun _ i => lam i + rho N i) (e z) := by
  rw [realPairedCharacterCoordinates, ← ordinary_unit, ← singlePlaceDiagonalCharacter]
  simp only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom]
  apply congrArg (matrixLeviDiagonalCharacter (fun _ : Unit => N) (fun _ i => lam i + rho N i))
  apply Subtype.ext
  exact (enveloping (unitMatrixLieEquiv N)).symm_apply_apply _

/-- Read the Levi diagonal parameter in the ambient order and remove the half sum of roots. -/
def realDiagonalParameter (x : Fin N) : ℂ :=
  μ ((), (B.indexEquiv.symm x).1) (B.indexEquiv.symm x).2 - rho N x

theorem realDiagonalParameter_index (i : Fin B.length) (j : Fin (B.size i)) :
    realDiagonalParameter B μ (B.index i j) = μ ((),i) j - rho N (B.index i j) := by
  simp [realDiagonalParameter,BlockShape.index]
  exact congrArg (fun a : B.Index => μ ((),a.1) a.2) (B.indexEquiv.symm_apply_apply ⟨i,j⟩)

theorem realDiagonalCharacter_projection :
    (matrixLeviDiagonalCharacter M μ).comp (realInducedCenterProjection B) =
      realPairedNormalizedCharacter σ hσ (realDiagonalParameter B μ) := by
  ext z
  rw [ordinary_character, AlgHom.comp_apply, matrixLeviDiagonalCharacter, matrixLeviDiagonalCharacter,
    AlgHom.comp_apply, AlgHom.comp_apply, diagonalCenterPolynomial_blockProjection B,
    aeval_eq_eval,aeval_eq_eval,eval_rename]
  have he : (fun a : DiagonalCoordinate (fun _ : Unit => N) =>
      realDiagonalParameter B μ a.2 + rho N a.2) ∘ blockDiagonalCoord B =
        fun a : DiagonalCoordinate M => μ a.1 a.2 := by
    funext a
    obtain ⟨⟨⟨⟩,i⟩,j⟩ := a
    change realDiagonalParameter B μ (B.index i j) + rho N (B.index i j) = _
    rw [realDiagonalParameter_index,sub_add_cancel]
  rw [he]
  rfl

theorem realDiagonalParameter_rho (i : Fin B.length) (j : Fin (B.size i)) :
    rho N (B.index i j) = rho (B.size i) j + blockHalfExponent B.size i := by
  have h : (B.index i j).val = (RealLeviChart.pos B.size i j).val := rfl
  rw [rho,rho,h,blockHalfExponent_eq_rank,RealLeviChart.val_pos,B.sum_eq]
  push_cast
  ring

/-- The normalized support of the given block, including its complex twist. -/
def realDiagonalBlockSupport (i : Fin B.length) : Multiset ℂ :=
  ∑ j : Fin (B.size i), ({μ ((),i) j - (blockHalfExponent B.size i : ℂ) - rho (B.size i) j} : Multiset ℂ)

/-- A Levi parameter lies over a specified ambient character exactly when its
normalized block supports add up to the prescribed multiset. -/
def RealDiagonalCenterFiberStatement : Prop :=
  (matrixLeviDiagonalCharacter M μ).comp (realInducedCenterProjection B) =
    realPairedNormalizedCharacter σ hσ lam ↔
    (∑ i, realDiagonalBlockSupport B μ i) = (List.ofFn lam : Multiset ℂ)

theorem realDiagonalCenterFiber : RealDiagonalCenterFiberStatement B σ hσ μ lam := by
  unfold RealDiagonalCenterFiberStatement
  rw [realDiagonalCharacter_projection B σ hσ,realPairedNormalizedCharacter_eq_iff,
    ← Multiset.coe_eq_coe, ofFn_multiset_eq_sum, ← Equiv.sum_comp B.indexEquiv, Fintype.sum_sigma]
  suffices (∑ i, ∑ j : Fin (B.size i), ({realDiagonalParameter B μ (B.index i j)} : Multiset ℂ)) =
      ∑ i, realDiagonalBlockSupport B μ i by rw [← this]; rfl
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [realDiagonalParameter_index,realDiagonalParameter_rho,add_comm,← sub_sub]

#check RealDiagonalCenterFiberStatement
end Langlands.NormalizedIntertwining.Archimedean
