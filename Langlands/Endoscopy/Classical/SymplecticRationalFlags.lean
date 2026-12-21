import Langlands.Endoscopy.Classical.SymplecticRationalChart
import Langlands.Endoscopy.Classical.SplitBCLeviProof
import Langlands.GroupScheme.Dynamic.ClosedSubgroup

/-! # Symplectic flag stabilizers and the diagonal cocharacter -/

noncomputable section
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Endoscopy
open GroupScheme SelfDualBlocks
universe u

namespace SelfDualBlocks
open GroupScheme.GeneralLinear

variable {N : ℕ} {lab : Fin N → ℤ} {F : Type u} [Field F]
local notation "R" => CommRingCat.of F
local notation "test" => Over.mk (𝟙 (Spec R))

/-- The negative of the increasing label orients the three dynamic subgroups toward
upper block triangular matrices. -/
theorem diagonal_membership (h : Monotone lab)
    (y : test ⟶ (GroupScheme.GeneralLinear.groupScheme (Fin N) R).X) :
    let χ := diagonalCocharacter (Fin N) R (-lab)
    let g := rationalPointsEquiv N R y
    (y ∈ (Dynamic.parabolic χ).carrier test ↔ g ∈ (shape lab).parabolic F) ∧
    (y ∈ (Dynamic.centralizer χ).carrier test ↔ g ∈ (shape lab).leviSubgroup F) ∧
    (y ∈ (Dynamic.unipotent χ).carrier test ↔ g ∈ (shape lab).unipotentSubgroup F) := by
  let g := rationalPointsEquiv N R y
  dsimp only
  rw [parabolic_diagonalCocharacter, centralizer_diagonalCocharacter,
    unipotent_diagonalCocharacter, mem_parabolic_iff F h, mem_leviSubgroup_iff F h,
    mem_unipotentSubgroup_iff F h]
  constructor
  · refine (glRingEquiv_mem_blockParabolicSubgroup_iff (-lab) (globalSectionsEquiv R)
      (g := GroupScheme.GeneralLinear.pointsEquiv (Fin N) R test y)).symm.trans ?_
    simp only [mem_blockParabolicSubgroup, Pi.neg_apply, neg_lt_neg_iff, IsUpper]
    rfl
  constructor
  · refine (glRingEquiv_mem_blockLeviSubgroup_iff (-lab) (globalSectionsEquiv R)
      (g := GroupScheme.GeneralLinear.pointsEquiv (Fin N) R test y)).symm.trans ?_
    simp only [mem_blockLeviSubgroup, Pi.neg_apply, ne_eq, neg_inj, IsBlockDiagonal]
    rfl
  refine (glRingEquiv_mem_blockUnipotentSubgroup_iff (-lab) (globalSectionsEquiv R)
    (g := GroupScheme.GeneralLinear.pointsEquiv (Fin N) R test y)).symm.trans ?_
  change g ∈ blockUnipotentSubgroup F (-lab) ↔ IsUpper lab g.val ∧ IsUnitDiagonal lab g.val
  simp only [mem_blockUnipotentSubgroup, Pi.neg_apply, neg_le_neg_iff]
  constructor
  · intro hg
    refine ⟨fun i j hij => ?_, fun i j hij => hg i j hij.ge⟩
    rw [hg i j hij.le, Matrix.one_apply_ne (fun he => hij.ne (congrArg lab he.symm))]
  · rintro ⟨hu, hd⟩ i j hji
    rcases hji.eq_or_lt with e | l
    · exact hd i j e.symm
    · rw [hu i j l, Matrix.one_apply_ne (fun he => l.ne (congrArg lab he.symm))]

end SelfDualBlocks

namespace SplitBC.Symplectic
open SymplecticMatrix
variable (F : Type u) [Field F] {n : ℕ}
local notation "R" => CommRingCat.of F
local notation "D" => SymplecticMatrix.diagonalTorus (Fin n) R

/-- A self-dual label in antidiagonal order is read on the first member of each pair. -/
def labelWeight (lab : Index .sp n → ℤ) := weights F n (fun i => -lab (row .sp i))

theorem label_embedding {lab : Index .sp n → ℤ} (h : IsSelfDual lab) :
    (CommGroupScheme.groupHom (labelWeight F lab) ≫ D) ≫ embedding F n =
      GroupScheme.GeneralLinear.diagonalCocharacter (Fin (2*n)) R (-lab) := by
  refine hom_ext_points fun S x => ?_
  apply (GroupScheme.GeneralLinear.pointsEquiv (Fin (2*n)) R S).injective
  simp only [embedding, Grp.comp_hom_hom, ← Category.assoc]
  rw [GroupScheme.GeneralLinear.pointsEquiv_reindexIso, pointsEquiv_inclusion,
    pointsEquiv_diagonalTorus]
  erw [GroupScheme.GeneralLinear.pointsEquiv_diagonalCocharacter (n := Fin (2*n)) (-lab) x]
  let d : ULift.{u} (Fin n) → ℤ := fun i => -lab (row .sp i.down)
  have ht : splitTorus.pointsEquiv (ULift.{u} (Fin n)) S
      (x ≫ (CommGroupScheme.groupHom (labelWeight F lab)).hom.hom) =
      fun i => Gm.pointsEquiv _ S x ^ d i :=
    splitTorus.pointsEquiv_cocharacterLatticeEquiv_symm F _ d x
  rw [ht]
  apply Units.ext
  apply Matrix.submatrix_injective (order n).surjective (order n).surjective
  let t := Gm.pointsEquiv _ S x
  let v := fun i : ULift.{u} (Fin n) => t ^ d i
  ext i j
  change levi (GroupScheme.GeneralLinear.diagonalTorusUnits (Fin n) _ v)
    ((order n).symm (order n i)) ((order n).symm (order n j)) =
    Matrix.diagonal (fun a : Fin (2*n) => ((t ^ (-lab a) : Γ(S.left, ⊤)ˣ) : Γ(S.left, ⊤)))
      (order n i) (order n j)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, levi_diagonalTorusUnits,
    Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases e : i = j
  · rw [ite_eq_left e, ite_eq_left (congrArg (order n) e)]
    cases i with
    | inl a => rfl
    | inr a =>
      change (((t ^ (-lab (row .sp a)))⁻¹ : Γ(S.left, ⊤)ˣ) : Γ(S.left, ⊤)) =
        ((t ^ (-lab (row .sp a).rev) : Γ(S.left, ⊤)ˣ) : Γ(S.left, ⊤))
      rw [h (row .sp a), zpow_neg, inv_inv, neg_neg]
  · rw [ite_eq_right e, ite_eq_right ((order n).injective.ne e)]

/-- The cocharacter of the indicated isotropic flag in the symplectic group. -/
def flagHom (c : EvenOrthogonal.Cuts n) :=
  CommGroupScheme.groupHom (labelWeight F (cutLabel .sp c)) ≫ D

open scoped Langlands.PadicField.CanonicalLocalField
variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p)
local notation "base" => Over.mk (𝟙 (Spec (CommRingCat.of K.Carrier)))

theorem flag_membership (c : EvenOrthogonal.Cuts n) (y : (chart K.Carrier n).X) :
    let χ := flagHom K.Carrier c
    let g := (realization K n).equiv y
    let P := standardParabolic (b := .sp) K c
    (y ∈ (Dynamic.parabolic χ).carrier base ↔ g ∈ P.P) ∧
    (y ∈ (Dynamic.centralizer χ).carrier base ↔ g ∈ P.M) ∧
    (y ∈ (Dynamic.unipotent χ).carrier base ↔ g ∈ P.N) := by
  let χ := flagHom K.Carrier c
  let j := embedding K.Carrier n
  have he := label_embedding K.Carrier (cutLabel_isSelfDual (b := .sp) c)
  dsimp only
  rw [Dynamic.parabolic_eq_comap_of_isClosedSubgroup χ j (closed K.Carrier n),
    Dynamic.centralizer_eq_comap_of_isClosedSubgroup χ j (closed K.Carrier n),
    Dynamic.unipotent_eq_comap_of_isClosedSubgroup χ j (closed K.Carrier n)]
  change χ ≫ j = _ at he
  rw [he]
  exact diagonal_membership (F := K.Carrier) (cutLabel_monotone (b := .sp) c) (y ≫ j.hom.hom)

theorem mem_flag_iff (c : EvenOrthogonal.Cuts n) (y : (chart K.Carrier n).X) :
    y ∈ (Dynamic.parabolic (flagHom K.Carrier c)).carrier base ↔
      ∀ k ∈ c.ends, (flag .sp n K.Carrier k).map
        (Matrix.toLin' ((realization K n).equiv y).val.val) = flag .sp n K.Carrier k :=
  (flag_membership K c y).1.trans (flagStabilizerStatement K .sp n c _)

end SplitBC.Symplectic
end Langlands.Endoscopy
