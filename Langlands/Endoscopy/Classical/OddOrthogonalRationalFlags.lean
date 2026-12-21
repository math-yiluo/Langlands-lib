import Langlands.Endoscopy.Classical.OddOrthogonalRationalPoints
import Langlands.Endoscopy.Classical.SplitBCSingleCut

/-! # Cocharacters for split odd orthogonal flags -/

noncomputable section
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical Matrix

namespace Langlands.Endoscopy.SplitBC.OddOrthogonal
open GroupScheme OddOrthogonalMatrix SelfDualBlocks
universe u

variable (F : Type u) [Field F] {n : ℕ}
local notation "R" => CommRingCat.of F
local notation "D" => OddOrthogonalMatrix.diagonalTorus (Fin n) F
local notation "N" => size Family.oddSO n
local notation "A" => GroupScheme.GeneralLinear.groupScheme (Fin N) R
local notation "ι" => OddOrthogonalMatrix.Index (Fin n)

/-- The diagonal torus on any test scheme, with the axis of weight zero. -/
theorem torus_matrix {T : Over (Spec R)}
    (x : T ⟶ (splitTorus (Spec R) (ULift.{u} (Fin n))).X) :
    (pointMatrix F T (x ≫ (D).hom.hom)).val =
      Matrix.diagonal fun i : ι =>
        (torusWeights (splitTorus.pointsEquiv (ULift.{u} (Fin n)) T x) i : Γ(T.left, ⊤)) := by
  rw [OddOrthogonalMatrix.diagonalTorus, Grp.comp_hom_hom, ← Category.assoc x, pointMatrix_val]
  erw [Category.assoc (x ≫ _), ← Grp.comp_hom_hom, evenMap_comp, ambientMatrix_ambientEvenMap,
    OrthogonalMatrix.pointsEquiv_diagonalTorus, evenBlock, OrthogonalMatrix.coe_leviHom,
    SymplecticMatrix.levi_diagonalTorusUnits, det_evenTorusWeights]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.diagonal_apply, torusWeights, Matrix.fromBlocks]

/-- The negative label is the vector of exponents on the left hyperbolic vectors. -/
def labelWeight (lab : Index .oddSO n → ℤ) := weights F n (fun i => -lab (row .oddSO i))

private theorem label_reindex {lab : Index .oddSO n → ℤ} (h : IsSelfDual lab) :
    ((CommGroupScheme.groupHom (labelWeight F lab) ≫ D) ≫ inclusion F) ≫
      (GroupScheme.GeneralLinear.reindexIso (order n) R).hom =
        GroupScheme.GeneralLinear.diagonalCocharacter (Fin N) R (-lab) := by
  refine hom_ext_points fun T x => ?_
  apply (GroupScheme.GeneralLinear.pointsEquiv (Fin N) R T).injective
  simp only [Grp.comp_hom_hom, ← Category.assoc]
  rw [GroupScheme.GeneralLinear.pointsEquiv_reindexIso, pointsEquiv_inclusion]
  erw [GroupScheme.GeneralLinear.pointsEquiv_diagonalCocharacter (n := Fin N) (-lab) x]
  let d : ULift.{u} (Fin n) → ℤ := fun i => -lab (row .oddSO i.down)
  have ht : splitTorus.pointsEquiv (ULift.{u} (Fin n)) T
      (x ≫ (CommGroupScheme.groupHom (labelWeight F lab)).hom.hom) =
      fun i => Gm.pointsEquiv _ T x ^ d i :=
    splitTorus.pointsEquiv_cocharacterLatticeEquiv_symm F _ d x
  apply Units.ext
  apply Matrix.submatrix_injective (order n).surjective (order n).surjective
  let t := Gm.pointsEquiv _ T x
  ext i j
  change (pointMatrix F T ((x ≫ (CommGroupScheme.groupHom (labelWeight F lab)).hom.hom) ≫
      (D).hom.hom)).val ((order n).symm (order n i)) ((order n).symm (order n j)) =
    Matrix.diagonal (fun a : Fin N => ((t ^ (-lab a) : Γ(T.left, ⊤)ˣ) : Γ(T.left, ⊤)))
      (order n i) (order n j)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, torus_matrix, ht,
    Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases e : i = j
  · rw [ite_eq_left e, ite_eq_left (congrArg (order n) e)]
    rcases i with ⟨⟩ | (a | a)
    · have h0 := h (oddMid n)
      rw [rev_oddMid] at h0
      have hz : lab (oddMid n) = 0 := by omega
      change (1 : Γ(T.left, ⊤)ˣ).val = (t ^ (-lab (oddMid n))).val
      rw [hz, neg_zero, zpow_zero]
    · rfl
    · change (((t ^ (-lab (row .oddSO a)))⁻¹ : Γ(T.left, ⊤)ˣ) : Γ(T.left, ⊤)) =
        ((t ^ (-lab (row .oddSO a).rev) : Γ(T.left, ⊤)ˣ) : Γ(T.left, ⊤))
      rw [h (row .oddSO a), zpow_neg, inv_inv, neg_neg]
  · rw [ite_eq_right e, ite_eq_right ((order n).injective.ne e)]

variable [CharZero F]
local notation "S" => (latticeScale (n := n) Family.oddSO F)
local notation "gl" => GroupScheme.GeneralLinear.rationalPointsEquiv N R

/-- Conjugation by the scale of the odd lattice fixes every diagonal cocharacter. -/
private theorem scale_diagonal (e : Fin N → ℤ) :
    GroupScheme.GeneralLinear.diagonalCocharacter (Fin N) R e ≫
      ((A).innerIso ((gl).symm S)).hom =
    GroupScheme.GeneralLinear.diagonalCocharacter (Fin N) R e := by
  refine hom_ext_points fun T x => ?_
  apply (GroupScheme.GeneralLinear.pointsEquiv (Fin N) R T).injective
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, map_mul, map_mul, map_inv,
    mul_inv_eq_iff_eq_mul, GroupScheme.GeneralLinear.pointsEquiv_diagonalCocharacter]
  let z := (gl).symm S
  let c := (GroupScheme.GeneralLinear.pointsEquiv (Fin N) R T ((A).constantPoint z T)).val
  have hc (i j : Fin N) (h : i ≠ j) : c i j = 0 := by
    have hs : gl z = S := (gl).apply_symm_apply _
    have hij := congrArg (fun g => (g : GL (Fin N) F).val i j) hs
    change GroupScheme.GeneralLinear.globalSectionsEquiv R
      ((GroupScheme.GeneralLinear.pointsEquiv (Fin N) R _ z).val i j) = (S).val i j at hij
    rw [scale_val, Matrix.diagonal_apply_ne _ h] at hij
    have hz := (map_eq_zero_iff _ (GroupScheme.GeneralLinear.globalSectionsEquiv R).injective).mp hij
    dsimp only [c, GroupScheme.constantPoint]
    rw [GroupScheme.GeneralLinear.pointsEquiv_comp_apply, hz, map_zero]
  apply Units.ext
  let d := fun i => ((Gm.pointsEquiv _ T x ^ e i : Γ(T.left, ⊤)ˣ) : Γ(T.left, ⊤))
  change c * Matrix.diagonal d = Matrix.diagonal d * c
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : i = j
  · subst j; exact mul_comm _ _
  · rw [hc i j h, zero_mul, mul_zero]

theorem label_embedding {lab : Index .oddSO n → ℤ} (h : IsSelfDual lab) :
    (CommGroupScheme.groupHom (labelWeight F lab) ≫ D) ≫ embedding F n =
      GroupScheme.GeneralLinear.diagonalCocharacter (Fin N) R (-lab) := by
  rw [embedding, ← Category.assoc, ← Category.assoc, label_reindex F h, scale_diagonal]

/-- The cocharacter associated to a standard isotropic flag. -/
def flagHom (c : EvenOrthogonal.Cuts n) :=
  CommGroupScheme.groupHom (labelWeight F (cutLabel .oddSO c)) ≫ D

open scoped Langlands.PadicField.CanonicalLocalField
variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p)
attribute [local instance] padic_charZero
local notation "base" => Over.mk (𝟙 (Spec (CommRingCat.of K.Carrier)))

theorem flag_membership (c : EvenOrthogonal.Cuts n) (y : (chart K.Carrier n).X) :
    let χ := flagHom K.Carrier c
    let g := (realization K n).equiv y
    let P := standardParabolic (b := .oddSO) K c
    (y ∈ (Dynamic.parabolic χ).carrier base ↔ g ∈ P.P) ∧
    (y ∈ (Dynamic.centralizer χ).carrier base ↔ g ∈ P.M) ∧
    (y ∈ (Dynamic.unipotent χ).carrier base ↔ g ∈ P.N) := by
  let χ := flagHom K.Carrier c
  let j := embedding K.Carrier n
  have he := label_embedding K.Carrier (cutLabel_isSelfDual (b := .oddSO) c)
  dsimp only
  rw [Dynamic.parabolic_eq_comap_of_isClosedSubgroup χ j (closed K.Carrier n),
    Dynamic.centralizer_eq_comap_of_isClosedSubgroup χ j (closed K.Carrier n),
    Dynamic.unipotent_eq_comap_of_isClosedSubgroup χ j (closed K.Carrier n)]
  change χ ≫ j = _ at he
  rw [he]
  exact diagonal_membership (F := K.Carrier) (cutLabel_monotone (b := .oddSO) c) (y ≫ j.hom.hom)

theorem mem_flag_iff (c : EvenOrthogonal.Cuts n) (y : (chart K.Carrier n).X) :
    y ∈ (Dynamic.parabolic (flagHom K.Carrier c)).carrier base ↔
      ∀ k ∈ c.ends, (flag .oddSO n K.Carrier k).map
        (Matrix.toLin' ((realization K n).equiv y).val.val) = flag .oddSO n K.Carrier k :=
  (flag_membership K c y).1.trans (flagStabilizerStatement K .oddSO n c _)

open EvenOrthogonal.Cuts
local notation "𝕂" => K.Carrier
local notation "R₀" => CommRingCat.of K.Carrier

theorem flag_eval (c : EvenOrthogonal.Cuts n) (t : 𝕂ˣ) :
    ((realization K n).equiv ((Gm.affinePointsEquiv (𝟙 (Spec R₀))).symm t ≫
      (flagHom 𝕂 c).hom.hom)).val.val =
      Matrix.diagonal fun j : Index .oddSO n => ((t ^ (-cutLabel .oddSO c j) : 𝕂ˣ) : 𝕂) := by
  let x := (Gm.affinePointsEquiv (𝟙 (Spec R₀))).symm t
  change (equiv 𝕂 n (x ≫ (flagHom 𝕂 c).hom.hom)).val.val = _
  have he := label_embedding 𝕂 (cutLabel_isSelfDual (b := .oddSO) c)
  change flagHom 𝕂 c ≫ embedding 𝕂 n = _ at he
  rw [equiv_val, Category.assoc, ← Grp.comp_hom_hom, he]
  exact SelfDualBlocks.diagonal_points (F := 𝕂) (-cutLabel .oddSO c) t

variable (i : Fin n)
local notation "C" => single i

theorem singleLevi_eval (m : (singleLevi K .oddSO i).M) (t : 𝕂ˣ)
    (hm : m.val = (realization K n).equiv ((Gm.affinePointsEquiv (𝟙 (Spec R₀))).symm t ≫
      (flagHom 𝕂 C).hom.hom)) :
    (singleLevi K .oddSO i).equiv m = (Langlands.GeneralLinear.scalar t, 1) := by
  apply singleLevi_scalar K .oddSO i m t
  rw [hm, flag_eval]

end Langlands.Endoscopy.SplitBC.OddOrthogonal
