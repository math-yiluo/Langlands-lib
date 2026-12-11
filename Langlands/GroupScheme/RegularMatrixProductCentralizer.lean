import Langlands.GroupScheme.GeneralLinearProduct
import Langlands.GroupScheme.PointCentralizer
import Langlands.GroupScheme.Reductive.GeneralLinearDiagonal
import Langlands.GroupScheme.RepresentedSubgroup

/-! # Centralizers of regular diagonal points in products of general linear groups -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.GeneralLinearProduct

open Langlands.GroupScheme.GeneralLinear

variable {k : Type u} [Field k] {n : ℕ} {I : Type u}

local notation "R" => CommRingCat.of k
local notation "S" => Spec R
local notation "G" => groupScheme n I R
local notation "U" => 𝟙_ (Over S)

private abbrev DiagonalIndex (I : Type u) (n : ℕ) := (I × ULift.{u} (Fin n)) ⊕ Unit

private def diagonalCoordinates (B : Type u) [CommRing B] :
    (DiagonalIndex I n → Bˣ) →* ((I → Matrix.GeneralLinearGroup (Fin n) B) × Bˣ) where
  toFun a := (fun i => diagonalTorusUnits.{u, u} (Fin n) B (fun j => a (.inl (i, j))), a (.inr ()))
  map_one' := Prod.ext (funext fun _ => map_one (diagonalTorusUnits.{u, u} (Fin n) B)) rfl
  map_mul' a b := Prod.ext (funext fun i =>
    map_mul (diagonalTorusUnits.{u, u} (Fin n) B) (fun j => a (.inl (i, j)))
      (fun j => b (.inl (i, j)))) rfl

private theorem diagonalCoordinates_injective (B : Type u) [CommRing B] :
    Function.Injective (diagonalCoordinates (I := I) (n := n) B) := by
  intro a b h
  funext t
  rcases t with ⟨i, j⟩ | ⟨⟩
  · exact congrFun (diagonalTorusUnits_injective.{u, u}
      (congrArg (fun w : (I → Matrix.GeneralLinearGroup (Fin n) B) × Bˣ => w.1 i) h)) j
  · exact congrArg Prod.snd h

private theorem diagonalCoordinates_mem_range {B : Type u} [CommRing B]
    (x : (I → Matrix.GeneralLinearGroup (Fin n) B) × Bˣ)
    (hx : ∀ i, IsDiagonalGL (x.1 i)) : x ∈ Set.range (diagonalCoordinates B) := by
  refine ⟨Sum.elim (fun t => diagUnits (hx t.1) t.2) (fun _ => x.2), ?_⟩
  exact Prod.ext (funext fun i => diagonalTorusUnits_diagUnits.{u, u} (hx i)) rfl

private theorem matrix_eq_diagonal {B : Type u} [CommRing B]
    {x : Matrix.GeneralLinearGroup (Fin n) B} (hx : IsDiagonalGL x) :
    (x : Matrix (Fin n) (Fin n) B) = Matrix.diagonal fun i => (x : Matrix (Fin n) (Fin n) B) i i := by
  ext i j
  by_cases h : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ h, hx i j h]

private theorem commute_iff_isDiagonalGL {B : Type u} [CommRing B]
    {x z : Matrix.GeneralLinearGroup (Fin n) B} (hz : IsDiagonalGL z)
    (hsep : ∀ i j, i ≠ j → IsUnit ((z : Matrix (Fin n) (Fin n) B) i i -
      (z : Matrix (Fin n) (Fin n) B) j j)) : Commute x z ↔ IsDiagonalGL x := by
  constructor
  · intro h i j hij
    have he := congrArg (fun w : Matrix.GeneralLinearGroup (Fin n) B =>
      (w : Matrix (Fin n) (Fin n) B) i j) h.eq
    simp only [Units.val_mul] at he
    rw [matrix_eq_diagonal hz, Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    apply (hsep i j hij).mul_right_eq_zero.mp
    rw [sub_mul, ← he, mul_comm]
    exact sub_self _
  · intro hx
    apply Units.ext
    simp only [Units.val_mul]
    rw [matrix_eq_diagonal hx, matrix_eq_diagonal hz, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i => mul_comm _ _)

variable [Finite I]

local notation "coords" => pointsEquiv n I R

private theorem mem_pointCentralizer_iff_diagonal (z : U ⟶ (G).X)
    (hz : ∀ i, IsDiagonalGL ((coords U z).1 i))
    (hsep : ∀ i a b, a ≠ b → IsUnit
      (((coords U z).1 i : Matrix (Fin n) (Fin n) Γ((U).left, ⊤)) a a -
       ((coords U z).1 i : Matrix (Fin n) (Fin n) Γ((U).left, ⊤)) b b))
    (T : Over S) (x : T ⟶ (G).X) :
    x ∈ ((G).pointCentralizer z).carrier T ↔ ∀ i, IsDiagonalGL ((coords T x).1 i) := by
  let w := coords T (toUnit T ≫ z)
  have hd i : IsDiagonalGL (w.1 i) := by
    dsimp only [w]
    rw [pointsEquiv_naturality]
    exact (hz i).map _
  have hs i a b (hab : a ≠ b) : IsUnit ((w.1 i : Matrix (Fin n) (Fin n) Γ(T.left, ⊤)) a a -
      (w.1 i : Matrix (Fin n) (Fin n) Γ(T.left, ⊤)) b b) := by
    dsimp only [w]
    rw [pointsEquiv_naturality]
    simp only [Matrix.GeneralLinearGroup.map_apply, ← map_sub]
    exact (hsep i a b hab).map (toUnit T).left.appTop.hom
  rw [mem_pointCentralizer, ← (coords T).injective.eq_iff, map_mul, map_mul]
  change coords T x * w = w * coords T x ↔ _
  constructor
  · intro h i
    have hi := congrArg (fun y : (I → Matrix.GeneralLinearGroup (Fin n) Γ(T.left, ⊤)) ×
      Γ(T.left, ⊤)ˣ => y.1 i) h
    exact (commute_iff_isDiagonalGL (hd i) (hs i)).mp hi
  · intro h
    exact Prod.ext (funext fun i => ((commute_iff_isDiagonalGL (hd i) (hs i)).mpr (h i)).eq)
      (mul_comm _ _)

omit [Finite I] in
private theorem diagonalCoordinates_natural {B B' : Type u} [CommRing B] [CommRing B']
    (f : B →+* B') (a : DiagonalIndex I n → Bˣ) :
    diagonalCoordinates B' (fun t => Units.map f.toMonoidHom (a t)) =
      (fun i => Matrix.GeneralLinearGroup.map f ((diagonalCoordinates B a).1 i),
        Units.map f.toMonoidHom (diagonalCoordinates B a).2) := by
  refine Prod.ext ?_ rfl
  funext i
  exact (map_diagonalTorusUnits f (fun j : ULift.{u} (Fin n) => a (.inl (i, j)))).symm

/-- The diagonal torus centralizes a point with diagonal coordinates and unit
pairwise differences, and it accounts for every point of the centralizer over
arbitrary test schemes. -/
def RegularDiagonalProductCentralizerStatement {k : Type u} [Field k]
    {n : ℕ} {I : Type u} [Finite I]
    (z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ (groupScheme n I (CommRingCat.of k)).X) :
    Prop :=
  let base := Spec (CommRingCat.of k)
  let group := groupScheme n I (CommRingCat.of k)
  let terminal := 𝟙_ (Over base)
  let coordinates := pointsEquiv n I (CommRingCat.of k) terminal z
  (∀ i, IsDiagonalGL (coordinates.1 i)) →
  (∀ i a b, a ≠ b → IsUnit
    ((coordinates.1 i : Matrix (Fin n) (Fin n) Γ(terminal.left, ⊤)) a a -
     (coordinates.1 i : Matrix (Fin n) (Fin n) Γ(terminal.left, ⊤)) b b)) →
  ∀ {H : GroupScheme base} {j : H ⟶ group},
    (group.pointCentralizer z).IsRepresentedBy j → IsSplitTorus H

/-- A representative of the centralizer of such a diagonal point is a split torus. -/
theorem regularDiagonalProductCentralizer (z : U ⟶ (G).X) :
    RegularDiagonalProductCentralizerStatement z := by
  intro hz hsep H j hj
  let d (T : Over S) := (diagonalCoordinates (I := I) (n := n) Γ(T.left, ⊤))
  let h (T : Over S) := ((coords T).symm.toMonoidHom.comp (d T)).codRestrict
    (((G).pointCentralizer z).carrier T) (fun s =>
      (mem_pointCentralizer_iff_diagonal z hz hsep T _).mpr (fun i => by
        change IsDiagonalGL ((coords T ((coords T).symm (d T s))).1 i)
        rw [MulEquiv.apply_symm_apply]
        exact isDiagonalGL_diagonalTorusUnits.{u, u} _))
  have hh (T : Over S) : Function.Bijective (h T) := by
    constructor
    · intro a b hab
      exact diagonalCoordinates_injective _ ((coords T).symm.injective (congrArg Subtype.val hab))
    · intro x
      have hx := (mem_pointCentralizer_iff_diagonal z hz hsep T x.1).mp x.2
      obtain ⟨a, ha⟩ := diagonalCoordinates_mem_range (coords T x.1) hx
      exact ⟨a, Subtype.ext (by change (coords T).symm (d T a) = x.1; rw [ha, MulEquiv.symm_apply_apply])⟩
  let J := DiagonalIndex I n
  let e (T : Over S) := (splitTorus.pointsEquiv J T).trans
    ((MulEquiv.ofBijective (h T) (hh T)).trans (hj.pointsEquiv T).symm)
  have he {T T' : Over S} (a : T' ⟶ T) (x : T ⟶ (splitTorus S J).X) :
      e T' (a ≫ x) = a ≫ e T x := by
    apply (hj.pointsEquiv T').injective
    apply Subtype.ext
    rw [hj.pointsEquiv_comp]
    simp only [e, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
    change (coords T').symm (d T' (splitTorus.pointsEquiv J T' (a ≫ x))) =
      a ≫ (coords T).symm (d T (splitTorus.pointsEquiv J T x))
    apply (coords T').injective
    rw [MulEquiv.apply_symm_apply, pointsEquiv_naturality, MulEquiv.apply_symm_apply,
      splitTorus.pointsEquiv_naturality]
    exact diagonalCoordinates_natural a.left.appTop.hom _
  exact IsSplitTorus.of_iso (isoOfPoints e he).symm (isSplitTorus_splitTorus J)

end Langlands.GroupScheme.GeneralLinearProduct
