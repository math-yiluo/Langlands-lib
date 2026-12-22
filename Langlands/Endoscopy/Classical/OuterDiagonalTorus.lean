import Langlands.GroupScheme.Reductive.RootDatum
import Langlands.GroupScheme.Torus.MaximalSplitComparison
import Langlands.GroupScheme.Dynamic.GeneralLinearOrbit
import Langlands.GroupScheme.Rational.RationalCocharacterRealization
import Langlands.GroupScheme.Rational.EnvelopeCentralizerGeometry

/-! # Diagonal tori on the outer pairs of coordinates -/

noncomputable section
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix Classical
namespace Langlands.Endoscopy.OuterDiagonal
open GroupScheme GroupScheme.GeneralLinear
universe u
variable {N r : ℕ} {A : Type u} [CommRing A]

/-- Extend the first `r` diagonal entries by the identity. -/
def left (t : ULift.{u} (Fin r) → Aˣ) (i : Fin N) : Aˣ :=
  if h : i.val < r then t ⟨⟨i.val, h⟩⟩ else 1

/-- The inverse entries on the right, in reverse order, give determinant one. -/
def entry (t : ULift.{u} (Fin r) → Aˣ) (i : Fin N) : Aˣ := left t i / left t i.rev

theorem entry_rev (t : ULift.{u} (Fin r) → Aˣ) (i : Fin N) :
    entry t i.rev = (entry t i)⁻¹ := by simp [entry]

theorem entry_middle (t : ULift.{u} (Fin r) → Aˣ) (i : Fin N)
    (hi : r ≤ i.val) (hi' : r ≤ i.rev.val) : entry t i = 1 := by
  simp only [entry, left, dite_eq_right (not_lt.mpr hi), dite_eq_right (not_lt.mpr hi'), div_one]

theorem entry_left (t : ULift.{u} (Fin r) → Aˣ) (h : 2*r ≤ N) (i : Fin r) :
    entry t (⟨i.val, by omega⟩ : Fin N) = t ⟨i⟩ := by
  have h' : ¬(⟨i.val, by omega⟩ : Fin N).rev.val < r := by simp only [Fin.val_rev]; omega
  simp only [entry, left, dite_eq_left i.isLt, dite_eq_right h', div_one]

theorem det (t : ULift.{u} (Fin r) → Aˣ) :
    (Matrix.diagonal (fun i : Fin N => (entry t i : A))).det = 1 := by
  rw [Matrix.det_diagonal]
  have hp : (∏ i : Fin N, entry t i) = 1 := by
    have he : (∏ i : Fin N, left t i.rev) = ∏ i : Fin N, left t i :=
      Equiv.prod_comp (Fin.revPerm (n := N)) (left t)
    simp only [entry, Finset.prod_div_distrib, he, div_self']
  rw [← Units.coe_prod, hp, Units.val_one]

variable (N r) (R : CommRingCat.{u})
local notation "D" => splitTorus.commGroupScheme (Spec R) (ULift (Fin r))
local notation "L" => GroupScheme.GeneralLinear.groupScheme (Fin N) R

def stretch (B : Type u) [CommRing B] : ((ULift.{u} (Fin r)) → Bˣ) →* (ULift.{u} (Fin N) → Bˣ) where
  toFun t i := entry t i.down
  map_one' := by ext i; simp [entry, left]
  map_mul' t s := by
    funext i
    change entry (t*s) i.down = entry t i.down * entry s i.down
    have h (j : Fin N) : left (t*s) j = left t j * left s j := by
      unfold left
      split <;> simp
    rw [entry, entry, entry, h, h, div_mul_div_comm]

def diagPoints (T : Over (Spec R)) : (T ⟶ (D).X) →* (T ⟶ (L).X) :=
  (pointsEquiv (Fin N) R T).symm.toMonoidHom.comp
    ((diagonalTorusUnits (Fin N) Γ(T.left, ⊤)).comp
      ((stretch N r Γ(T.left, ⊤)).comp (splitTorus.pointsEquiv (ULift.{u} (Fin r)) T).toMonoidHom))

theorem points_diagPoints {T : Over (Spec R)} (x : T ⟶ (D).X) :
    pointsEquiv (Fin N) R T (diagPoints N r R T x) =
      diagonalTorusUnits (Fin N) Γ(T.left, ⊤) (stretch N r _ (splitTorus.pointsEquiv (ULift.{u} (Fin r)) T x)) :=
  MulEquiv.apply_symm_apply _ _

theorem diagPoints_naturality {T T' : Over (Spec R)} (a : T' ⟶ T) (x : T ⟶ (D).X) :
    diagPoints N r R T' (a ≫ x) = a ≫ diagPoints N r R T x := by
  apply (pointsEquiv (Fin N) R T').injective
  rw [pointsEquiv_naturality, points_diagPoints, points_diagPoints,
    splitTorus.pointsEquiv_naturality, map_diagonalTorusUnits]
  congr 1
  funext i
  simp only [stretch, MonoidHom.coe_mk, OneHom.coe_mk, entry, map_div]
  unfold left
  split <;> split <;> simp

/-- Torus acting contragrediently on paired outer coordinates. -/
def diag : (D).toGrp ⟶ L := homOfPoints (diagPoints N r R) (diagPoints_naturality N r R)

theorem matrix_diag {T : Over (Spec R)} (x : T ⟶ (D).X) :
    (pointsEquiv (Fin N) R T (x ≫ (diag N r R).hom.hom)).val =
      Matrix.diagonal (fun i => (entry (splitTorus.pointsEquiv (ULift.{u} (Fin r)) T x) i : Γ(T.left, ⊤))) := by
  rw [diag, comp_homOfPoints, points_diagPoints]
  rfl

theorem mono (h : 2*r ≤ N) : Mono (diag N r R).hom.hom := by
  constructor
  intro T x y e
  apply (splitTorus.pointsEquiv (ULift.{u} (Fin r)) T).injective
  funext j
  obtain ⟨i⟩ := j
  have he := congrArg (fun z => (pointsEquiv (Fin N) R T z).val) e
  change (pointsEquiv (Fin N) R T (x ≫ _)).val = (pointsEquiv (Fin N) R T (y ≫ _)).val at he
  rw [matrix_diag, matrix_diag] at he
  have hi := Matrix.diagonal_injective he
  exact Units.ext (by simpa only [entry_left _ h] using congrFun hi (⟨i.val, by omega⟩ : Fin N))


/-- The regular weights have a single block of zeroes, possibly empty. -/
def exponent (i : Fin N) : ℤ := ((r - i.val : ℕ) : ℤ) - ((r - i.rev.val : ℕ) : ℤ)

theorem exponent_rev (i : Fin N) : exponent N r i.rev = -exponent N r i := by
  simp [exponent]

theorem exponent_middle (i : Fin N) (hi : r ≤ i.val) (hi' : r ≤ i.rev.val) :
    exponent N r i = 0 := by unfold exponent; omega

theorem entry_eq (h : 2*r ≤ N) (t : ULift.{u} (Fin r) → Aˣ) (i j : Fin N)
    (hij : exponent N r i = exponent N r j) : entry t i = entry t j := by
  by_cases he : i = j
  · rw [he]
  have hne : i.val ≠ j.val := fun e => he (Fin.ext e)
  simp only [exponent, Fin.val_rev] at hij
  have ha : r ≤ i.val ∧ r ≤ i.rev.val ∧ r ≤ j.val ∧ r ≤ j.rev.val := by
    simp only [Fin.val_rev]
    omega
  rw [entry_middle t i ha.1 ha.2.1, entry_middle t j ha.2.2.1 ha.2.2.2]

variable (F : Type u) [Field F]
local notation "𝕋" => splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin r))

/-- The cocharacter specified by its exponents on the left. -/
def weight (e : Fin N → ℤ) (h : 2*r ≤ N) : cocharacterLattice 𝕋 :=
  (splitTorus.cocharacterLatticeEquiv F (ULift.{u} (Fin r))).symm
    fun i => e ⟨i.down.val, by omega⟩

theorem weight_diag (e : Fin N → ℤ) (h : 2*r ≤ N)
    (hr : ∀ i, e i.rev = -e i)
    (hm : ∀ i : Fin N, r ≤ i.val → r ≤ i.rev.val → e i = 0) :
    CommGroupScheme.groupHom (weight N r F e h) ≫ diag N r (CommRingCat.of F) =
      diagonalCocharacter (Fin N) (CommRingCat.of F) e := by
  apply hom_ext_points
  intro T x
  apply (pointsEquiv (Fin N) (CommRingCat.of F) T).injective
  apply Units.ext
  rw [Grp.comp_hom_hom, ← Category.assoc, matrix_diag, pointsEquiv_diagonalCocharacter,
    coe_diagonalUnits, weight, splitTorus.pointsEquiv_cocharacterLatticeEquiv_symm]
  congr 1
  funext i
  let z := Gm.pointsEquiv _ T x
  let t : ULift.{u} (Fin r) → Γ(T.left, ⊤)ˣ := fun j => z ^ e ⟨j.down.val, by omega⟩
  suffices entry t i = z ^ e i from congrArg Units.val this
  have hl (a : Fin N) (ha : a.val < r) : entry t a = z ^ e a :=
    entry_left t h ⟨a.val, ha⟩
  by_cases hi : i.val < r
  · exact hl _ hi
  by_cases hi' : i.rev.val < r
  · rw [← Fin.rev_rev i, entry_rev, hl i.rev hi', hr, zpow_neg, inv_inv, Fin.rev_rev]
  rw [entry_middle t i (le_of_not_gt hi) (le_of_not_gt hi'),
    hm i (le_of_not_gt hi) (le_of_not_gt hi'), zpow_zero]

theorem centralizer_le (h : 2*r ≤ N) :
    Dynamic.centralizer (diagonalCocharacter (Fin N) R (exponent N r)) ≤
      torusCentralizer (diag N r R) := by
  rw [centralizer_diagonalCocharacter]
  intro T x hx
  rw [mem_torusCentralizer]
  intro U a t
  apply (commute_iff_eq _ _).mpr
  apply (pointsEquiv (Fin N) R U).injective
  rw [map_mul, map_mul]
  apply Units.ext
  ext i j
  rw [Units.val_mul, Units.val_mul, matrix_diag, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases he : exponent N r i = exponent N r j
  · rw [entry_eq N r h _ i j he, mul_comm]
  have hz := (mem_blockLevi (exponent N r)).mp hx i j he
  rw [pointsEquiv_naturality, Matrix.GeneralLinearGroup.map_apply,
    hz, map_zero, mul_zero, zero_mul]

/-- Genericity in any ambient subgroup whose defining representation is this diagonal action. -/
theorem generic {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (i : (𝕋).toGrp ⟶ G)
    (f : G ⟶ GroupScheme.GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))
    [Mono f.hom.hom] (hf : i ≫ f = diag N r (CommRingCat.of F)) (h : 2*r ≤ N) :
    IsGenericCocharacter i (weight N r F (exponent N r) h) := by
  apply RationalCocharacter.isGenericCocharacter_of_centralizer_eq_torusCentralizer
    (isSplitTorus_splitTorus _)
  refine le_antisymm ?_ (torusCentralizer_le_dynamicCentralizer _ _)
  rw [torusCentralizer_eq_comap_of_mono i f, Dynamic.centralizer_eq_comap_of_mono _ f,
    Category.assoc, hf, weight_diag N r F _ h (exponent_rev N r) (exponent_middle N r)]
  exact SubgroupFunctor.comap_mono (centralizer_le N r _ h)

end Langlands.Endoscopy.OuterDiagonal
