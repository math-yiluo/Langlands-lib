import Langlands.Endoscopy.Classical.OuterDiagonalTorus
import Langlands.Endoscopy.Classical.EvenOrthogonalRationalPoints
import Langlands.GroupScheme.Absolute.ParabolicTransport
import Langlands.GroupScheme.Reductive.GeneralLinearWeyl
import Langlands.GroupScheme.Rational.SplitRankMaximality
import Langlands.Endoscopy.Classification.LocalRationalAubert

/-! # Split subtori in the even special orthogonal model -/

noncomputable section
set_option maxHeartbeats 1400000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix Classical
namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel
open GroupScheme GroupScheme.GeneralLinear OuterDiagonal SelfDualBlocks Langlands.Endoscopy.Classification
universe u
variable {F : Type u} [Field F] [CharZero F] {m r : ℕ} {d : Fˣ}
local instance : Nonempty (Coord m) := ⟨mid m⟩
local notation "N" => SplitBC.size SplitBC.Family.sp (m + 1)
local notation "R" => CommRingCat.of F
local notation "L" => GroupScheme.GeneralLinear.groupScheme (Coord m) R
local notation "gl" => rationalPointsEquiv N R
local notation "J" => gramUnit m d
local notation "𝕋" => splitTorus.commGroupScheme (Spec R) (ULift (Fin r))

/-- A basis with `r` outer hyperbolic pairs. Only the support of the form
in these coordinates is needed to embed the split torus. -/
structure Frame (m : ℕ) (d : Fˣ) (r : ℕ) where
  B : GL (Coord m) F
  room : 2*r ≤ SplitBC.size .sp (m+1)
  support : ∀ i j : Coord m,
    (B.valᵀ * (gramUnit m d).val * B.val) i j ≠ 0 →
    i = j.rev ∨ (r ≤ i.val ∧ r ≤ i.rev.val ∧ r ≤ j.val ∧ r ≤ j.rev.val)

namespace Frame

/-- The binary plane stays in the middle. -/
def binary (m : ℕ) (d : Fˣ) : Frame m d m where
  B := 1
  room := by simp only [SplitBC.size]; omega
  support i j h := by
    simp only [Units.val_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      gramUnit, monomial_apply] at h
    have he : i = pairPerm m j := Classical.byContradiction fun he => h (ite_eq_right he)
    subst i
    by_cases hj : j = mid m
    · subst j
      right
      simp only [pairPerm_mid, rev_mid, val_mid, val_mid']
      omega
    by_cases hj' : j = mid' m
    · subst j
      right
      simp only [pairPerm_mid', rev_mid', val_mid, val_mid']
      omega
    exact Or.inl (pairPerm_of_ne hj hj')

/-- The square root chooses one of the two isotropic lines of the middle plane. -/
def wing (m : ℕ) (z : {z : F // z ^ 2 = d.val}) : Frame m d (m+1) where
  B := wingBasis m z.val (wing_ne_zero z)
  room := le_rfl
  support i j h := by
    rw [wingBasis_transpose_mul_mul (wing_ne_zero z) z.2, splitGram, monomial_apply,
      Fin.revPerm_apply] at h
    exact Or.inl (Classical.byContradiction fun he => h (ite_eq_right he))

variable (b : Frame m d r)

private theorem preserves (T : Over (Spec R)) (t : ULift.{u} (Fin r) → Γ(T.left, ⊤)ˣ) :
    let C := (b.B.valᵀ * (J).val * b.B.val).map (scalarMap T)
    let D := Matrix.diagonal fun i : Coord m => (entry t i : Γ(T.left, ⊤))
    Dᵀ * C * D = C := by
  intro C D
  ext i j
  unfold D
  rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases he : (b.B.valᵀ * (J).val * b.B.val) i j = 0
  · simp only [C, Matrix.map_apply, he, map_zero, mul_zero, zero_mul]
  have h : entry t i * entry t j = 1 := by
    rcases b.support i j he with hij|⟨hi, hi', hj, hj'⟩
    · rw [hij, entry_rev, inv_mul_cancel]
    · rw [entry_middle t i hi hi', entry_middle t j hj hj', one_mul]
  change (entry t i : Γ(T.left, ⊤)) * C i j * (entry t j : Γ(T.left, ⊤)) = C i j
  rw [mul_right_comm, ← Units.val_mul, h, Units.val_one, one_mul]

/-- Change from the adapted basis to the original coordinates by conjugation. -/
def changeBasis : L ≅ L := (L).innerIso ((gl).symm b.B)

private theorem constant_matrix (T : Over (Spec R)) :
    pointsEquiv (Coord m) R T ((L).constantPoint ((gl).symm b.B) T) =
      Matrix.GeneralLinearGroup.map (scalarMap T) b.B := by
  rw [pointsEquiv_constantPoint]
  unfold rationalPointsEquiv
  rw [MulEquiv.symm_trans_apply, MulEquiv.apply_symm_apply]
  rfl

private theorem preserves_conj {A : Type u} [CommRing A]
    (B g : GL (Coord m) A) (C : Matrix (Coord m) (Coord m) A)
    (hg : g.valᵀ * (B.valᵀ * C * B.val) * g.val = B.valᵀ * C * B.val) :
    (B * g * B⁻¹).valᵀ * C * (B * g * B⁻¹).val = C := by
  have he := congrArg (fun M => (B⁻¹).valᵀ * M * (B⁻¹).val) hg
  have hi : B.val * (B⁻¹).val = 1 := B.val_inv
  have ht : (B⁻¹).valᵀ * B.valᵀ = 1 := by rw [← Matrix.transpose_mul, hi, Matrix.transpose_one]
  simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc, hi, Matrix.mul_one,
    ← Matrix.mul_assoc (B⁻¹).valᵀ B.valᵀ, ht, Matrix.one_mul] at he ⊢
  exact he

theorem range_le : SubgroupFunctor.range (diag N r R ≫ b.changeBasis.hom) ≤
    SubgroupFunctor.range (embedding m d) := by
  intro T y hy
  obtain ⟨t, rfl⟩ := SubgroupFunctor.mem_range.mp hy
  let g := pointsEquiv (Coord m) R T (t ≫ (diag N r R).hom.hom)
  let B := Matrix.GeneralLinearGroup.map (scalarMap T) b.B
  have h : B * g * B⁻¹ ∈ (Quaternionic.ScalarNormOnePoints.matrix (rowForm m d) T).range := by
    rw [matrix_range]
    have hg : g.val = Matrix.diagonal (fun i =>
        (entry (splitTorus.pointsEquiv (ULift.{u} (Fin r)) T t) i : Γ(T.left, ⊤))) :=
      matrix_diag N r R t
    constructor
    · apply preserves_conj
      rw [hg]
      have hp := b.preserves T (splitTorus.pointsEquiv (ULift.{u} (Fin r)) T t)
      dsimp only at hp
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map] at hp
      exact hp
    · rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, hg,
        OuterDiagonal.det, mul_one, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  obtain ⟨x, hx⟩ := h
  rw [SubgroupFunctor.mem_range]
  refine ⟨x, (pointsEquiv (Coord m) R T).injective ?_⟩
  refine ((points_embedding m d T x).trans hx).trans ?_
  rw [Grp.comp_hom_hom, ← Category.assoc, changeBasis,
    comp_innerIso_hom, map_mul, map_mul, map_inv, constant_matrix]

instance mono_diag_change : Mono (diag N r R ≫ b.changeBasis.hom).hom.hom := by
  have := OuterDiagonal.mono N r R b.room
  rw [Grp.comp_hom_hom]
  infer_instance

/-- The split torus on the outer pairs as a subgroup of the connected scheme. -/
def torus : (𝕋).toGrp ⟶ scheme m d := SubgroupFunctor.factorOfRangeLE b.range_le

theorem torus_embedding : b.torus ≫ embedding m d = diag N r R ≫ b.changeBasis.hom :=
  SubgroupFunctor.factorOfRangeLE_comp b.range_le

/-- The defining representation in the adapted basis. -/
def rep : scheme m d ⟶ L := embedding m d ≫ b.changeBasis.inv

instance mono_rep : Mono b.rep.hom.hom := by
  rw [rep, Grp.comp_hom_hom]
  infer_instance

theorem torus_rep : b.torus ≫ b.rep = diag N r R := by
  rw [rep, ← Category.assoc, torus_embedding, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem split : IsSplitSubtorus b.torus := by
  have he : Mono (b.torus.hom.hom ≫ b.rep.hom.hom) := by
    rw [← Grp.comp_hom_hom, torus_rep]
    exact OuterDiagonal.mono N r R b.room
  have : Mono b.torus.hom.hom := mono_of_mono _ b.rep.hom.hom
  have hT : IsSplitTorus (𝕋).toGrp := isSplitTorus_splitTorus _
  let := (reductive m d).isAffineHom
  let := (reductive m d).smooth
  exact ⟨hT, IsTorus.isClosedSubgroup_of_mono hT.isTorus _⟩

/-- Genericity uses only the pattern of hyperbolic pairs. -/
theorem generic : IsGenericCocharacter b.torus (weight N r F (exponent N r) b.room) := by
  let := (reductive m d).isAffineHom
  let := (reductive m d).smooth
  exact OuterDiagonal.generic N r F b.torus b.rep b.torus_rep b.room

/-- If the number of displayed pairs attains the split rank, this gives a rational chart. -/
def chart (h : splitRank (scheme m d) ≤ r) : LocalGroup.RationalChart F where
  G := scheme m d
  reductive := reductive m d
  T := 𝕋
  i := b.torus
  maximal := b.split.isMaximalSplitTorus_of_splitRank_le (ULift.{u} (Fin r)) (Iso.refl _)
    (by simpa [Nat.card_ulift] using h)
  ν := weight N r F (exponent N r) b.room
  generic := b.generic

end Frame
end Langlands.Endoscopy.EvenOrthogonal.MatrixModel
