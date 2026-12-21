import Langlands.Endoscopy.GenericIntertwining.ArchimedeanForms
import Langlands.Endoscopy.Classical.UnitaryParabolic
import Langlands.Endoscopy.Classical.EvenOrthogonalMatrixModel

/-! # Archimedean quasi-split classical matrix groups -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura Langlands.Shimura.KottwitzDual
open SelfDualBlocks EvenOrthogonal.MatrixModel
open scoped _root_.Matrix

variable {K : Type*} [RCLike K]

/-- A signed permutation matrix is unitary in the positive definite metric. -/
theorem signed_unitary {N : ℕ} (σ : Equiv.Perm (Fin N)) (c : Fin N → Kˣ)
    (hc : ∀ i, c i = 1 ∨ c i = -1) :
    (monomial σ c).valᴴ = ((monomial σ c)⁻¹).val := by
  ext x y
  rw [Matrix.conjTranspose_apply, monomial_apply, monomial_inv_apply]
  rcases hc x with h | h <;> by_cases hxy : y = σ x <;> simp [h, hxy]

section BC

open SplitBC

variable (b : Family) (n : ℕ) (K : Type*) [RCLike K]

abbrev bcHull := UnitaryGroup.ofForm (AlgHom.id K K) (gram b n K)

theorem bc_gram_unitary : (gram b n K)ᴴ = ((gramUnit b n K)⁻¹).val := by
  rw [← coe_gramUnit]
  apply signed_unitary
  intro i
  unfold gramSign
  split <;> simp

/-- The full isometry group used as the hull for symplectic and odd orthogonal groups. -/
def bcModel (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (Mat b n K)).IsPositive) :
    IsometryModel (bcHull b n K) where
  form := transpose
  dagger := AlgebraInvolution.ofStar
  positive := hp
  commute _ := rfl
  gram := gramUnit b n K
  normalized := Units.ext (by
    change (gramUnit b n K).valᴴ = ((gramUnit b n K)⁻¹).val
    rw [coe_gramUnit, bc_gram_unitary])
  mem g := by
    rw [coe_gramUnit]
    rfl

theorem bc_open : IsOpen {g : bcHull b n K | (g : GeneralLinear _ K) ∈ points b n K} := by
  cases b with
  | sp =>
    have h : {g : bcHull .sp n K | (g : GeneralLinear _ K) ∈ points .sp n K} = Set.univ :=
      Set.eq_univ_of_forall fun g => ⟨g.property, Subgroup.mem_top _⟩
    rw [h]
    exact isOpen_univ
  | oddSO =>
    have h := special_open (gramUnit .oddSO n K)
    unfold special isometries at h
    rw [coe_gramUnit] at h
    exact h

/-- Real reductive structure on the pinned B and C matrix carriers. -/
def bcGroup [IsModuleTopology ℝ (Mat b n K)]
    (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (Mat b n K)).IsPositive) :
    RealReductiveGroup (Mat b n K) (points b n K) :=
  (bcModel b n K hp).realize _ inf_le_left (bc_open b n K) (by
    intro g hg
    refine ⟨(bcModel b n K hp).dagger_mem hg.1, ?_⟩
    have hd := hg.2
    split_ifs at hd ⊢
    · have h : g.val.det = 1 := congrArg Units.val (MonoidHom.mem_ker.mp hd)
      apply MonoidHom.mem_ker.mpr
      apply Units.ext
      change (g.valᴴ).det = 1
      rw [Matrix.det_conjTranspose, h, star_one]
    · exact Subgroup.mem_top _)

def bcReal : RealReductiveGroup (Mat b n ℝ) (points b n ℝ) :=
  bcGroup b n ℝ (isPositive_ofStar_realMatrix _)

def bcComplex : RealReductiveGroup (Mat b n ℂ) (points b n ℂ) :=
  bcGroup b n ℂ (isPositive_ofStar_complexMatrix _)

end BC

section Unitary

/-- The signed antidiagonal defines the same group with either convention for the
sesquilinear pairing. -/
def unitaryModel (N : ℕ) : IsometryModel (QuasiSplitUnitary.groupOf Complex.conjAe N) where
  form := AlgebraInvolution.ofStar
  dagger := AlgebraInvolution.ofStar
  positive := isPositive_ofStar_complexMatrix _
  commute _ := rfl
  gram := signedAntidiagonalUnit N ℂ
  normalized := by
    apply Units.ext
    change (signedAntidiagonal N ℂ)ᴴ = (signedAntidiagonal N ℂ)ᵀ
    ext i j
    by_cases hij : i = j.rev <;> simp [Matrix.conjTranspose_apply, signedAntidiagonal, hij]
  mem g := QuasiSplitUnitary.mem_groupOf_iff_conjTranspose Complex.conjAe
    (by ext z; exact star_star z) g

/-- The quasi-split real unitary matrix group in both parities. -/
def unitaryReal (N : ℕ) : RealReductiveGroup (Matrix (Fin N) (Fin N) ℂ)
    (QuasiSplitUnitary.groupOf Complex.conjAe N) := (unitaryModel N).full

/-- The split unitary group in the first general linear coordinate. -/
abbrev unitarySplitReal := glReal
abbrev unitarySplitComplex := glComplex

end Unitary

section Even

variable (m : ℕ) (split : Bool) (K : Type*) [RCLike K]

/-- On the two middle coordinates the split form pairs the two axes, and the
nonsplit real form has the identity matrix. -/
def evenGram : GeneralLinear (SplitBC.size .sp (m+1)) K :=
  monomial (if split then Fin.revPerm else pairPerm m) 1

theorem evenGram_unitary : (evenGram m split K).valᴴ * (evenGram m split K).val = 1 := by
  have h : (evenGram m split K).valᴴ = ((evenGram m split K)⁻¹).val :=
    signed_unitary _ _ (fun _ => Or.inl rfl)
  rw [h, Units.inv_mul]

abbrev evenO := isometries (evenGram m split K)
abbrev evenSO := special (evenGram m split K)

abbrev evenMat := Matrix (Coord m) (Coord m) K

/-- Realizations in the normalized orthogonal coordinates. -/
def evenModel (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive) :
    IsometryModel (evenO m split K) :=
  bilinear (evenGram m split K) hp (evenGram_unitary m split K)

def orthogonalReal : RealReductiveGroup (evenMat m ℝ) (evenO m split ℝ) :=
  (evenModel m split ℝ (isPositive_ofStar_realMatrix _)).full

def specialReal : RealReductiveGroup (evenMat m ℝ) (evenSO m split ℝ) :=
  specialGroup _ (evenModel m split ℝ (isPositive_ofStar_realMatrix _)) rfl

def orthogonalComplex : RealReductiveGroup (evenMat m ℂ) (evenO m true ℂ) :=
  (evenModel m true ℂ (isPositive_ofStar_complexMatrix _)).full

def specialComplex : RealReductiveGroup (evenMat m ℂ) (evenSO m true ℂ) :=
  specialGroup _ (evenModel m true ℂ (isPositive_ofStar_complexMatrix _)) rfl

def evenRealInclusion : SmoothModel.OpenRealization (specialReal m split) (orthogonalReal m split) :=
  specialInclusion _ (evenModel m split ℝ (isPositive_ofStar_realMatrix _)) rfl

def evenComplexInclusion : SmoothModel.OpenRealization (specialComplex m) (orthogonalComplex m) :=
  specialInclusion _ (evenModel m true ℂ (isPositive_ofStar_complexMatrix _)) rfl

end Even
end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
