import Langlands.Endoscopy.GenericIntertwining.ArthurMeasure
import Langlands.Endoscopy.Classical.EvenOrthogonalJacquetCell
import Langlands.Endoscopy.Classical.TitsEvenFull
import Langlands.Group.GL.NormalizedCharacter
import Langlands.LocalFactor.Abelian.Padic

/-! # Arthur's measures on the same-Levi quotients of quasi-split `SO_{2m+2}` and `O_{2m+2}`

For the matrix model `EvenOrthogonal.MatrixModel.points m d` of the quasi-split special
orthogonal group of the form `EvenOrthogonal.form m d`, and for the full orthogonal group
`ClassicalTits.Even.fullPoints m d` in the same coordinates: the root vectors of the
Chevalley basis of the splitting, and Arthur's measure on `(N_Q ∩ N_{Q'}) \ N_{Q'}`, the
measure `arthurMeasure` of these root vectors and a measure on `F` (Arthur 2013, §2.3, p. 82;
AGIKMS, §1.2, p. 17). When `d = r²` is a square the root vectors are those of the split
coordinates `wingBasis m r`; otherwise they are the rational root vectors at the positions of
the matrix model, and the measures on the two-dimensional root spaces of the roots `± e_i`
carry the factors `|4d|^{∓1/2}` that turn them into the measures of the Chevalley basis.
-/

noncomputable section

open MeasureTheory Matrix
open scoped ENNReal NNReal Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

namespace Langlands.Endoscopy.GenericIntertwining

namespace EvenOrthogonalArthurMeasure

open EvenOrthogonal.MatrixModel

universe u

variable (m : ℕ) {K : Type u} [Field K]

/-- The projection `A ↦ A - J⁻¹ Aᵀ J` onto the Lie algebra `{X | Xᵀ J + J X = 0}` of the
orthogonal group of a symmetric invertible matrix `J`. -/
def skew (J : GeneralLinear (SplitBC.size .sp (m + 1)) K) (A : Matrix (Coord m) (Coord m) K) :
    Matrix (Coord m) (Coord m) K :=
  A - ((J⁻¹ : GeneralLinear (SplitBC.size .sp (m + 1)) K) : Matrix (Coord m) (Coord m) K) *
    Aᵀ * (J : Matrix (Coord m) (Coord m) K)

/-- One position for each root: the off-diagonal positions `(i, j)` with
`i + j + 1 < 2m + 2`. The positions `(i, j)` and `(π j, π i)`, where `π` is `pairPerm m`, give
the same line in the Lie algebra, and exactly one of them is kept; the antidiagonal, where
`skew` vanishes off the binary plane, and the two positions of the binary plane itself are
left out. -/
def roots : Finset (Coord m × Coord m) :=
  Finset.univ.filter fun q => q.1 ≠ q.2 ∧ q.1.val + q.2.val + 1 < SplitBC.size .sp (m + 1)

variable [NeZero (2 : K)]

/-- The root vector at the position `q` in the split coordinates of a square root `r` of
`d`: `W (E_q - E_{q.2', q.1'}) W⁻¹` with `W = wingBasis m r` and `i' = 2m+1-i`, the
Chevalley basis of the split form `splitGram m` (antidiagonal of ones) carried to the
coordinates of the matrix model. -/
def splitRootVector (r : K) (hr : r ≠ 0) (q : Coord m × Coord m) :
    Matrix (Coord m) (Coord m) K :=
  (wingBasis m r hr : Matrix (Coord m) (Coord m) K) *
    skew m (splitGram m) (Matrix.single q.1 q.2 1) *
      (((wingBasis m r hr)⁻¹ : GeneralLinear (SplitBC.size .sp (m + 1)) K) :
        Matrix (Coord m) (Coord m) K)

/-- The rational root vector at the position `q`: `skew (E_q)` for the Gram matrix
`gramUnit m d`, that is `E_{ab} - (c_a / c_b) E_{π b, π a}` for `q = (a, b)`, where `c` is
`gramCoeff m d` and `π` is `pairPerm m`. -/
def rootVector (d : Kˣ) (q : Coord m × Coord m) : Matrix (Coord m) (Coord m) K :=
  skew m (gramUnit m d) (Matrix.single q.1 q.2 1)

/-- The factor of the position `q` when `d` is not a square: `|4d|^{-1/4}` at the positions
`(i, m)` and `(i, m + 1)` of the positive roots `e_i` (`i < m`), `|4d|^{1/4}` at the positions
`(m, i)` and `(m + 1, i)` of the negative roots `-e_i`, and `1` elsewhere; `|·|` is the
normalized absolute value of `F`. -/
def binaryFactor {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (d : F.Carrierˣ)
    (q : Coord m × Coord m) : ℝ≥0∞ :=
  let a : ℝ≥0 := (PadicField.canonicalTopologicalData F).normalizedAbsHom (4 * d.val)
  if (q.1 ≠ mid m ∧ q.1 ≠ mid' m) ∧ (q.2 = mid m ∨ q.2 = mid' m) then
    ((a ^ (-(4 : ℝ)⁻¹) : ℝ≥0) : ℝ≥0∞)
  else if (q.1 = mid m ∨ q.1 = mid' m) ∧ (q.2 ≠ mid m ∧ q.2 ≠ mid' m) then
    ((a ^ ((4 : ℝ)⁻¹) : ℝ≥0) : ℝ≥0∞)
  else 1

open scoped Classical in
/-- The root vectors of `SO_{2m+2}` indexed by `roots m`: `splitRootVector m r q` for the
square root `r` of `d` chosen by `Classical.choose` when `d` is a square, and the rational
`rootVector m d q` otherwise. -/
def rootVectors {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (d : F.Carrierˣ) (q : roots m) :
    Matrix (Coord m) (Coord m) F.Carrier :=
  if h : ∃ r : F.Carrier, r ^ 2 = d.val then
    splitRootVector m h.choose (wing_ne_zero ⟨h.choose, h.choose_spec⟩) q.val
  else rootVector m d q.val

open scoped Classical in
/-- The factors of the root vectors `rootVectors m F d`: all `1` when `d` is a square, and
`binaryFactor m F d q` otherwise. -/
def factors {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (d : F.Carrierˣ) (q : roots m) :
    ℝ≥0∞ :=
  if ∃ r : F.Carrier, r ^ 2 = d.val then 1 else binaryFactor m F d q.val

end EvenOrthogonalArthurMeasure

open EvenOrthogonalArthurMeasure EvenOrthogonal.MatrixModel LocalFactor.PadicAbelian in
/-- Arthur's measure on `(N_Q ∩ N_{Q'}) \ N_{Q'}` for `EvenOrthogonal.MatrixModel.points m d`,
Borel for the quotient topology: `arthurMeasure` of the root vectors `rootVectors m F d` with
the factors `factors m F d`. When `d` is a square these are the root vectors of the split
coordinates of the chosen square root `r` of `d`, with all factors `1`; otherwise they are the
rational root vectors at the positions `roots m`, with the factors `binaryFactor m F d`. For
`Q, Q'` with Levi factor `M` in the set of conjugates of the standard parabolics, this is the
measure of Arthur (2013), §2.3, p. 82, defined by the Chevalley basis of the splitting and the
measure on `F` that is self-dual with respect to `ψ`. -/
def evenOrthogonalArthurMeasure {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ)
    (d : F.Carrierˣ) {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier}
    (μF : SelfDualHaar (PadicField.canonicalTopologicalData F) ψ)
    {M : Subgroup (points m d)} (Q Q' : LeviParabolic M) :
    @Measure (WeylQuotient Q.N Q'.N 1) (borel _) :=
  arthurMeasure μF.val.measure (rootVectors m F d) (factors m F d) Q Q'

open EvenOrthogonalArthurMeasure ClassicalTits.Even LocalFactor.PadicAbelian in
/-- Arthur's measure on `(N_Q ∩ N_{Q'}) \ N_{Q'}` for the full orthogonal group
`ClassicalTits.Even.fullPoints m d`: `arthurMeasure` of the same root vectors and factors as
`evenOrthogonalArthurMeasure` (the unipotent radicals of `O_{2m+2}` lie in `SO_{2m+2}`, and
the two groups have the same Lie algebra and the same splitting). -/
def fullOrthogonalArthurMeasure {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ)
    (d : F.Carrierˣ) {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier}
    (μF : SelfDualHaar (PadicField.canonicalTopologicalData F) ψ)
    {M : Subgroup (fullPoints m d)} (Q Q' : LeviParabolic M) :
    @Measure (WeylQuotient Q.N Q'.N 1) (borel _) :=
  arthurMeasure μF.val.measure (rootVectors m F d) (factors m F d) Q Q'

end Langlands.Endoscopy.GenericIntertwining
