import Langlands.Global.EvenOrthogonalChamberLocalization
import Langlands.Global.EvenOrthogonalGenericParameter
import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalArthurMeasure
import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# The special-spherical intertwining integral of an even orthogonal group

The normalization on the minimal parabolic of the Levi uses the half modulus
of the whole source Borel. The compact and the self-dual ground measure remain
arguments of the integral. A one-dimensional deformation separates the regions
of integration for the two directions.
-/

noncomputable section

universe u

namespace Langlands.Global.EvenOrthogonalGroupScheme

open MeasureTheory
open _root_.Langlands.Endoscopy _root_.Langlands.Endoscopy.GenericIntertwining
open _root_.Langlands.Endoscopy.EvenOrthogonal.MatrixModel (Coord mid mid' points)
open scoped Langlands.PadicField.CanonicalLocalField

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ} (du : F.Carrierˣ)

/-- Choose an isotropic line in the split plane and use `none` only for the
anisotropic plane. The last Satake coordinate is then a dummy coordinate. -/
def IsSphericalDatum (z : Option {r : F.Carrier // r ^ 2 = du.val})
    (t : Fin (m + 1) → ℂˣ) : Prop :=
  z = none → ¬ IsSquare du.val ∧ t (Fin.last m) = 1

/-- The standard Levi for the given cuts, with no wing. -/
abbrev localLevi (c : EvenOrthogonal.Cuts m) : Subgroup (points m du) :=
  (EvenOrthogonal.MatrixModel.standardParabolic F
    (⟨c, none⟩ : EvenOrthogonal.StandardFlag m du)).M

/-- The intersection of the standard minimal parabolic with the Levi. -/
def leviBorel (c : EvenOrthogonal.Cuts m) : Subgroup (localLevi F du c) :=
  (EvenOrthogonal.MatrixModel.standardParabolic F
    (⟨minimalCuts m, none⟩ : EvenOrthogonal.StandardFlag m du)).P.comap
    (localLevi F du c).subtype

/-- Orders of the diagonal characters on the minimal parabolic of the Levi.
At the last axis use the eigenvalue on the line specified by `z`, or order
zero in the anisotropic case. -/
def torusOrders (z : Option {r : F.Carrier // r ^ 2 = du.val}) (g : points m du)
    (i : Fin (m + 1)) : ℤ :=
  let A : Matrix (Coord m) (Coord m) F.Carrier := g.val.val
  let ord := (PadicField.canonicalTopologicalData F).ord
  if hi : i.val < m then
    let j := outerCoord m ⟨i.val, hi⟩
    ord (A j j)
  else
    match z with
    | none => 0
    | some r => ord (A (mid m) (mid m) + r.val * A (mid' m) (mid m))

/-- Order of the product of the positive absolute roots in `B_M N_Q`. For
each of `εᵢ - εⱼ` and `εᵢ + εⱼ` with `i < j`, the standard orientation
is used in a tie, which is precisely the case of a Levi root. -/
def chamberRootOrder (lab : Coord m → ℤ) (o : Fin (m + 1) → ℤ) : ℤ :=
  let w := fun i : Fin (m + 1) => -lab (SplitBC.row .sp i)
  ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if i < j then
    (if w i - w j ≥ 0 then o i - o j else -(o i - o j)) +
    (if w i + w j ≥ 0 then o i + o j else -(o i + o j))
  else 0

/-- On `leviBorel` this is the inducing character times the square root of
the modulus of `B_M N_Q`. -/
def chamberSatakeCharacter (z : Option {r : F.Carrier // r ^ 2 = du.val})
    {c : EvenOrthogonal.Cuts m} (lab : Coord m → ℤ) (t : Fin (m + 1) → ℂˣ)
    (b : localLevi F du c) : ℂ :=
  let o := torusOrders F du z b.val
  let q : ℝ := (PadicField.canonicalTopologicalData F).residueCardinality
  (∏ i, (t i : ℂ) ^ o i) * ((q ^ (-(chamberRootOrder lab o : ℝ) / 2) : ℝ) : ℂ)

/-- Deform the Satake parameter by the difference of the source and target
weights. Interchanging the labels changes `s` to `-s`. -/
def chamberDeformation (lab lab' : Coord m → ℤ) (t : Fin (m + 1) → ℂˣ)
    (s : ℂ) (i : Fin (m + 1)) : ℂˣ :=
  let q : ℝ := (PadicField.canonicalTopologicalData F).residueCardinality
  let a := lab' (SplitBC.row .sp i) - lab (SplitBC.row .sp i)
  t i * Units.mk0 (Complex.exp (-s * (a : ℂ) * Real.log q)) (Complex.exp_ne_zero _)

variable {du} {c : EvenOrthogonal.Cuts m} {lab lab' : Coord m → ℤ}
  (h : SplitBC.IsChamberLabel (b := .sp) c.widen lab)
  (h' : SplitBC.IsChamberLabel (b := .sp) c.widen lab')
  (U : Subgroup (points m du)) (z : Option {r : F.Carrier // r ^ 2 = du.val})
  {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier}
  (μF : LocalFactor.PadicAbelian.SelfDualHaar (PadicField.canonicalTopologicalData F) ψ)

/-- The absolutely convergent integral at the identity of the normalized
right `U`-fixed section. The quotient function is required to descend from
the section on every representative. -/
def HasSphericalChamberIntegral (t : Fin (m + 1) → ℂˣ) (value : ℂ) : Prop :=
  let Q := localChamberParabolic F du c lab h
  let R := localChamberParabolic F du c lab' h'
  letI : MeasurableSpace (WeylQuotient Q.N R.N 1) := borel _
  let ν := evenOrthogonalArthurMeasure F m du μF Q R
  ∃ (f : points m du → ℂ) (fbar : WeylQuotient Q.N R.N 1 → ℂ),
    (∀ g : points m du, ∃ b ∈ leviBorel F du c, ∃ n ∈ Q.N, ∃ k ∈ U,
      g = b.val * n * k) ∧
    (∀ b ∈ leviBorel F du c, ∀ n ∈ Q.N, ∀ k ∈ U,
      f (b.val * n * k) = chamberSatakeCharacter F du z lab t b) ∧
    (∀ y : R.N, fbar (Quotient.mk _ y) = f y.val) ∧
    Integrable fbar ν ∧ (∫ y, fbar y ∂ν) = value

/-- A meromorphic function of the deformation variable fixed by its
absolutely convergent integrals on a right half-plane. Normal form fixes
removable values and assigns zero at a pole. -/
def IsSphericalChamberFactor (t : Fin (m + 1) → ℂˣ) (C : ℂ → ℂ) : Prop :=
  MeromorphicNFOn C Set.univ ∧
    ∃ R : ℝ, ∀ s : ℂ, R < s.re → AnalyticAt ℂ C s ∧
      HasSphericalChamberIntegral F h h' U z μF (chamberDeformation F lab lab' t s) (C s)

end Langlands.Global.EvenOrthogonalGroupScheme
