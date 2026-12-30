import Langlands.Global.SplitBCPlaceIntertwining
import Langlands.Global.SplitBCGenericParameter

/-!
# Unramified data of the same-Levi intertwining integrals of split `Sp_{2n}` and `SO_{2n+1}`

Let `v` be a finite place of a number field `K`, `F_v = CompletionPadic.padicField v` the
`p`-adic field of `K_v`, `M` the standard Levi subgroup of the cuts `c` of the matrix model
`SplitBC.points b n F_v`, and `Q`, `Q'` the local chamber parabolics with Levi `M` of the labels
`-e`, `-e'` (the `K_v`-points of the global parabolics `P`, `P'` of the chamber weights `e`, `e'`).
This module defines the data of the Gindikin–Karpelevich formula for the intertwining integral
over `(N_Q ∩ N_{Q'}) \ N_{Q'}`.

* `coordinateValue t k`: the value at the diagonal coordinate `k` of the unramified character
  `χ_t` of the diagonal torus `diag(a_1, …, a_n, (1), a_n⁻¹, …, a_1⁻¹)` attached to
  `t ∈ (ℂˣ)^n`, at the cocharacter `a_k = ϖ`; that is `t_k`, `t_{k'}⁻¹` or `1`.
* `corootValue t q = χ_t(α^∨(ϖ))` for the root `α` at the position `q` (indexing of
  `SplitBCArthurMeasure.roots`).
* `unramifiedConstant v μF he he' t = vol((N_Q ∩ N_{Q'})(𝒪_v) \ N_{Q'}(𝒪_v)) ·
  ∏_β (1 - q_v⁻¹ z_β) / (1 - z_β)`, `z_β = χ_t((-β)^∨(ϖ))`, over the roots `β` of
  `N_{Q'} ∩ N̄_Q` (`ArthurMeasure.movingRoots`).
* `leviBorel`, `leviIntegralSubgroup`: the upper triangular Borel subgroup `B_M` of `M` and the
  intersection `K_M` of `M` with the integral subgroup `integralSubgroup K b n v`.
* `chamberSatakeCharacter v he t = χ_t δ_{B_Q}^{1/2}` on `B_M`, with `B_Q = B_M N_Q`.

Source: J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, §2.3, pp. 84–85 (the factorization (2.3.13)–(2.3.14) over the places, whose unramified
places Arthur leaves implicit); the integral is computed by the formula of Gindikin–Karpelevich
in the form of Langlands, *Euler products* (1971), and W. Casselman, *The unramified principal
series of p-adic groups I*, Compos. Math. 40 (1980), Theorem 3.1.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Langlands.PadicField.CanonicalLocalField

set_option autoImplicit false

namespace Langlands.Global.ClassicalMatrixModel

open _root_.Langlands.Global _root_.Langlands.GroupScheme _root_.Langlands.Endoscopy
open _root_.Langlands.Endoscopy.GenericIntertwining _root_.Langlands.Global.AdelicGroupPoints

variable {K : Type u} [Field K] [NumberField K] {b : SplitBC.Family} {n : ℕ}

variable (b n) in
/-- The value at the diagonal coordinate `k` of the unramified character `χ_t` of the diagonal
torus `diag(a_1, …, a_n, (1), a_n⁻¹, …, a_1⁻¹)` attached to `t ∈ (ℂˣ)^n`, at a uniformizer in
the coordinate `k`: `t_k` for `k < n`, `t_{k'}⁻¹` for `k' = rev k < n`, and `1` at the middle
coordinate of `SO_{2n+1}`. -/
def coordinateValue (t : Fin n → ℂˣ) (k : SplitBC.Index b n) : ℂˣ :=
  if h : k.val < n then t ⟨k.val, h⟩
  else if h' : k.rev.val < n then (t ⟨k.rev.val, h'⟩)⁻¹ else 1

variable (b n) in
/-- The value `χ_t(α^∨(ϖ))` of the unramified character `χ_t` at the coroot of the root `α` at
the position `q = (i, j)` (the root `diag(d) ↦ d_i / d_j`), with `y_k = coordinateValue t k`:
`y_i` for the long roots `±2 e_k` of `Sp_{2n}` (positions `(i, i')`), `(y_i / y_j)^2` for the
short roots `±e_k` of `SO_{2n+1}` (positions meeting the middle coordinate), and `y_i / y_j`
otherwise. -/
def corootValue (t : Fin n → ℂˣ) (q : SplitBC.Index b n × SplitBC.Index b n) : ℂˣ :=
  if b = .sp ∧ q.2 = q.1.rev then coordinateValue b n t q.1
  else if b = .oddSO ∧ (q.1.val = n ∨ q.2.val = n) then
    (coordinateValue b n t q.1 / coordinateValue b n t q.2) ^ 2
  else coordinateValue b n t q.1 / coordinateValue b n t q.2

section Local

variable {p : ℕ} [Fact p.Prime]

variable (b) in
/-- The standard Levi subgroup `M` of the cuts `c` in the matrix model over the `p`-adic field
`F`. -/
abbrev localLevi (F : PadicField.{u} p) (c : EvenOrthogonal.Cuts n) :
    Subgroup (SplitBC.points b n F.Carrier) :=
  (SplitBC.standardParabolic (b := b) F c).M

/-- The local chamber parabolic of the label `-e` over the `p`-adic field `F`, for a chamber
weight `e` of the cuts `c`: the parabolic with Levi `M` whose points over a field identified
with `K_v` are the `K_v`-points of the global parabolic `P` of `e`. -/
abbrev localChamberParabolic (F : PadicField.{u} p) {c : EvenOrthogonal.Cuts n}
    {e : SplitBC.Index b n → ℤ} (he : IsChamberWeight K b n c e) :
    LeviParabolic (localLevi b F c) :=
  SplitBC.chamberParabolic F c (fun x => -e x) he.isChamberLabel_neg

/-- The roots `β` of `N_{Q'}` that are not roots of `N_Q`, that is the roots of `N_{Q'} ∩ N̄_Q`,
for the local chamber parabolics `Q`, `Q'` of the labels `-e`, `-e'` over `F`
(`ArthurMeasure.movingRoots` for the root vectors of `SplitBCArthurMeasure`). -/
def localMovingRoots (F : PadicField.{u} p) {c : EvenOrthogonal.Cuts n}
    {e e' : SplitBC.Index b n → ℤ} (he : IsChamberWeight K b n c e)
    (he' : IsChamberWeight K b n c e') : Finset (SplitBCArthurMeasure.roots b n) :=
  ArthurMeasure.movingRoots F.Carrier
    (fun q : SplitBCArthurMeasure.roots b n => SplitBCArthurMeasure.rootVector b n F.Carrier q.val)
    (localChamberParabolic F he).N (localChamberParabolic F he').N

variable (b) in
/-- The upper triangular Borel subgroup `B_M` of the standard Levi subgroup `M` over `F`. -/
def leviBorel (F : PadicField.{u} p) (c : EvenOrthogonal.Cuts n) : Subgroup (localLevi b F c) :=
  (_root_.Langlands.GeneralLinear.upperTriangularSubgroup (SplitBC.size b n) F.Carrier).comap
    ((SplitBC.points b n F.Carrier).subtype.comp (localLevi b F c).subtype)

open scoped Classical in
/-- The positions `q` of the roots of the Borel subgroup `B_Q = B_M N_Q` of the local chamber
parabolic `Q` of the label `-e` over `F`: the upper triangular roots of `M` together with the
roots of `N_Q` (a root lies in a subgroup when its root group `s ↦ exp (s X_q)` does). -/
def chamberBorelRoots (F : PadicField.{u} p) {c : EvenOrthogonal.Cuts n}
    {e : SplitBC.Index b n → ℤ} (he : IsChamberWeight K b n c e) :
    Finset (SplitBC.Index b n × SplitBC.Index b n) :=
  (SplitBCArthurMeasure.roots b n).filter fun q =>
    (q.1 < q.2 ∧ ∀ s : F.Carrier,
        ArthurMeasure.MatrixIn (localLevi b F c)
          (ArthurMeasure.expMat (s • SplitBCArthurMeasure.rootVector b n F.Carrier q))) ∨
      ∀ s : F.Carrier,
        ArthurMeasure.MatrixIn (localChamberParabolic F he).N
          (ArthurMeasure.expMat (s • SplitBCArthurMeasure.rootVector b n F.Carrier q))

variable (b) in
/-- The subgroup `K_M` of the standard Levi subgroup `M` over a `p`-adic field `F` identified
with `K_v` by `eF`: the elements lying, under the identification `finitePointsHomeomorph` of the
matrix model over `F` with `G(K_v)`, in the integral subgroup `integralSubgroup K b n v`. -/
def leviIntegralSubgroup (F : PadicField.{u} p) (v : FinitePlace K)
    (eF : F.Carrier ≃+* placeCompletion K (.inr v)) (heF : Continuous eF)
    (heF' : Continuous eF.symm) (c : EvenOrthogonal.Cuts n) : Subgroup (localLevi b F c) :=
  (integralSubgroup K b n v).comap
    ((finitePointsHomeomorph (b := b) (n := n) v F eF heF heF').toMulEquiv.toMonoidHom.comp
      (localLevi b F c).subtype)

end Local

/-- **The unramified constant of the local intertwining integral.** For a finite place `v`, the
self-dual Haar measure `μF` of a character of `K_v`, chamber weights `e`, `e'` of the cuts `c`
and `t ∈ (ℂˣ)^n`: the product of the volume `localIntegralVolume v μF he he'` of
`(N_Q ∩ N_{Q'})(𝒪_v) \ N_{Q'}(𝒪_v)` and of
`∏_β (1 - q_v⁻¹ z_β) / (1 - z_β)`, `z_β = corootValue t β⁻¹ = χ_t((-β)^∨(ϖ))`, over the roots
`β` of `N_{Q'}` not in `N_Q` (the roots of `N_{Q'} ∩ N̄_Q`) for the local chamber parabolics
`Q`, `Q'` of the labels `-e`, `-e'` over `F_v = CompletionPadic.padicField v`.
This rational formula computes the integral when every moving `|z_β| < 1`.
Division at a pole is only a convention of the field operations. -/
def unramifiedConstant (v : FinitePlace K)
    {ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter (CompletionPadic.padicField v).Carrier _
      (PadicField.canonicalTopologicalData (CompletionPadic.padicField v)).topology}
    (μF : LocalFactor.PadicAbelian.SelfDualHaar
      (PadicField.canonicalTopologicalData (CompletionPadic.padicField v)) ψ)
    {c : EvenOrthogonal.Cuts n} {e e' : SplitBC.Index b n → ℤ} (he : IsChamberWeight K b n c e)
    (he' : IsChamberWeight K b n c e') (t : Fin n → ℂˣ) : ℂ :=
  ((localIntegralVolume v μF he he').toReal : ℂ) *
    ∏ q ∈ localMovingRoots (CompletionPadic.padicField v) he he',
      (1 - (placeResidueCard v : ℂ)⁻¹ * ((corootValue b n t q.val)⁻¹ : ℂˣ)) /
        (1 - ((corootValue b n t q.val)⁻¹ : ℂˣ))

/-- **The Satake character of `B_Q`.** For `t ∈ (ℂˣ)^n`, the function on the standard Levi
subgroup `M` over `F_v = CompletionPadic.padicField v` whose restriction to `B_M` is the character
`χ_t δ_{B_Q}^{1/2}`, `B_Q = B_M N_Q`:
`m ↦ ∏_{i < n} t_i^{ord_v m_{ii}} · ∏_{q = (i, j)} q_v^{-(ord_v m_{ii} - ord_v m_{jj}) / 2}`, the
second product over the positions of the roots of `B_Q` (`chamberBorelRoots`). -/
def chamberSatakeCharacter (v : FinitePlace K) {c : EvenOrthogonal.Cuts n}
    {e : SplitBC.Index b n → ℤ} (he : IsChamberWeight K b n c e) (t : Fin n → ℂˣ)
    (m : localLevi b (CompletionPadic.padicField v) c) : ℂ :=
  let ord : SplitBC.Index b n → ℤ := fun k =>
    placeOrd v (finiteCompletionEquiv v
      ((((m : SplitBC.points b n (CompletionPadic.padicField v).Carrier) :
          _root_.Langlands.GeneralLinear (SplitBC.size b n)
            (CompletionPadic.padicField v).Carrier) :
        Matrix (SplitBC.Index b n) (SplitBC.Index b n) (CompletionPadic.padicField v).Carrier)
        k k))
  (∏ i : Fin n, (t i : ℂ) ^ ord (torusIndex b n i)) *
    ∏ q ∈ chamberBorelRoots (CompletionPadic.padicField v) he,
      ((placeResidueCard v ^ (-(((ord q.1 : ℝ) - (ord q.2 : ℝ)) / 2)) : ℝ) : ℂ)

end Langlands.Global.ClassicalMatrixModel
