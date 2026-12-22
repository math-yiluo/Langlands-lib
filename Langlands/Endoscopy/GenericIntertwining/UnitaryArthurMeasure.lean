import Langlands.Endoscopy.GenericIntertwining.ArthurMeasure
import Langlands.Endoscopy.Classical.UnitaryJacquetCell
import Langlands.Group.GL.NormalizedCharacter
import Langlands.LocalFactor.Abelian.Padic

/-! # Arthur's measures on the same-Levi quotients of quasi-split unitary groups

For the unitary group `QuasiSplitUnitary.points F E b n` of the signed antidiagonal form
`J` (`J_{k, N-1-k} = (-1)^k`, `N = size b n`) over a quadratic extension `E/F` with
conjugation `σ`: an `F`-basis of each root space of the diagonal torus, made of the root
vectors `skew (E_q)` and `skew (δ E_q)` for a nonzero `δ` of trace zero, and Arthur's measure
on `(N_Q ∩ N_{Q'}) \ N_{Q'}`, the measure `arthurMeasure` of these root vectors, a measure on
`F` and factors that turn the product measures into the measure of the Chevalley basis
`{E_{kl}}` of the splitting (Arthur 2013, §2.3, p. 82; AGIKMS, §1.2, p. 17).
-/

noncomputable section

open MeasureTheory Matrix
open scoped ENNReal NNReal Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

namespace UnitaryArthurMeasure

open QuasiSplitUnitary
open SplitBC (Family size)

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
  (b : Family) (n : ℕ)

/-- A nonzero element `δ` of `E` with `σ δ = -δ` (of trace zero over `F`), chosen by
`Classical.epsilon`; such elements exist since `σ ≠ 1` and the characteristic is `0`, and then
`1, δ` is a basis of `E` over `F`. -/
def traceZero : E.Carrier :=
  Classical.epsilon fun e : E.Carrier => e ≠ 0 ∧ conjugation F E e = -e

/-- The projection `A ↦ A - Jᵀ σ(A)ᵀ J` (with `J = signedAntidiagonal`, `J⁻¹ = Jᵀ`) onto the
Lie algebra `{X | Xᵀ J + J σ(X) = 0}` of the unitary group `points F E b n`; for `a ∈ E`,
`skew (a E_{kl}) = a E_{kl} - (-1)^{k+l} σ(a) E_{l' k'}`, where `k' = N - 1 - k`. -/
def skew (A : Matrix (Fin (size b n)) (Fin (size b n)) E.Carrier) :
    Matrix (Fin (size b n)) (Fin (size b n)) E.Carrier :=
  A - (Shimura.KottwitzDual.signedAntidiagonal (size b n) E.Carrier)ᵀ *
    (A.map (conjugation F E))ᵀ * Shimura.KottwitzDual.signedAntidiagonal (size b n) E.Carrier

/-- One position for each root space of the diagonal torus: the off-diagonal positions
`(k, l)` with `k + l + 1 ≤ N`. The positions `(k, l)` and `(l', k')` give the same root space,
and exactly one of them is kept; on the antidiagonal (`l = k'`) they coincide. -/
def roots : Finset (Fin (size b n) × Fin (size b n)) :=
  Finset.univ.filter fun q => q.1 ≠ q.2 ∧ q.1.val + q.2.val + 1 ≤ size b n

/-- The root vector of index `(q, e)`: `skew (E_q)` for `e = false` and `skew (δ E_q)` for
`e = true`, with `δ = traceZero F E`, halved on the antidiagonal. Off the antidiagonal the two
form an `F`-basis of the root space of `q`, the matrices with entry `a ∈ E` at `q`, entry
`-(-1)^{k+l} σ(a)` at `(l', k')` and zeros elsewhere (entries `1` and `δ` at `q`). On the
antidiagonal the root space is a line over `F`: `E_q` for `N` even (and the vector of
`e = true` is `0`), `δ E_q` for `N` odd (and the vector of `e = false` is `0`). -/
def rootVector (q : Fin (size b n) × Fin (size b n)) (e : Bool) :
    Matrix (Fin (size b n)) (Fin (size b n)) E.Carrier :=
  (if q.1.val + q.2.val + 1 = size b n then (2 : E.Carrier)⁻¹ else 1) •
    skew F E b n (Matrix.single q.1 q.2 (if e then traceZero F E else 1))

/-- The factor of the index `(q, e)`, with `|·|_E` the normalized absolute value of `E`
(`|x|_E = |N_{E/F} x|_F`): `|2δ|_E^{1/4}` off the antidiagonal (so `|2δ|_E^{1/2}` for each
root space, which makes the product measure the self-dual measure of `E` with respect to
`ψ ∘ Tr_{E/F}`), `|δ|_E^{1/2}` on the antidiagonal for `e = true` and `1` there for
`e = false`. These are the absolute values `|x|_E^{1/2}` of the Jacobians `x` of the
coordinates in the Chevalley basis `{E_{kl}}`. -/
def factor (q : Fin (size b n) × Fin (size b n)) (e : Bool) : ℝ≥0∞ :=
  let absE := (PadicField.canonicalTopologicalData E).normalizedAbsHom
  if q.1.val + q.2.val + 1 = size b n then
    (if e then (((absE (traceZero F E)) ^ ((2 : ℝ)⁻¹) : ℝ≥0) : ℝ≥0∞) else 1)
  else (((absE (2 * traceZero F E)) ^ ((4 : ℝ)⁻¹) : ℝ≥0) : ℝ≥0∞)

/-- The root vectors `rootVector F E b n q e`, indexed by `roots b n × Bool`. -/
def rootVectors (i : roots b n × Bool) : Matrix (Fin (size b n)) (Fin (size b n)) E.Carrier :=
  rootVector F E b n i.1.val i.2

/-- The factors `factor F E b n q e`, indexed by `roots b n × Bool`. -/
def factors (i : roots b n × Bool) : ℝ≥0∞ :=
  factor F E b n i.1.val i.2

end UnitaryArthurMeasure

open UnitaryArthurMeasure LocalFactor.PadicAbelian in
/-- Arthur's measure on `(N_Q ∩ N_{Q'}) \ N_{Q'}` for the quasi-split unitary group
`QuasiSplitUnitary.points F E b n`, Borel for the quotient topology: `arthurMeasure` of the
root vectors `rootVectors F E b n` with the factors `factors F E b n` and the measure `μF` on
`F`, that is, the image under `t ↦ (N_Q ∩ N_{Q'}) exp (∑ t_i X_i)` of the product of copies
of `μF` over the indices `i` whose root groups lie in `N_{Q'}` but not in `N_Q`, scaled by the
product of their factors. For `Q, Q'` with Levi factor `M` in the set of conjugates of the
standard parabolics, this is the measure of Arthur (2013), §2.3, p. 82, defined by the
Chevalley basis of the splitting and the measure on `F` that is self-dual with respect to
`ψ`. -/
def unitaryArthurMeasure {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    (b : SplitBC.Family) (n : ℕ) {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier}
    (μF : SelfDualHaar (PadicField.canonicalTopologicalData F) ψ)
    {M : Subgroup (QuasiSplitUnitary.points F E b n)} (Q Q' : LeviParabolic M) :
    @Measure (WeylQuotient Q.N Q'.N 1) (borel _) :=
  arthurMeasure μF.val.measure (rootVectors F E b n) (factors F E b n) Q Q'

end Langlands.Endoscopy.GenericIntertwining
