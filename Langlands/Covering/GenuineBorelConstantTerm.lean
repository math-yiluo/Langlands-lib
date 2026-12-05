import Langlands.Covering.GenuineEisensteinSeries
import Langlands.GroupScheme.Reductive.GeneralLinearWeyl
import Langlands.Group.GL.UpperBruhatFiltration

/-!
# The constant term along the Borel subgroup and the global intertwining integrals on a cover

Let `p : E →* GL_r(𝔸_K)` be a cover with a lift `s` of `GL_r(K)` and a family `U` of lifts of the
adelic unipotent radicals of the standard maximal block parabolic subgroups
(`UnipotentLiftFamily` of `Langlands.Covering.GenuineConstantTerms`). This module defines

* `borelConstantTerm U φ`, the averages of `φ` along the lifted radicals of the block shapes
  `(r - 1, 1)`, `(r - 2, 2)`, …, `(1, r - 1)`, applied in this order, for the Haar probability
  measures on their rational quotients. When `E` is a topological group, the block lifts are the
  restrictions of a continuous homomorphic lift `ũ` of the unipotent radical `N(𝔸_K)` of the upper
  triangular Borel subgroup, and `φ` is continuous and left invariant under `s(N(K))`, this is the
  constant term `e ↦ ∫_{N(K) \ N(𝔸_K)} φ(ũ(n) e) dn` for the Haar probability measure;
* `borelUnipotentLift U X`, the lift to `E` of the upper unitriangular matrix whose entries
  above the diagonal are those of `X`, as a product of lifts of column matrices;
* `IsCovolumeOneAdeleHaar μ`: `μ` is an additive Haar measure on `𝔸_K` for which `𝔸_K / K` has
  volume one;
* `borelIntertwiningIntegral U μ w f g`, the coordinate integral of `Y ↦ f(s(P_w)⁻¹ ñ(Y) g)`
  along the column section `ñ(Y) = borelUnipotentLift U (weylInversionMatrix w Y)`, which lies
  over the element of `N_w = N ∩ P_w N⁻ P_w⁻¹` with coordinates `Y` (the positions
  `permutationInversions r w⁻¹`), for the product of copies of a measure `μ` on `𝔸_K`; here `P_w`
  is the permutation matrix of `w` and `N⁻` the lower unitriangular group. Separately, when `μ` is
  an additive Haar measure, this product is a Haar measure on the base group `N_w(𝔸_K)`.

Under hypotheses stated with the declarations and on the module page, these are the constant term
and the operators `I_w` of Kazhdan and Patterson (Proposition II.1.2). For the operators these are:
compatible block lifts on the cover, the permutation lifted by the splitting `s` of `GL_r(K)`, a
covolume-one additive Haar measure `μ`, and a principal series section with integrable integrand.
Otherwise the choice of column section and the scale of `μ` can affect the value: replacing `μ` by
`c • μ` with `c > 0` multiplies the integral by `c` to the number of inversion coordinates of `w`,
so for the identity permutation, which has no coordinates, the value does not depend on the scale.
-/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.Covering.GenuineAutomorphic

open MeasureTheory Langlands.GeneralLinear Langlands.Global Langlands.Automorphic NumberField

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  [TopologicalSpace E] {p : E →* AdelicGL K r} {s : RationalGL K r →* E}

section ConstantTerm

variable [CompactSpace (AdeleQuotient K)]

/-- The average `e ↦ ∫ φ(u(X̃) e) dX` over the matrices `X` over `𝔸_K / K`, for the Haar
probability measure, where `X̃ = matrixLift X` is a set-theoretic choice of an adelic
representative of each entry. When `φ` is left invariant under the image under `u` of the
rational matrices, the integrand descends to a well-defined function on the matrix quotient, which
does not depend on the chosen representatives. When moreover `u` is a continuous homomorphic lift
through a continuous projection (as `U.lift h` through `p` for a topological cover), `u` is a
homeomorphism onto its image, with inverse induced by the projection, so it induces a homeomorphism
of `N_{a,b}(K) \ N_{a,b}(𝔸_K)` onto `u(N_{a,b}(K)) \ u(N_{a,b}(𝔸_K))`, `N_{a,b}` the radical of
block shape `(a, b)`; then the average is the integral over `u(N_{a,b}(K)) \ u(N_{a,b}(𝔸_K))` for
the Haar probability measure transported from the matrix quotient. Invariance alone does not give this: for a discontinuous `u` the quotient
of the images can carry no invariant probability measure (see the module page). The descended
integrand is a continuous function on the compact group of matrices over `𝔸_K / K` when `φ` and
`u` are continuous and multiplication on `E` is continuous; continuity of `φ` alone does not
suffice, since `u` may be any homomorphism. Unlike `constantTerm`, it is defined for every
function `φ`. -/
def blockUnipotentAverage {a b : ℕ} (u : AdelicBlockUnipotent K a b →* E) (φ : E → ℂ) (e : E) :
    ℂ :=
  ∫ X, constantTermIntegrand u φ e X ∂(matrixQuotientHaar K a b)

variable (U : UnipotentLiftFamily p s)

/-- The iterated block averages along `U`: `blockUnipotentAverage` along the lifted radicals
`U.lift` of the block shapes `(r - k, k)`, applied to `φ` for `k = 0, 1, …, r - 1` in this order
(the shape `(r, 0)` has the trivial radical; the radical of shape `(r - k, k)` consists of the
entries in rows `< r - k` of the last `k` columns). It is defined for every lift family and every
function.

It is the constant term along the unipotent radical `N` of the Borel subgroup when the lifts are
compatible: suppose that `E` is a topological group (with the given topology), that a continuous
homomorphism `ũ : N(𝔸_K) → E` lifts `N(𝔸_K)` through `p`
and restricts to `U.lift` on each block radical, and that `φ` is continuous and left invariant
under `s(N(K))`. Then each step is again left invariant under `s(N(K))`; after the step for
`(r - k, k)` the function is left invariant under `ũ` of the entries above the diagonal in the last
`k` columns, so the step for `(r - k - 1, k + 1)` integrates in effect over column `r - k - 1`
only; and Fubini's theorem along the normal subgroup of column `r - 1`, with induction on `r`,
gives `∫_{N(K) \ N(𝔸_K)} φ(ũ(n) e) dn` for the Haar probability measure. For the covers of
Kazhdan and Patterson the canonical lift of `N(𝔸_K)` is such a `ũ` (see the module page). For
lift families without such a `ũ` the iterated average and a single quotient integral along the
column product `borelUnipotentLift` can differ. -/
def borelConstantTerm (φ : E → ℂ) : E → ℂ :=
  (List.finRange r).foldl
    (fun Φ k => blockUnipotentAverage (U.lift (Nat.sub_add_cancel k.isLt.le)) Φ) φ

end ConstantTerm

section Lift

/-- The `j × (r - j)` block matrix whose first column is the part of column `j` of `X` above the
diagonal, and whose other columns vanish. Under `blockUnipotent` it gives the unipotent matrix
whose only nonzero entries off the diagonal are the entries `X i j`, `i < j`. -/
def borelColumnBlock {R : Type*} [Zero R] (X : Matrix (Fin r) (Fin r) R) (j : Fin r) :
    Matrix (Fin j) (Fin (r - j)) R :=
  Matrix.of fun i k => if (k : ℕ) = 0 then X (Fin.castLE j.isLt.le i) j else 0

variable (U : UnipotentLiftFamily p s)

/-- The lift through `U` of the unipotent matrix whose only nonzero entries off the diagonal are
the entries `X i j`, `i < j`, of column `j`. -/
def borelColumnLift (X : Matrix (Fin r) (Fin r) (Adeles K)) (j : Fin r) : E :=
  U.lift (Nat.add_sub_of_le j.isLt.le) (Multiplicative.ofAdd (borelColumnBlock X j))

/-- The lift through `U` of the upper unitriangular matrix `1 + X⁺`, where `X⁺` is the strictly
upper triangular part of `X`: the product `c_{r-1} ⋯ c_1 c_0` of the lifts `c_j` of the column
matrices (`borelColumnLift`) in decreasing order. In `GL_r(𝔸_K)` the matrix `1 + X⁺` is the
product of the column matrices `1 + y_j e_jᵀ` in decreasing order, `y_j` the part of column `j`
above the diagonal, because `e_kᵀ y_j = 0` for `j < k`. -/
def borelUnipotentLift (X : Matrix (Fin r) (Fin r) (Adeles K)) : E :=
  (List.ofFn fun j : Fin r => borelColumnLift U X j.rev).prod

end Lift

section Intertwining

/-- An additive Haar measure on `𝔸_K` for which the quotient `𝔸_K / K` has volume one: some
fundamental domain of the principal adeles has measure one. The self-dual measure for a
character of `𝔸_K` trivial on `K` is such a measure (Weil, *Basic Number Theory*, Ch. VII, §2). -/
def IsCovolumeOneAdeleHaar (μ : @Measure (Adeles K) (borel (Adeles K))) : Prop :=
  letI : MeasurableSpace (Adeles K) := borel _
  μ.IsAddHaarMeasure ∧
    ∃ F : Set (Adeles K), IsAddFundamentalDomain (principalAdeles K) F μ ∧ μ F = 1

/-- The matrix with the entries `Y` at the positions `permutationInversions r w⁻¹` and zero
elsewhere. These positions are the pairs `(i, j)` with `i < j` and `w⁻¹ j < w⁻¹ i`, the entries of
the upper unitriangular group `N_w = N ∩ P_w N⁻ P_w⁻¹`, where `P_w = permGL K w` sends `e_b` to
`e_{w b}` and `N⁻` is the lower unitriangular group. -/
def weylInversionMatrix {R : Type*} [Zero R] (w : Equiv.Perm (Fin r))
    (Y : permutationInversions r w⁻¹ → R) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j => if h : (i, j) ∈ permutationInversions r w⁻¹ then Y ⟨(i, j), h⟩ else 0

variable (U : UnipotentLiftFamily p s)

/-- The integrand `Y ↦ f(s(P_w)⁻¹ ñ(Y) g)` of the intertwining integral, `ñ(Y)` the lift of the
element of `N_w(𝔸_K)` with coordinates `Y`. -/
def borelIntertwiningIntegrand (w : Equiv.Perm (Fin r)) (f : E → ℂ) (g : E)
    (Y : permutationInversions r w⁻¹ → Adeles K) : ℂ :=
  f ((s (GroupScheme.GeneralLinear.permGL K w))⁻¹ *
    borelUnipotentLift U (weylInversionMatrix w Y) * g)

/-- The coordinate integral of `Y ↦ f(s(P_w)⁻¹ ñ(Y) g)` along the chosen column section
`ñ(Y) = borelUnipotentLift U (weylInversionMatrix w Y)`, over the coordinates `Y` of `N_w(𝔸_K)`
(the positions `permutationInversions r w⁻¹`), for the product of copies of the measure `μ`. It is
Bochner's integral: the value where the integrand is integrable and `0` otherwise.

Separately, when `μ` is an additive Haar measure, the product is a Haar measure on the base group
`N_w(𝔸_K)`; this alone does not identify the integral with an operator of the source, since the
column section depends on `U` and the integral scales with `μ`. It is the operator
`I_w f (g) = ∫_{N_w(𝔸_K)} f(w⁻¹ ñ g) dn` of Kazhdan and Patterson (Proposition II.1.2) when the
block lifts are compatible (restrictions of a continuous homomorphic lift `ũ` of `N(𝔸_K)` to the
cover, so that `ñ(Y)` is `ũ` of the element with coordinates `Y`), `w` is lifted as `s(P_w)` by the
splitting of `GL_r(K)`, `μ` satisfies `IsCovolumeOneAdeleHaar`, and `f` is a principal series
section whose integrand is integrable. -/
def borelIntertwiningIntegral (μ : @Measure (Adeles K) (borel (Adeles K)))
    (w : Equiv.Perm (Fin r)) (f : E → ℂ) (g : E) : ℂ :=
  letI : MeasurableSpace (Adeles K) := borel _
  ∫ Y, borelIntertwiningIntegrand U w f g Y ∂(Measure.pi fun _ => μ)

end Intertwining

end Langlands.Covering.GenuineAutomorphic
