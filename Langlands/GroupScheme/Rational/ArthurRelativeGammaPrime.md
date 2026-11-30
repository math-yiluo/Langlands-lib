# Arthur's function `Γ'` for standard parabolic subgroups

Module `Langlands.GroupScheme.Rational.ArthurRelativeGammaPrime`, namespace
`Langlands.GroupScheme.ArthurRelative`. It defines one function, `gammaPrime`, and proves
nothing. Its only import is `Langlands.GroupScheme.Rational.ArthurRelativeCombinatorics`, for the
characteristic functions `tau` (`τ_Q^P`) and `tauHat` (`τ̂_Q^P`) of a connected reductive group
`G` over a field `F` with maximal split torus `T` (`hi`), cocharacter `ν` and reflection data `D`.
The relative Lie algebra is `𝔞_0 = V T`.

The reading through standard parabolic subgroups requires `ν` to be generic for `i`
(`IsGenericCocharacter i ν`), as in the imported module. Then `ν` determines the minimal parabolic
subgroup `P_0` and its simple roots `Δ_0 = simpleRelativeRoots i ν`, and a standard parabolic
subgroup `P ⊇ P_0` is recorded by its set `Δ_0^P ⊆ Δ_0` of simple roots. `gammaPrime` itself takes
no genericity hypothesis (see Definition).

## Source

J. Arthur, *The trace formula in invariant form*, Ann. of Math. (2) 114 (1981), 1–74, registered
as `arthur-1981-trace-formula-invariant-form` (PDF page = printed page), §2:

- p.13: for parabolic subgroups `Q ⊇ P_0` Arthur defines functions `Γ'_Q(H, X)` of
  `H, X ∈ 𝔞_0` inductively by the inversion formula
  `τ̂_Q(H − X) = ∑_{R ⊇ Q} (−1)^{dim(A_R/Z)} τ̂_Q^R(H) Γ'_R(H, X)` and derives the explicit
  formula (2.1), an alternating sum over `R ⊇ Q` of the products `τ_Q^R(H) τ̂_R(H − X)`;
- p.14, Lemma 2.1: for `X` in a compact set, the support of `H ↦ Γ'_P(H, X)` on `𝔞_P/𝔞_G` lies in
  a compact set independent of `X`;
- pp.15–16, Lemma 2.2: the Fourier transform of `H ↦ Γ'_P(H, X)`;
- pp.16–17: the substitution of the inversion formula, with `H = H_P(δx) − T_1` and
  `X = T − T_1`, into the truncated kernel, and the resulting computation of `J^T` as a
  polynomial in `T`, formula (2.3) (stated as Proposition 2.3 on p.18).

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
Math. Proc. 13 (2011), 309–331, registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein` (printed page `n` is PDF page `n + 9`):

- §2, p.312: the relative truncation `Λ^{T,P}`, printed with the sign `(−1)^{dim 𝔞_Q^G}` on the
  summand of `Q`; this differs from Arthur's convention, which is the one used below (see Use);
- §4, pp.315–316: the classes `PE^V(A)` and `PE^V_{≤ l}(A)` of polynomial exponential functions;
- p.318, immediately before Proposition 3: from there on `T` denotes a sufficiently regular
  element of the positive Weyl chamber;
- p.321, formula (11), in the proof of Lemma 5: for automorphic forms `φ`, `ψ` on
  `G(F) \ G(𝔸)`, the inner product of the two truncated forms `Λ^T φ` and `Λ^T ψ` is a polynomial
  exponential function of `T` in that range. The proof of Lemma 5 also uses that `Λ^T` is a
  projection.

J. Arthur, *An introduction to the trace formula* (2005), in *Harmonic Analysis, the Trace
Formula, and Shimura Varieties*, Clay Math. Proc. 4, registered as
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura` (printed page `n` is PDF page `n + 12`):

- §13, p.73: the partial truncation operator `Λ^{T,P_1}`, defined on functions `φ` in
  `B_loc(P_1(ℚ) \ G(𝔸)^1)`, with the sign `(−1)^{dim(A_Q/A_{P_1})}` on the summand of `Q` and
  values in `B_loc(M_{P_1}(ℚ) N_{P_1}(𝔸) \ G(𝔸)^1)`, and Proposition 13.3.

Provenance: adapted. Arthur works with parabolic subgroups of `G` and the sign
`(−1)^{dim(A_R/Z)} = (−1)^{dim 𝔞_R^G}`. The module takes the explicit formula (2.1) as the
definition, in relative form for standard parabolic subgroups `R ⊆ P`: `G` is replaced by `P`,
the sum runs over the standard parabolic subgroups `S` with `R ⊆ S ⊆ P`, and the sign is
`(−1)^{dim 𝔞_S^P}`. Taking `P = G` gives Arthur's function `Γ'_R`. The inversion formula is a
theorem about this function and is not part of this module.

## Definition

`gammaPrime hG hi ν D SR SP H X : ℤ`, for finite sets `SR`, `SP` of characters (in use `ν` is
generic and `SR ⊆ SP ⊆ Δ_0 = simpleRelativeRoots i ν`, the simple roots of standard parabolic
subgroups `R ⊆ P`) and `H, X ∈ V T`, is

`Γ'^P_R(H, X) = ∑_{SR ⊆ SS ⊆ SP} (−1)^{|SP| − |SS|} · τ_R^S(H) · τ̂_S^P(H − X)`,

where `S` is the standard parabolic subgroup with `Δ_0^S = SS`, `τ_R^S(H) = tau hG hi ν D SR SS H`
and `τ̂_S^P(H − X) = tauHat hG hi ν D SS SP (H − X)`. The index set is
`SP.powerset.filter (SR ⊆ ·)`, and for `SS ⊆ SP` the exponent `|SP| − |SS| = |SP ∖ SS|` is
`dim 𝔞_S^P`. The value is an integer because `tau` and `tauHat` take the values `0` and `1`.

The formula is defined for every `ν` and all finite sets `SR`, `SP`, as `tau` and `tauHat` are.
These read their index sets through `standardIndex`, which keeps only the elements of
`simpleRelativeRoots i ν`. So `gammaPrime` is Arthur's function only in the range above, with
`ν` generic and the simple roots of `R` and `P` taken in `Δ_0 = simpleRelativeRoots i ν`.
Outside it the formula has no such meaning. For example, for split `SL_2` with root `α`,
`ν = 0`, `SR = ∅` and `SP = {α}`, no root is simple, so both characteristic functions are `1` in
the two terms. The terms cancel and the value is `0`. For the generic `ν` with
`Δ_0 = {α}`, Arthur's `Γ'_{P_0}(H, H) = [α(H) > 0] − 0` is `1` when `α(H) > 0`.

## Remarks

- `τ_R^S` depends on `H` only through its `𝔞_R^S`-component and `τ̂_S^P(H − X)` only through the
  `𝔞_S^P`-component of `H − X`; so `Γ'^P_R(H, X)` depends only on the `𝔞_R^P`-components of `H`
  and `X`.
- For `SR = SP` the only term is `SS = SP`, with sign `1`.
- For generic `ν` and `SR ⊆ SP ⊆ Δ_0`, `τ_R^S(H)` is the product over `α ∈ SS ∖ SR` of
  `[α(H_R) > 0]`, with `H_R` the projection of `H` to `𝔞_R` (`levelProjection`), and
  `τ̂_S^P(H − X)` is the product over `α ∈ SP ∖ SS` of `[ϖ_α^P(H − X) > 0]`, with
  `ϖ_α^P = weight hG hi ν D SP α` independent of `S` (`tau_eq`, `tauHat_eq`). Expanding the
  product therefore gives
  `Γ'^P_R(H, X) = ∏_{α ∈ Δ_0^P ∖ Δ_0^R} ([α(H_R) > 0] − [ϖ_α^P(H − X) > 0])`.
- Arthur's inversion formula, this product formula and the support bound of Lemma 2.1 are
  properties of this function; this module states and proves none of them.

## Use

`Γ'` enters the expansion of the relative truncation. Take `F` a number field, as in the Library's
adelic setting, `ν` generic and `P` a standard parabolic subgroup. Let `φ` be a function on `G(𝔸)`
in Arthur's class `B_loc(P(F) \ G(𝔸))`: measurable, bounded on compact sets and left invariant
under `P(F)`, as a form on the parabolic quotient is
(`Langlands.Global.ArthurTruncation.IsLocallyBoundedInvariant` with `Γ = P(F)`). On such `φ` the
operator `Λ^{T,P} = Langlands.Global.ArthurTruncation.relativeTruncation` is Arthur's partial
truncation (Arthur 2005, §13, p.73):
`Λ^{T,P} φ(x) = ∑_{P_0 ⊆ Q ⊆ P} (−1)^{dim 𝔞_Q^P} ∑_{δ ∈ Q(F) \ P(F)} φ_Q(δx) τ̂_Q^P(H_0(δx) − T)`.
Its summands do not depend on the representative `δ`. Since `φ` is left invariant under
`Q(F) ⊆ P(F)`, the constant term `φ_Q` is left invariant under `Q(F)`, so it descends to
`Q(F) \ G(𝔸)`. And `τ̂_Q^P(H_0(·) − T)` depends only on the projection of `H_0` to `𝔞_Q`, which is
invariant under left translation by `Q(F)`. Without the invariance of `φ` this fails: for
`Q = P = G` the summand on the single coset is `φ(δx)`, which depends on `δ ∈ G(F)`.

Substitute the inversion formula in its form relative to `P`,
`τ̂_Q^P(H − X) = ∑_{Q ⊆ R ⊆ P} (−1)^{dim 𝔞_R^P} τ̂_Q^R(H) Γ'^P_R(H, X)`,
with `H = H_0(δx) − T`, into the definition of `Λ^{T + X, P}`, as Arthur substitutes the
inversion formula into the truncated kernel (Arthur 1981, §2, p.16). Then write
`δ ∈ Q(F) \ P(F)` as `ξη` with `ξ ∈ Q(F) \ R(F)` and `η ∈ R(F) \ P(F)`. For fixed `x` only
finitely many pairs `(ξ, η)` give a nonzero term, so the sums may be regrouped. This is the
finiteness of the coset sums of the functions `τ̂` behind Arthur's truncation (recalled in Arthur
2005, p.73, for the sums over `P_1(ℚ) \ G(ℚ)`). It applies to the sums over `ξ`, which are those
of `Λ^{T,R}`. It also applies to the sum over `η`, through the terms `τ_R^S τ̂_S^P` of `Γ'` and the
inequality `τ_R^S ≤ τ̂_R^S`. In the regrouped sum:

- `Γ'^P_R(H, X)` depends on `H` only through its projection to `𝔞_R` (Remarks), and the
  projection of `H_0` to `𝔞_R` is invariant under left translation by `R(F)`. So
  `Γ'^P_R(H_0(ξηx) − T, X) = Γ'^P_R(H_0(ηx) − T, X)`.
- `φ` is left invariant under `R(F) ⊆ P(F)`, so `Λ^{T,R} φ` is defined. With
  `(−1)^{dim 𝔞_Q^P} (−1)^{dim 𝔞_R^P} = (−1)^{dim 𝔞_Q^R}`, the sum over `Q ⊆ R` and `ξ` is
  `Λ^{T,R} φ(ηx)`. Arthur's `Λ^{T,R} φ` is left invariant under `R(F)` (its values lie in
  `B_loc(M_R(F) N_R(𝔸) \ G(𝔸))`, Arthur 2005, p.73), so the terms descend to the cosets
  `η ∈ R(F) \ P(F)`.

This gives

`Λ^{T + X, P} φ(x) = ∑_{R ⊆ P} ∑_{δ ∈ R(F) \ P(F)} Λ^{T, R} φ(δx) Γ'^P_R(H_0(δx) − T, X)`.

The signs matter. Lapid's relative truncation (2011, §2, p.312) carries `(−1)^{dim 𝔞_Q^G}`, so
at level `P` it is `(−1)^{dim 𝔞_P^G}` times Arthur's. If his operator is used on both sides, the
summand of `R` in this expansion gets the extra factor `(−1)^{dim 𝔞_R^P}`. The two conventions
agree for `P = G`.

Arthur uses this expansion to show that `J^T` is a polynomial in `T` (Arthur 1981, pp.16–17).
Lapid's formula (11) (p.321) concerns the inner product `(Λ^T φ, Λ^T ψ)` of two truncated
automorphic forms, for `T` in the sufficiently regular part of the positive Weyl chamber (p.318).
The expansion above, with `P = G` and a fixed `T_1` in that range, holds for every `X` and writes
`Λ^{T_1 + X} φ` as a sum over `R`. Its terms paired with `ψ` are once-truncated pairings. When
`T_1 + X` also lies in the regular range, `Λ^{T_1 + X}` is a projection (used by Lapid in the proof
of Lemma 5, p.321), so `(Λ^{T_1 + X} φ, Λ^{T_1 + X} ψ) = (Λ^{T_1 + X} φ, ψ)` there. Only through
this projection property does the expansion relate to formula (11). The statement module
`Langlands.Global.AdelicRelativeTruncationGammaTermPolyExpStatement` states that the terms of the
expansion, for the Levi subgroup `M_Q` of a standard parabolic subgroup and with
`relativeTruncation`, are polynomial exponential in `X` once paired with an untruncated form.
