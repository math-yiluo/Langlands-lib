# Arthur's `Γ'` expansion of the relative truncation operator

Module `Langlands.Global.ArthurTruncationGammaExpansion`. It imports
`Langlands.Global.ArthurTruncationCancellationProof` and
`Langlands.GroupScheme.Rational.ArthurRelativeGammaPrime` and works with the objects of the relative
truncation modules: a connected reductive group `G` over a number field `F` with a maximal split
torus `T` (`hi`), a generic cocharacter `ν` fixing the minimal parabolic subgroup `P_0`, relative
root data `D`, an Iwasawa compact subgroup `K` (`hK`, `hρ`) and the height `H_0 = height hi hK hρ`
on `G(𝔸)`. A standard parabolic subgroup `P` is recorded by its set `Δ_0^P = SP` of simple roots,
and `dim 𝔞_Q^P = |SP ∖ SQ|` for `Q ⊆ P`. The characteristic functions `τ_Q^P` and `τ̂_Q^P` are
`ArthurRelative.tau` and `ArthurRelative.tauHat` (module
`Langlands.GroupScheme.Rational.ArthurRelativeCombinatorics`), and the relative truncation
`Λ^{T,P}` is `ArthurTruncation.relativeTruncation` (module `Langlands.Global.ArthurTruncation`):

`Λ^{T,P} φ(x) = ∑_{Q ⊆ P} (−1)^{dim 𝔞_Q^P} ∑_{δ ∈ Q(F)\P(F)} φ_Q(δx) τ̂_Q^P(H_0(δx) − T)`.

## Sources

- J. Arthur, *The trace formula in invariant form*, Ann. of Math. (2) 114 (1981), 1–74,
  registered as `arthur-1981-trace-formula-invariant-form` (PDF page = printed page), §2:
  The unnumbered shifted-cutoff identity on p. 13 defines `Γ'_Q(H, X)` by inversion, and
  (2.1) gives the alternating-sum formula. Lemma 2.1 on p. 14 bounds the support of
  `H ↦ Γ'_P(H, X)` in `𝔞_P/𝔞_G`. On pp. 16–17 Arthur substitutes the shifted-cutoff identity
  into the truncated trace-kernel distribution and regroups the result over parabolic
  subgroups, leading to (2.3). The module adapts that substitution to the truncation
  operator `Λ^{T₁+X}` and expresses it in terms of the operators `Λ^{T₁,R}`.
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in
  On Certain L-Functions, Clay Math. Proc. 13 (2011), 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein`, formula (11), p. 321. Truncated inner
  products of automorphic forms are polynomial exponential in `T`. This expansion is the first
  step of the proof followed in the Library.

Arthur works with `Γ'_Q = Γ'^G_Q` and the sign `(−1)^{dim(A_R/Z)} = (−1)^{dim 𝔞_R^G}`. The module
uses the relative form for standard parabolic subgroups `R ⊆ P`: `G` is replaced by `P` and
`dim 𝔞_R^G` by `dim 𝔞_R^P`. Taking `P = G` gives Arthur's functions. The module also imports
`Langlands.LinearAlgebra.ArthurCombinatoricsGamma`, which treats the same function for an abstract
root system (`ArthurCombinatorics.gammaPrime`), and transfers its product formula and Arthur's
support bound (Lemma 2.1) to the group's `Γ'`. The inversion formula and the expansion are proved
directly from the group's `τ` and `τ̂`.

## The function `Γ'`

`ArthurRelative.gammaPrime hG hi ν D SR SP H X : ℤ`, defined in the module
`Langlands.GroupScheme.Rational.ArthurRelativeGammaPrime` (imported here), is Arthur's formula
(2.1) in relative form,

`Γ'^P_R(H, X) = ∑_{R ⊆ S ⊆ P} (−1)^{dim 𝔞_S^P} τ_R^S(H) τ̂_S^P(H − X)`,

summed over the subsets `SS` of `SP` containing `SR`. Arthur defines `Γ'` by the inversion
formula and then derives (2.1); here (2.1) is the definition and the inversion formula is a
theorem.

## Results

- `ArthurRelative.tauHat_sub_eq_sum_gammaPrime` (the inversion formula): for `Q ⊆ P` with
  `SP` a set of simple roots and all `H, X ∈ 𝔞_0`,

  `(−1)^{dim 𝔞_Q^P} τ̂_Q^P(H − X) = ∑_{Q ⊆ R ⊆ P} (−1)^{dim 𝔞_Q^R} τ̂_Q^R(H) Γ'^P_R(H, X)`

  in `ℂ`. Multiplying by `(−1)^{dim 𝔞_Q^P}` gives Arthur's form
  `τ̂_Q^P(H − X) = ∑_R (−1)^{dim 𝔞_R^P} τ̂_Q^R(H) Γ'^P_R(H, X)`, since
  `dim 𝔞_Q^P + dim 𝔞_Q^R ≡ dim 𝔞_R^P` modulo 2.
- `ArthurRelative.gammaPrime_eq_rootPairing`: for `R ⊆ P` with `SP` a set of simple roots,
  `Γ'^P_R(H, X)` equals `ArthurCombinatorics.gammaPrime` of Arthur's root system
  `rootPairing hG hi D`, at the index sets `standardIndex SR ⊆ standardIndex SP` and the
  `𝔞_0^G`-components `toCorootSpan H`, `toCorootSpan X`.
- `ArthurRelative.gammaPrime_eq_prod` (product formula): for `R ⊆ P`,

  `Γ'^P_R(H, X) = ∏_{α ∈ Δ_0^P ∖ Δ_0^R} ([α(H_R) > 0] − [ϖ_α^P(H − X) > 0])`,

  with `H_R = levelProjection SR H` (`ArthurRelative.levelProjection`) and
  `ϖ_α^P = weight SP α` (`ArthurRelative.weight`). Arthur does not state this formula.
- `ArthurRelative.exists_abs_eval_le_of_gammaPrime_ne_zero` (Arthur 1981, Lemma 2.1, in linear
  form): for `R ⊆ P` there is `C ≥ 0` such that `Γ'^P_R(H, X) ≠ 0` implies
  `|α(H_R)| ≤ C ∑_{β ∈ Δ_0^P ∖ Δ_0^R} |ϖ_β^P(X)|` for every `α ∈ Δ_0^P ∖ Δ_0^R`. The numbers
  `α(H_R)`, `α ∈ Δ_0^P ∖ Δ_0^R`, are coordinates of the component of `H` in `𝔞_R^P`, so on the
  support of `Γ'^P_R(·, X)` this component lies in a ball of radius linear in `X`.
- `ArthurTruncation.gammaPrime_rationalParabolic_mul`: for `R ⊆ P`, `a ∈ R(F)` and `x ∈ G(𝔸)`,
  `Γ'^P_R(H_0(ax) − T, X) = Γ'^P_R(H_0(x) − T, X)`. So `δ ↦ Γ'^P_R(H_0(δx) − T, X)` is a
  function on `R(F)\P(F)`.
- `ArthurTruncation.gammaPrime_support_finite`: for `R ⊆ P`, `T, X ∈ 𝔞_0` and `x ∈ G(𝔸)`, only
  finitely many `δ ∈ R(F)\P(F)` have `Γ'^P_R(H_0(δx) − T, X) ≠ 0`.
- `ArthurTruncation.relativeTruncation_add_eq_sum_gammaPrime` (the expansion): for `P` standard
  and `φ : G(𝔸) → ℂ` left invariant under `P(F)`, for all `T, X ∈ 𝔞_0` and `x ∈ G(𝔸)`, every
  inner sum below has only finitely many nonzero terms, and

  `Λ^{T+X,P} φ(x) = ∑_{R ⊆ P} ∑_{δ ∈ R(F)\P(F)} Λ^{T,R} φ(δx) Γ'^P_R(H_0(δx) − T, X)`.

  No measurability or growth condition on `φ` is needed: all sums are finite sums or sums of
  finitely supported families.

## Proofs

**Inversion.** Insert the definition of `Γ'^P_R` and exchange the sums over `Q ⊆ R ⊆ S ⊆ P`.
For fixed `S` the inner sum is

`(−1)^{dim 𝔞_S^P} τ̂_S^P(H − X) ∑_{Q ⊆ R ⊆ S} (−1)^{dim 𝔞_Q^R} τ̂_Q^R(H) τ_R^S(H)`,

and the alternating cone identity `ArthurRelative.sum_tauHat_mul_tau`
(module `Langlands.Global.ArthurTruncationChambers`, Arthur 2005, (8.11), p. 46) says that the last sum
is `1` if `Q = S` and `0` otherwise. Only the term `S = Q` remains, which is the left side.

**Transfer from the root system.** The group's `τ_R^S(H)` and `τ̂_S^P(H)` are defined as the
root-system functions at `standardIndex SR`, `standardIndex SS`, `standardIndex SP` and
`toCorootSpan H`. The map `S ↦ standardIndex S` is a bijection from the sets `SR ⊆ SS ⊆ SP` onto
the index sets between `standardIndex SR` and `standardIndex SP`, preserving cardinalities (its
image under the inclusion of indivisible roots into characters is `S` again), and
`toCorootSpan` is linear. This gives `gammaPrime_eq_rootPairing`. The product formula and the
support bound follow from `ArthurCombinatorics.gammaPrime_eq_prod` and
`ArthurCombinatorics.exists_abs_root'_le_of_gammaPrime_ne_zero` (for the base
`base hG hi hν D`), reindexing `standardIndex SP ∖ standardIndex SR` as `SP ∖ SR` and using
`eval_levelProjection` (a root evaluated on `H_R` is the abstract root evaluated on the abstract
projection of `toCorootSpan H`) and `weight_of_mem` (the group's weight is the abstract weight
coordinate composed with `toCorootSpan`).

**Invariance.** Each term `τ_R^S(H_0(δx) − T) τ̂_S^P(H_0(δx) − T − X)` is unchanged when `δx` is
replaced by `aδx` with `a ∈ R(F) ⊆ S(F)`: this is `tau_rationalParabolic_mul` for `τ_R^S` and
`tauHat_rationalParabolic_mul` for `τ̂_S^P` (module
`Langlands.Global.ArthurTruncationRelativeFiniteness`), with `R(F) ≤ S(F)` from
`parabolicRationalSubgroup_mono`.

**Finiteness.** It suffices to show that every term `τ_R^S(H) τ̂_S^P(H − X)` of `Γ'^P_R` is
finitely supported on `R(F)\P(F)`. The function `δ ↦ τ̂_S^P(H_0(δx) − (T + X))` is invariant
under `S(F)` and finitely supported on `S(F)\P(F)` (`relative_tauHat_finite`), and for each
`γ ∈ S(F)\P(F)` the function `η ↦ τ_R^S(H_0(ηγx) − T)` is finitely supported on `R(F)\S(F)`
(`relative_tau_finite`). These use the finiteness argument of Arthur 1978, Lemma 5.1, p. 936. The
regrouping lemma `tsum_nestedCosets` (module `Langlands.Global.ArthurTruncationCosets`), applied
to the subgroups `R(F) ≤ S(F) ≤ P(F)`, then gives the finiteness of the product on `R(F)\P(F)`.
This argument uses no bound on the support of `Γ'` in `𝔞_0`.

**Expansion.** Write `H = H_0(δx) − T`. For each `R ⊆ P`, expand `Λ^{T,R}φ(δx)` by its
definition,

`Λ^{T,R} φ(δx) = ∑_{Q ⊆ R} (−1)^{dim 𝔞_Q^R} ∑_{η ∈ Q(F)\R(F)} φ_Q(ηδx) τ̂_Q^R(H_0(ηδx) − T)`.

Multiply by `Γ'^P_R(H, X)` and sum over `δ ∈ R(F)\P(F)`. Since `Γ'^P_R` is finitely supported
on `R(F)\P(F)`, the finite sum over `Q` comes out of the sum over `δ`. For each `Q ⊆ R`, the
double sum over `η ∈ Q(F)\R(F)` and `δ ∈ R(F)\P(F)` becomes one sum over `δ ∈ Q(F)\P(F)` by
`tsum_nestedCosets`, applied to `f(a) = φ_Q(ax) τ̂_Q^R(H_0(ax) − T)` (invariant under `Q(F)`:
`constantTerm_rationalParabolic_mul` and `tauHat_rationalParabolic_mul`; finitely supported on
`Q(F)\R(F)` by `relative_tauHat_finite`) and `g(a) = Γ'^P_R(H_0(ax) − T, X)` (invariant under
`R(F)` and finitely supported, by the two previous results). The result is

`∑_{R ⊆ P} ∑_{Q ⊆ R} (−1)^{dim 𝔞_Q^R} ∑_{δ ∈ Q(F)\P(F)} φ_Q(δx) τ̂_Q^R(H) Γ'^P_R(H, X)`.

Exchange the sums over `Q ⊆ R ⊆ P`, move the finite sum over `R` inside the finitely supported
sum over `δ ∈ Q(F)\P(F)`, and apply the inversion formula to
`∑_{Q ⊆ R ⊆ P} (−1)^{dim 𝔞_Q^R} τ̂_Q^R(H) Γ'^P_R(H, X)`. This gives

`∑_{Q ⊆ P} (−1)^{dim 𝔞_Q^P} ∑_{δ ∈ Q(F)\P(F)} φ_Q(δx) τ̂_Q^P(H_0(δx) − (T + X))`,

which is the definition of `Λ^{T+X,P} φ(x)`.
