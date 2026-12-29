# Constructing the twisted p-adic weighted character

`Langlands.Stabilization.Local.WeightedPadic.weightedCharacter` proves
[`WeightedCharacterStatement`](WeightedCharacter.md). The representation
family, block data and factorizations are inputs. In particular, regularity
includes a prescribed fraction on the whole imaginary torus and its agreement
with the auxiliary weight on a dense set $S$. The proof uses that agreement to
construct a single family of endomorphisms of the common space $V$.

## Auxiliary limit and continuation of the block action

Write $j_i:H_i\to V$ for the inclusion of block $i$, $W_i(\mu)$ for its
prescribed weight, and $e_X(\mu)$ for `phase X μ`. In
`WeightBlock.Regular.continuous_weight`, both the numerator and denominator
are finite sums of continuous phases times fixed coefficients. The denominator
is everywhere nonzero, so $W_i$ is continuous in operator norm.

For $\mu\in S$, `WeightedReal.regularWeight` applies to the given root set,
Levi space and `RegularData` of the two intertwiner families at $\mu$. Its
convergence conclusion gives the norm limit of the chamber sum as the
auxiliary parameter tends to zero through `BanachWeight.regular`. By the
agreement in `WeightBlock.Regular` this limit equals $W_i(\mu)$. At other
inducing parameters the proof uses the continuous fraction directly.

Suppose $j_ix=j_ky$. For any algebraic linear functional $\ell$ on $V$, the
functions
$$
 \mu\longmapsto (\ell\circ j_i)(W_i(\mu)x),\qquad
 \mu\longmapsto (\ell\circ j_k)(W_k(\mu)y)
$$
are continuous because the two restricted functionals have finite-dimensional
domains. Compatibility makes them equal on $S$, so `Set.EqOn.closure` gives
equality everywhere. The algebraic dual separates vectors by
`Module.forall_dual_apply_eq_zero_iff` applied to the difference. This proves
`agree_on_blocks` without using a topology on $V$.

In `CompatibleBlocks.existsUnique`, choose the image of each $v=j_ix$ to be
$j_iW_i(\mu)x$. The overlap result ensures that this value works in every
block containing $v$. For additivity, represent both summands in the one
block supplied by pair coverage and use linearity there. A block containing
$v$ also contains each scalar multiple of $v$, which gives homogeneity.
Since every vector occurs in some block, the resulting endomorphisms $W(\mu)$
are uniquely determined.

## Trace and continuity

For a test $f$, put $T=\rho_\mu(f)A_\mu$ where $A_\mu$ is the origin
operator. By definition the weighted character is the finite-rank trace of
$TW(\mu)$. `InducedAction.weightedCharacter_eq_trace` uses
`FiniteRankEnd.trace_comp_of_hasNoetherianRange` to move the weight to the
left. If $A_\mu=1$, the same cyclicity applied to $\rho_\mu(f)$ gives the
identity-origin formula.

For any factorization $T=j_iU$, the block action gives
$W(\mu)T=j_i(W_i(\mu)U)$. Applying `FiniteRankEnd.trace_eq_of_factorization`
with the maps $W_i(\mu)U$ and $j_i$ yields
$$
 J(\mu,f)=\operatorname{tr}_{H_i}\big(W_i(\mu)Uj_i\big).
$$
This is `HasBlockWeights.weightedCharacter_eq_block`. In particular it
applies to the single block and family $U_\mu$ supplied for $f$ by
`InducedAction.Factors`. The compression $U_\mu j_i$ is continuous in
operator norm. `HasBlockWeights.continuous_weightedCharacter` expands the
trace in an orthonormal basis. Each summand is continuous by evaluation of
the compression and the weight, followed by the inner product. Their finite
sum is continuous. Multiplying by $e_{-X}$ preserves continuity, and
`Spectral.FullLattice.compact` gives compact support on the torus, hence
integrability for the stated probability Haar measure.

## Ambient shifts

Fix $\nu$. On $S$, `AmbientTwists` puts $\mu+\iota\nu$ in $S$ and
identifies both intertwiner families there with those at $\mu$. Thus the
regular weights, and hence the prescribed block weights, coincide. Translation
by the fixed element $\iota\nu$ is continuous, so equality extends to the
whole torus. The shifted family satisfies `HasBlockWeights`, and uniqueness
gives $W(\mu+\iota\nu)=W(\mu)$. This argument needs no continuity of $\iota$.

`AmbientTwists.centralEquivariant` now identifies the shifted character with
`Spectral.imaginaryTrace` for the operator $A_\mu W(\mu)$. The formula
`Spectral.imaginaryTrace_eq_heightMultiply` combines the origin phase with
the phase from the character of the linear height. The resulting multiplier
at $g$ is $e_{C.\mathrm{height}(g)}(\nu)$. On the test cut to height $y$
this acts by the scalar $e_y(\nu)$, since the cut vanishes off that fibre.
Linearity of the distribution gives `CentralEquivariant`.
