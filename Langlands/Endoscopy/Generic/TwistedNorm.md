# The twisted regular coefficient on a Whittaker orbit

`Langlands.Endoscopy.Generic.TwistedNormStatement` gives the two twisted
coefficient inputs of `SingletonStatement` under local analytic and
geometric hypotheses. It concerns a complex irreducible admissible
representation of $G=\mathrm{GL}_{n+1}(E)$, with $E$ a characteristic-zero
nonarchimedean local field, a twist $θ$ from `glTwist` for an involutive
field automorphism, and a `TwistedExtension` $W$. Let $D$ be its twisted
trace distribution for a regular Haar measure $ν$.

## Local expansion and regular limit

Use `Tempered.CharacterGerm` with a single coefficient family on a
finite-dimensional space $X$ over the base local field $F$. The model is
the Lie algebra of the fixed group. Write $T$ for the Fourier transform
`pairingFourierSB` with the given nontrivial additive character, symmetric
nondegenerate bilinear form and additive Haar measure. Let $S$ send Lie
algebra tests to group tests in the coordinate $gθ↦g$. The hypothesis
`TwistedGerm` is the expansion
$$
 D(Sφ)=\sum_r c_r μ_r(Tφ)+\sum_j b_j λ_j(Tφ)
$$
for all tests supported in some neighborhood of zero. This is the local
expansion after descent. Only the formula on $S$ is required.
The orbital distributions $μ_r$ and $λ_j$ are assumed square homogeneous
of degrees $m$ and $m_j<m$, respectively. With $t_i∈F^×$ tending to zero,
the first conclusion is `RegularChart.HasLimit` with tests
$S(\mathrm{regularDilation}(m,t_i,φ))$, distributions $μ_r∘T$ and
coefficients $c_r$.

## Compact tests

Use `CompactType.Approximates` and `CompactType.Stable` for the standard
upper unipotent subgroup and its Whittaker character over $E$. Assume
`CompactType.Invariant` eventually, so each element of a compact type has
a preimage under $θ$ in that type with the same character value. Fix a
positive real $d$. For each neighborhood of zero, `IsolatesCompact` asks
that at all sufficiently high levels there be a test $φ$ supported there
with the following properties.

* $Sφ-d f_i$ belongs to `twistedDifferences`, the span of differences of
  tests under measure-preserving changes $g↦aga'^{-1}$ with $a'=θ(a)$.
* $μ_{r_0}(Tφ)=1$, while the other regular orbital integrals and all
  smaller orbital integrals of $Tφ$ vanish.

Under these hypotheses `UnitWhittakerAction` for $W$ implies
$|c_{r_0}|=d$. Both conclusions use the same germ coefficients.

The argument is motivated by Varma, *On descent and the generic packet
conjecture*, Lemma 5.14, Lemmas 5.28–5.29 and Theorem 5.30 through
Remark 5.33 (pp. 138, 142–144), in the regular case with trivial auxiliary
character. The intended $d$ is $D(θ)^{-1/2}D_T(θ)^{1/2}$. In particular
the inverse of this factor occurs on the trace side in Lemma 5.29.
The conditions on test representatives are sufficient hypotheses for
this argument. This formulation does not construct the descent lifts,
identify $X$ with a specific Lie algebra, compute the discriminants or
establish the hypotheses of orbital isolation for a particular lattice.
