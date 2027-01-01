# Summing shifted cohomology over all supports

Let $S$ be the ordered simple relative roots of a connected reductive group
$G$ over a nonarchimedean local field. Write $N$ for the split rank of the
chosen maximal split torus $T$, and $z$ for `rationalCharacterRank G`.
`rationalDLTotalIso` constructs a natural isomorphism on **all** smooth
complex representations of $G(k)$,

$$
  \bigoplus_{n=0}^{N} H^{n-z}(DL(-)) \simeq A,
$$

where $A$ is [the assembled Aubert functor](RationalAubertFunctor.md).
This sums cohomology objects, with no alternating signs in the sum. Each
cohomology object uses the original signed differential. The indexing
allows termwise comparison in regular Ext degree $n$ on finite length after
precomposing with the smooth contragredient. It comes from the cochain shift
in Bernstein, Bezrukavnikov and Kazhdan, *Deligne-Lusztig duality and
wonderful compactification*, `bbk-1701-07329-deligne-lusztig-duality`,
PDF SHA-256 `b4d7e169c2116d536827229d92c72e10d16697edf3477358bef10b32267562c6`,
§1, pp. 1–2, display defining $DL$ and Theorem 1.1. This calculation uses
only the Deligne–Lusztig side.

`rationalDLShifted` extends the cohomology functors by zero for $n<z$.
`rationalDLTotal` is their pointwise biproduct indexed by `Fin (N + 1)`.
Additivity of the cochain functor is checked degree by degree using
`Complex.degreeFunctor_additive`. Categorical homology preserves additivity,
and testing on the projections proves additivity of the biproduct functor.

On the full support indexed by $I\subseteq S$, put $m=|S|-|I|$ and
$d=z+m$. The [relative rank theorem](../../../GroupScheme/Rational/RelativeRankProof.md)
gives $N=|S|+z$, so the index $d$ is present even at the endpoints.
`rationalDLShifted_isZero` reduces the vanishing for $n\ne d$ to the
[cohomology calculation on the support](RationalDeligneLusztig.md).
The projection onto the $d$-th summand is therefore an isomorphism with
inverse the inclusion. To check their composite on the total object, test
on every projection. At $d$ this is the biproduct identity and at all other
indices both maps have zero target. Naturality follows from the projection
formula for maps of biproducts. `rationalDLTotalSupportIso` then identifies
this summand with $A$ using `rationalDLCohomologyIsoAubert`.

Finally `SmoothRep.glueAllBlockIsos` applies the [gluing lemma for selected
components](RationalAubertRank.md) with every component selected and the
full subcategory of all objects. Applying it to `rationalAubertDecomposition`
assembles the support comparisons across all association classes. Hence the
result compares the functors on arbitrary smooth intertwiners.
