# Tate–Nakayama with free integral coefficients

`Langlands.Tate.freeTensorCup` proves
[`FreeTensorCupStatement`](FreeTensorCupStatement.md). Let \(G\) be a finite
group and \(A,D\) integral \(G\)-modules, with \(D\) free as an abelian group.
Suppose \(a\in H^2(G,A)\) satisfies `IsTateClass A a`. Thus for each subgroup
\(S\), the group \(H^1(S,A)\) vanishes and \(\operatorname{res}_S a\) generates
\(H^2(S,A)\) with additive order \(|S|\). Then for every \(n\in\mathbb Z\),
`tensorH2Cup A D n a` is a bijection
\[
  a\smile - \colon \widehat H^n(G,D) \longrightarrow
    \widehat H^{2+n}(G,A\otimes_{\mathbb Z} D).
\]
The action on the tensor product is diagonal. The proof allows arbitrary rank
and arbitrary action on \(D\).

The source is Serre, *Local Fields* (1979), Chapter IX, §§7–8, Theorems
12–14, pp. 147–149 (PDF pp. 153–155, `serre-1979-local-fields`, SHA-256
`109b461d42915da70771c70c4b551a363fc1f33412331ae2671c5c85be433112`).
This is the whole-group conclusion of Theorem 14. The hypotheses supply
the conditions on all Sylow subgroups, and freeness gives flatness, hence
Serre's Tor vanishing. The proof uses the comparison construction of
Theorem 12 separately on each Sylow subgroup and the two dimension shifts
of Theorem 13.

## Comparing maps after tensoring

In `FreeTensor.pGroup_tensor_comparison`, let \(G\) be a finite \(p\)-group
and suppose \(f:X\to Y\) induces a surjection, a bijection and an injection
in degrees \(m,m+1,m+2\), respectively. Form the exact sequence
\[
  0\longrightarrow X\xrightarrow{\theta=(f,i)}Y\oplus I
    \longrightarrow C\longrightarrow 0,
  \qquad I=\texttt{coinduced}\ X,
\]
where \(i\) is the coinduced embedding. The first projection \(\pi\) is
invertible on Tate cohomology by `Comparison.isIso_map_of_split`, since
its complementary summand \(I\) is acyclic. Thus \(\theta\) satisfies the
same three conditions as \(f=\pi\theta\). Applying `Comparison.cokernel_isZero`
twice gives vanishing for \(C\) in degrees \(m,m+1\). The theorem
`pGroupTateVanishing` extends this to all degrees.

For a flat underlying module \(D\), `FreeTensor.flat_tensorRight_shortExact`
preserves the sequence under tensoring on the right, and
`FreeTensor.pGroup_tensor_isZero` gives vanishing for \(C\otimes D\).
Consequently `Comparison.bijective_of_isZero` makes \(\theta\otimes 1_D\)
bijective on Tate cohomology. The splitting identities for \(\pi\) persist
under the additive tensor functor. Since `coinducedTensor_tate_isZero`
gives vanishing for \(I\otimes D\), the projection \(\pi\otimes 1_D\) also
induces an isomorphism. Their composite gives the claim for \(f\otimes 1_D\).

For general finite \(G\), `FreeTensor.tensor_comparison` applies this argument
to each Sylow restriction of \(f\) and \(D\). Restriction commutes with the
diagonal tensor product by definition. The resulting bijections in all
degrees on each Sylow subgroup supply the three consecutive conditions of
[`tateComparison`](TateComparisonProof.md) for \(f\otimes 1_D\) over \(G\).

## The shifted class

The main proof transports freeness to the representation's module structure
using `FreeTensor.integralModule_eq`, since the lifted integers
`IntegralScalar` admit a unique module structure on the underlying additive
group. `Module.Flat.of_free` gives the required flatness. The inverse of
`TateCohomology.isoGroupCohomology 2` takes \(a\) to Tate degree two. Two
inverse `shiftUpIso` maps and `zeroClass_surjective` give an invariant
\(\alpha\) in \(E=\texttt{shiftUp}(\texttt{shiftUp}(A))\) representing the
resulting degree-zero class.

`FreeTensor.shifted_invariant_bijective` takes \(f:\mathbb Z\to E\) sending
\(1\) to \(\alpha\), constructed by tensoring with \(\alpha\) and applying the
right unit isomorphism. It checks the comparison conditions on each Sylow
subgroup \(P\) starting at \(m=-1\).

* In degree \(-1\) the target identifies via the restricted shifts with
  \(H^1(P,A)=0\), giving surjectivity.
* In degree zero, `FreeTensor.restricted_zero_bijective` uses naturality of
  `zeroClass` and `restrictionZero_zeroClass` to identify the image of
  \([1]\) with the restriction of \([\alpha]\). The two restricted shifts
  and ordinary comparison send this image to \(\operatorname{res}_P a\) by
  `TateTheorem.restriction_two_shiftUp` and `TateTheorem.restriction_two_apply`.
  Its integral multiples exhaust the target, so `Nat.card_zmultiples`
  identifies the target cardinality with its order \(|P|\). Every source
  class is a multiple of \([1]\), and \(|P|\) kills the source. Hence
  `TateTheorem.bijective_zero_of_generator` gives bijectivity.
* In degree one the source identifies with \(\operatorname{Hom}(P,\mathbb Z)\),
  which vanishes since \(P\) is finite. This gives injectivity.

The tensor comparison now gives bijectivity for \(f\otimes 1_D\).
`FreeTensor.tensorInvariantLeft_eq` precomposes with the inverse left unit
isomorphism to obtain \(d\mapsto\alpha\otimes d\). By
`TateTheorem.tensorCup_zeroClass_bijective` this proves bijectivity of left
cup with \([\alpha]\). Two applications of
`TateTheorem.tensorCup_shiftUp_bijective` use compatibility with the boundary
in the first variable to recover cup with the given class in degree two,
with \(D\) remaining the second tensor factor throughout.
