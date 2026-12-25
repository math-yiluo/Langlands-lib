# Lifting a relative height

`relativeHeightSurjectivity` proves `RelativeHeightSurjectivity`.
The application to Levi subgroups is the nonzero-kernel alternative of
Arthur, *A stable trace formula III. Proof of the main theorems*
(`arthur-stable-trace-formula-III`), §2, pp. 23–25.
Write $b$ for base change from $F$ to $K$ and $u^*$ for restriction
of rational characters along a group homomorphism $u$.

## Restrictions to split tori

For a homomorphism $s:S\to G$ from a split torus over $F$ to a
connected reductive group and a character $\chi$ of $G_K$,
`exists_multiple_on_split_torus` produces $n>0$ and an $F$-character
$\psi$ of $G$ with
$$
 b(s^*\psi)=n\,s_K^*\chi .
$$
First take $S$ maximal split in $G$ (the private lemma
`exists_multiple_on_maximal`). Since $S$ splits over $F$,
`IsSplitTorus.characterLattice_baseChange_bijective` gives
$\xi\in X^*(S)_F$ with $b(\xi)=s_K^*\chi$. Choose the derived subgroup
$D$ of $G$ by `derivedSubgroupRepresentability` and the split
component $a:A_G\to G$ by `splitComponentStatement`. By
`derivedMaximalSplitTorus` a maximal split torus $S_D$ of $D$ maps to
$S$, and `IsMaximalSplitTorus.centralSplitTorusLift` factors $a$
through $S$. By `derivedCentralSplitTorusProduct` the product map
$S_D\times A_G\to S$ is a central isogeny. Hence a character of $S$ is
determined by its restrictions to those two factors. The private lemma
`character_ext_isogeny` proves this: the product map is finite, flat
and surjective, hence an epimorphism, so
`CoverPreimage.characterRestrict_injective_of_epi` applies, and the
composite of a character with `prodHom` is computed by `prodHom_comp`.

Take $n$ to be the index of the image of restriction from $G$ to
$A_G$, which is finite by `characterRestriction`. Since $n$ times any
element of $X^*(A_G)_F$ lies in that image, choose $\psi$ whose
restriction to $A_G$ equals $n\,\xi|_{A_G}$. To compare $s^*\psi$ and
$n\xi$ on $S_D$, base change to $K$, which is injective on the
characters of the split torus $S_D$. Both base-changed restrictions are
zero because they factor through restrictions to $D_K$. Indeed
`derivedSubgroupSemisimple` and `isSemisimpleFieldExtension` give
semisimplicity of $D_K$, whose rational character group is trivial.
The two-factor criterion now proves $s^*\psi=n\xi$, and applying $b$
gives the displayed identity.

For general $s$ the proof factors $s$ through a split subtorus, using
`IsSplitTorus.exists_factor_isSplitSubtorus'`, and that subtorus
through a maximal split torus, using
`exists_maximalSplitTorus_extension`. Pulling back the identity for
the maximal split torus along these factorizations preserves it.

## Extension of the functional

Given $i:M\to G$, let $x:X^*(M)_F\to\mathbb R$ be additive and vanish
on $i^*X^*(G)_F$. Choose a split component $a:A\to M$ by
`splitComponentStatement`. Since $a^*$ is injective by
`characterRestriction` and $\mathbb R$ is divisible, hence an
injective $\mathbb Z$-module,
`Module.Baer.extension_property_addMonoidHom` extends $x$ to an
additive functional $y$ on $X^*(A)_F$ with $y\circ a^*=x$. Transport
$y$ to a functional $z$ on $X^*(A_K)_K$ by the inverse of the
base-change isomorphism of characters of the split torus $A$. The
proposed lift is $z\circ a_K^*$.

For a character $\chi$ of $G_K$, apply `exists_multiple_on_split_torus`
with $s=i\circ a$. Then
$$
 n\, z(a_K^*i_K^*\chi)=z\bigl(b(a^*i^*\psi)\bigr)=y(a^*i^*\psi)=x(i^*\psi)=0 .
$$
As $n$ is positive, $z(a_K^*i_K^*\chi)=0$, so the lift lies in the
relative space of $i_K$. Its projection is $x$ because restriction
commutes with base change (`rationalCharacters.baseChange_characterRestrict`).
This proves `projectRelative_surjective`, the first assertion.

## Excluded places

For a number field $F$ and a finite place $v$, the first assertion
with $K$ the completion `AtPlace F v` gives surjectivity of the
relative projection at $v$. For $v\in V$ finite and outside
`geometricPlaces V i`, `exists_ne_zero_of_notMem_geometricPlaces`
turns this surjectivity into a nonzero vector in the kernel, the
second assertion.
