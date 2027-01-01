# Shifting the derived functors of a sequence exact on injectives

Let $C,D$ be abelian categories with injective resolutions in $C$. Suppose
$F\xrightarrow{a}B\xrightarrow{b}H$ are additive functors from $C$ to $D$
with natural transformations whose composite is zero, and that
$0\to F(I)\to B(I)\to H(I)\to0$ is exact for every injective $I$.
`Langlands.Cohomology.RightDerivedShift.δ` is a natural transformation
$R^nH\to R^{n+1}F$ for each natural number $n$. For any functor $U:A\to C$
such that $R^nB$ and $R^{n+1}B$ vanish at every $U(X)$,
`RightDerivedShift.iso` makes this an isomorphism after restriction along
$U$. In degree zero, `RightDerivedShift.isZero_zero` shows that vanishing of
$R^0B$ at an object implies vanishing of $R^0F$ there, using only that $a$
is monic on injectives.

This construction applies to sequences of coefficient functors on an
opposite category. For instance, taking the opposite of the source in
[regular Hom](../Representation/Homological/RegularExt.md) means that the
short exactness test concerns projective smooth representations. The
restriction functor can then be the opposite inclusion of finite-length
representations. All resolutions still belong to the ambient category.

## Construction

`sequence` evaluates both transformations on an injective resolution.
`shortExact` uses the degreewise criterion for exactness of complexes.
Apply the connecting morphism of Mathlib's `HomologySequence`, conjugating
it by `InjectiveResolution.isoRightDerivedObj` at both ends. For any input
map the comparison lift `InjectiveResolution.desc` induces a map of the
short exact sequences by naturality of $a$ and $b$. The two resolution
comparison formulas and `HomologicalComplex.HomologySequence.δ_naturality`
then give naturality of the conjugated map. Vanishing makes the connecting
map invertible by `ShortComplex.ShortExact.isIso_δ`. In degree zero there
is no incoming differential, so a monomorphism on the zeroth terms induces
a monomorphism on cohomology, giving the degree-zero assertion.

## An annihilator criterion

`isZero_rightDerived_of_annihilator` gives one way to verify vanishing.
Let $s$ be an endomorphism of the identity of $C$ with $s_X=0$ and suppose
$F(s_I)$ is invertible for every injective $I$. On the resolution of $X$,
$s$ gives a cochain lift of $s_X$ by naturality. Applying $F$ gives an
isomorphism degreewise, hence also on cohomology. The comparison formula
identifies the resulting map with the zero endomorphism in derived
coordinates, using [additivity](RightDerivedAdditive.md). Cancellation
gives $R^nF(X)=0$ for every $n$.
