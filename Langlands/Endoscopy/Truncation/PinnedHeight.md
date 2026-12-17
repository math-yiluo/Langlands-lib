# Pinned inverse transpose and the minimal adelic height

Let $F$ be a number field. Take the diagonal torus of $\mathrm{GL}_n$ and the upper
minimal parabolic $P_0$. We use the height convention of Arthur, *A trace formula
for reductive groups I*, §1, pp. 915–917, extended to $F$ as in
`Global.ArthurTruncation.height`. The height takes values in the full real
cocharacter space of the diagonal torus. The automorphism $\theta$ satisfies
`IsPinned`, the signed inverse transpose of AGIKMS §1.4, p. 18, with trivial
coefficient action.

## Height comparison

`PinnedHeightStatement` states that for every Iwasawa compact $K$ for $P_0$
with $\theta(K)\subseteq K$ and every adelic point $x$,
$$
 H_{0,K}(\theta x)=\sigma H_{0,K}(x),\qquad \sigma=-w_0.
$$
Here $w_0$ reverses the coordinates. The definition takes the bijectivity of
restriction of real parabolic characters to the torus as an explicit input to
the height. The formula is derived from the Iwasawa description. In a factorization
$x=uak$ with $u$ upper unitriangular, $a$ diagonal and $k\in K$, the images of
$u,k$ remain in their respective subgroups. On $a$ the reversed entries are
inverted, so the logarithms of their adelic norms change sign. This includes the
central direction.

## The standard compact

`adelicPointsIso_pinned` evaluates the affine formula for $\theta$ at the adele
ring. With indices starting at zero it gives
$$
 (\theta x)_{ij}=(-1)^i(x^{-1})_{n-1-j,n-1-i}(-1)^j .
$$
`adelicPointsIso_pinned_mem_standardCompactPoints` proves stability of the
standard compact. At a real or complex place the inverse of a compact element is
unitary. Transposing and simultaneously reversing the rows and columns preserves
unitarity, as does multiplication on both sides by the diagonal of alternating
signs. At every finite place the valuation ring contains the signed entries of
the inverse. Applying the same argument to $x^{-1}$ proves integrality of the
inverse of the image.

`isIwasawaCompact_upper` uses `GeneralLinearStandardFamily.isIwasawaCompact_p`
at the empty subset of simple roots. `bijective_restrictToTorus_upper` uses
`ArthurParabolicSpaces.bijective_restrictToTorus_empty` with
`parabolicSpacesComparison` and genericity of the upper cocharacter.
`height_pinned_standard` applies the height comparison **assuming**
`PinnedHeightStatement`, supplying all compact and character restriction data.

## From the relative comparison to the truncation summand

Assuming `PinnedConeStatement`, taking the upper root set to be the full set
of simple roots gives `weight_reverseParameter` and `tauHat_reverseParameter`.
For the latter use zero as the second vector in the difference. With the
additional hypothesis `PinnedHeightStatement`, `tauHat_height_pinned` then
compares the two actual cutoffs for any stable Iwasawa compact. Its argument
on the transformed side is
$H_{0,K}(\theta x)-\sigma T=\sigma(H_{0,K}(x)-T)$, and the parabolic index
is the image of the original subset of simple roots under `reverseCharacter`.
