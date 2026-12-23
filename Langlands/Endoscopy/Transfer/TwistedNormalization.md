# Twisted normalization in the matching identity

`Langlands.Endoscopy.Transfer.TwistedNormalizationStatement` compares the [corrected raw factors](../TwistedTransferFactor/Raw.md) with [matching for one datum](Matching.md) over a nonarchimedean local field of characteristic zero. It is a consequence of the two formulas for the relative product. It keeps the characters, measures, norm data and auxiliary group fixed for the chosen convention.

## Relative agreement

The [bifactor](../SimultaneousTransfer/Bifactor.md) in `SimultaneousTransfer.Factors` combines a root product and the inverse of a joint pairing. In `TwistedTransferFactor.RelativeTerms` the [splitting term](../TwistedTransferFactor/Absolute.md) is separate and the cycles represent the third term alone. For two matches $x,y$, write $i=I(x)/I(y)$, $b=II(x)/II(y)$ and $t=III(x,y)$. `RelativeAgreement B R n` asks for equality of the joint relative product $B.\mathrm{relative}(x,y)$ with

$$
 r'(x,y)=(i t)^{-1} b
 \quad\text{or}\quad
 r_D(x,y)=i b^{-1}t
$$

according to the convention $n$. Identifying $B$ with `R.data` alone would omit the splitting term in the prime formula. The comparison is for supplied evaluations. It does not construct the cycles or prove their compatibility for a particular endoscopic datum.

## Absolute factors and matching

Let $d$ denote `N.twistRoot`, the positive square root of the absolute moving determinant on the pinned torus. Given relative agreement, a nonzero function $a$ on matches satisfying `IsAbsolute R n a` and the extension-by-zero character law `FactorLaw`, and any $e\in\mathbb C^\times$, the statement constructs `A : Factors N D S` with bifactor $B$ and

$$
 d A.\Delta(x)=e a(x).
$$

The coefficient `rawFactor A` then equals `coefficient N E a e` everywhere, including the discriminant quotient $\Delta_{IV}$ and the zero extension. In particular the twist multiplier is accounted for separately from $\Delta_{IV}$.

For any supplied `A`, `rawFactor A` satisfies `IsRaw` exactly when its bifactor has relative agreement. In that case every other raw factor $\Delta$ in the same convention has the form $c\,\mathrm{rawFactor}(A)$ with $c\ne 0$. For each source test $f$ and auxiliary test $g$,

$$
 \mathrm{Matches}(A,f,g)
 \iff \mathrm{MatchesWith}(N,D,S,\Delta,f,cg).
$$

Consequently the assertions that every source test has a match are equivalent. This includes empty matching loci. The change of pairing with inversion of characters is treated separately in [Conventions](Conventions.md).
