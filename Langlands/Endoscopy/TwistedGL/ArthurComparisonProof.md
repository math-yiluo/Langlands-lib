# Proof of the operator comparison on the GL quotient

The module `ArthurComparisonProof` proves `ArthurComparisonStatement`, the
nonarchimedean comparison of AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Theorem 1.9.1 (p. 28), for the ordered strings of §3.3. As in the statement,
the tempered case at the given rank, character and self-dual measure is the
explicit hypothesis `HasTemperedComparison`. The deduction follows the paper:
the tempered case (pp. 65–66) normalizes the operator on the standard module,
and the standard module diagram (Theorem 3.4.2, pp. 70–77) carries it to the
quotient.

## One induction: `arthurOperators_of_comparesProjection`

Fix a sorted induction $I$ of tempered irreducible admissible blocks $\pi$
with real, weakly decreasing exponents $s$, a standard projection $d$ from
$I$ to the induction $Y$ of blocks $J$ at zero, and assume
`ComparesProjection` for $d$: the upper and lower operators $U,V$ exist
uniquely, are covariant for the pinned twist, and satisfy $dU=Vd$.

Let the upper inducing tensor be Levi-normalized (`IsLeviNormalized`).
Specializing `HasTemperedComparison` to the blocks $\pi$ gives
`WhittakerAtZero`, and `StandardWhittakerStatement` then gives
`IsWhittakerOperator` for $U$: $U$ is an involution, a Whittaker twist
exists, and every Whittaker twist $T$ has $T.\mathrm{op}=U$.

Fix any Whittaker twist $T$. Its operator is $U$, hence involutive, so
`standardDescent` applies to $T$ and the standard projection $d$: there is a
unique Arthur descent $A$ of $T$ to $Y$, and an endomorphism $D$ of $Y$
equals $A$ as soon as $D(dx)=d(T.\mathrm{op}\,x)$ for all $x$. The square
$dU=Vd$ is exactly this equation for $D=V$, because $T.\mathrm{op}=U$. Hence
$V=A$ as linear equivalences. So $V$ is an Arthur descent of $T$, and any
other Arthur descent equals $A=V$ by uniqueness. This is `ArthurOperators`.

## The strings: `arthurComparison_of_diagram`

`arthurComparison_of_diagram` derives `ArthurComparisonStatement` from
`MainDiagramStatement` and `StandardWhittakerStatement`. For the given
strings, discrete series and matching permutation $\sigma$,
`MainDiagramStatement` supplies the regular row families, the unique
reordering value, the refined permutation $\rho$ with its Weyl identity and,
for every row family $Q$ and reordering value $R$, the standard projection
$d=$ `langlandsProjection`, the matched inducing data and `TwistedDiagram`
for every family $e$ of block identifications. These are the first parts of
`ArthurDiagram`, taken over unchanged; the same $\rho$ is used throughout.

For the remaining part, `stringProjection` provides, for the sorted
induction in decreasing order of the weights (the reordering by `secondOrder`):
temperedness, irreducibility and admissibility of the blocks
`weightBlocks`, transported along `flattenBlockEquiv`; the weak decrease of
the real parts of the permuted parameter; and real parameters, since the
imaginary part of `firstParameter` vanishes. With every descent $b$ from
`TwistedDiagram` giving `ComparesProjection`, the lemma
`arthurOperators_of_comparesProjection` yields `ArthurOperators` for the
upper permutation $r^{-1}\rho\,\theta(r)$ and the reordered equivalences.

`arthurComparison_of_mainDiagram` supplies the Whittaker normalization by
the Library theorem `standardWhittaker`, so `ArthurComparisonStatement`
follows from `MainDiagramStatement` alone.

## The theorem: `arthurComparison`

`arthurComparison : ArthurComparisonStatement` applies
`arthurComparison_of_mainDiagram` to the Library theorem `mainDiagram`
(module `MainDiagramProof`), which proves `MainDiagramStatement`
(AGIKMS, Theorem 3.4.2). The Whittaker normalization `standardWhittaker`
(module `StandardWhittakerProof`) and `standardDescent`
(module `StandardDescentProof`) enter through the lemmas above. The tempered
case remains the explicit hypothesis `HasTemperedComparison` of the
statement; no other hypothesis is added.
