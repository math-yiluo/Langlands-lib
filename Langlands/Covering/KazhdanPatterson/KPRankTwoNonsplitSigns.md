# Quadratic signs in the nonsplit chart

These are local calculations for the even power $n$ in [nonsplit transfer](KPRankTwoNonsplitTransfer.md). The quadratic Hilbert symbol is denoted by $(\ ,\ )_2$. Nondegeneracy and local constancy give `nearby_nonsq` by fixing a second argument with symbol $-1$. When $p=(0,d)$ with $d$ nonsquare, $M(p)^2=dI$, hence `center_pow` gives $M(p)^n=d^{n/2}I$.

For a lift $Z$ of this scalar, `scalar_action` computes $g^{-1}Zg$ as $Z$ multiplied by the central image of $(d,\det\pi(g))_2$. Indeed, the [scalar commutator](DeterminantPowerSpecialPair.md) has exponent one in rank two with determinant parameter zero. Evaluating the inverse norm residue pairing on $d^{n/2}$ reduces to the [quadratic pairing](KPQuadraticHilbertPairing.md). The calculation assumes the cocycle has the prescribed restriction to the diagonal torus.

Write $B$ for the [slope](KPRankTwoAffineTransfer.md) at a nearby pair $q$. For $B\ne0$, `unscale` replaces $(t,v)$ by $(t,v/B)$. The representative then has determinant $B/v$. On the regular power locus, `cancel` uses [the trace formula for the star sign](KPRankTwoTraceSymbol.md). If its value times $(d,B)_2$ is $c$, the product of the star sign and the scalar conjugation sign is $c(d,v^{-1})_2$. The [slope sign theorem](KPRankTwoSlopeSign.md) supplies this constant in the limit argument.
