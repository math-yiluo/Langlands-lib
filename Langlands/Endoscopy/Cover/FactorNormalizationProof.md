# Proof of the normalization rule

`Langlands.Endoscopy.Cover.factorNormalization` proves
[`FactorNormalizationStatement`](FactorNormalization.md). The conventions are
Kaletha, *Covers of reductive groups and functoriality*, (4.3.3)–(4.3.4) and
Proposition 4.5.1, Kottwitz–Shelstad, *Foundations of twisted endoscopy*,
§5.3, pp. 64–65, and Kottwitz–Shelstad, *On splitting invariants and sign
conventions in endoscopic transfer*, §5.5, (5.5.2). The theorem pairs
`pinningChange`, which proves `PinningChangeLaw`, with `ellipticNormalization`,
which proves `EllipticNormalizationLaw`.

## The two splitting classes

`pinningChange` applies `isDeltaIValue_deltaI` to the existence fields of the
two admissibility proofs. Thus each selected $\Delta_I$ really is a pairing
as in Langlands–Shelstad, *On the definition of transfer factors*, §§2.3 and
3.2. The helper `change_pairing` extracts the two witnesses $x,y$ in
$H^1(F,T_{\rm sc})$ and the corresponding fixed dual points. Both points
restrict the same $s_T$, so subtype extensionality identifies them. Write
$e$ for the isomorphism from `LocalDuality.torusDuality` and $[\kappa]$ for
the component of the common fixed point. The two evaluations are
$e([\kappa])(x)$ and $e([\kappa])(y)$. Multiplicativity in the class gives
the ratio on $y/x$. Multiplicativity of the component map and of $e$ gives
the inverse evaluation for $\kappa^{-1}$. The equation for $s_T$ and
`IsInverseDatum` identify its image as $s^{-1}$.

## Comparing the two lifts

The new splitting value equals the old value times the unit `pinningRatio`.
Associativity moves the unit outside the four-term product. Appending the
unchanged discriminant gives the same result for `deltaZero` by definition.
`move_comparison` cancels just this unit to transport each comparison in both
directions. Uniqueness of the new cover value uses that $\mu_1(p)$ is a
unit. The version with the discriminant appended also uses the explicit
hypothesis $R\ne0$ for that cancellation.

Multiplying by $\varepsilon$ gives the normalized identities. The equation
$j(p_2)=\gamma_H$ lets `IsWhittakerNormalizedPrime` evaluate a prescribed
function at that auxiliary argument. If $\varepsilon' m=\varepsilon$,
associativity gives the compensated change on both sides.

## Elliptic case

`ellipticNormalization` uses `EllipticSL2.pinnedAuxiliary_comparison` at
both pinnings and `pinnedRoot_change` at the cover lift. The same character
appears at both pinnings, so the auxiliary factor acquires the same quadratic
multiplier $m$. By `normWeight_sq`, $m^2=1$. Cancelling $m$ against its
inverse in $(mL)^{-1}(mz)$ gives both rescaling identities and the comparison
at the rescaled pinning. This cancellation does not require $L\ne0$.
