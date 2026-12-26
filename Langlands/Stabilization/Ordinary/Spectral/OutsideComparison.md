# Collecting the spherical factors

Arthur, *A stable trace formula I*, §10, pp. 145–146, uses the
identity (8.10) of Proposition 8.3 (p. 111) in the proof of
Proposition 10.7. The argument follows the removal of the self term
and collection of the local test values on pp. 139–140.

## One row

`OutsideRow` indexes the full extension set by the disjoint union
of the proper extensions and a single extra index if the principal
term occurs. This term has weight one. A spectral label is written
as a pair \((\phi',c')\). The term for extension \(e\) is the
product of its stable factor \(s_e(c')\) and a test value \(F(\phi')\)
common to all extensions.

`Identity` is the numerical hypothesis \(r(c')=\sum_e w_e s_e(c')\)
at these parameters. `collected` multiplies it by \(F(\phi')\),
reindexes the full finite sum and removes the extra index. This
gives the sum over proper extensions as \(r(c')F(\phi')\) minus
the principal contribution when present.

## Passage to the Levi sum

`Site.OutsideRows` prescribes Levi maps on the quasisplit form and
matches each datum with a level elliptic class. The extra index
occurs exactly when the source is quasisplit and the Levi datum
is a self class. We require the proper weights and values to agree
with the row, and the transferred test values on missing Levis to
vanish. Hence `vanishing` applies to the product with \(r\), and
`formula` needs `Identity` only on matching Levis.

`Series.proper_outside` uses the lower expansions, the marked
pair rearrangement, the Weyl count and measure transport to express
the proper sum as a difference of inner Levi integrals. The stable
correction uses the given alignment when the source is quasisplit.
The proof applies to a general series, in particular the difference
of the unitary and discrete series with those hypotheses.

This calculation assumes the row identifications, the specialized
spherical identity, the lower expansions, the counting results and
the indicated integrability. It does not construct meromorphic
factors or deduce pointwise coefficients from integral identities.
