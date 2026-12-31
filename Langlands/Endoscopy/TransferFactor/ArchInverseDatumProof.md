# The inverse endoscopic datum at an infinite place

`Arch.Weil.deltaZeroInverseDatum` proves
[`DeltaZeroInverseDatumStatement`](ArchNormalizationStatements.md).
Let $D'$ have the same endoscopic subgroup as $D$ and the inverse
endoscopic element. Fix quasi-split transfer data for $D$, an absolute
value, and a matching pair with strongly regular $G$-point. For admissible
choices $c$ for $D$ and $c'$ for $D'$ the formula is
$$
\Delta_0(D',c') = \Delta_I(c)^{-1}\Delta_{II}(c)\Delta_{III_1}(c)^{-1}
  \Delta_{III_2}(D,c)\Delta_{IV}(c).
$$
This is the prime convention of Kottwitz and Shelstad, *On splitting
invariants and sign conventions in endoscopic transfer* (2012), §5.5,
p. 16. The two pairings occur in Langlands and Shelstad, *On the
definition of transfer factors* (1987), §§3.2 and 3.4.

The proof first transports the transfer data using equality of the two
subgroups. It forms a choice $b$ by replacing $s_T$ in $c$ by $s_T^{-1}$.
The dual torus map sends this point to $s^{-1}$. All other data are
unchanged, including the data for $\Delta_{III_2}$.

For each fixed cohomology class $y$ the sign value is multiplicative in
the fixed dual point $\kappa$. Indeed, [archimedean torus duality](ArchDualityProof.md)
identifies it with the character attached to the component of $\kappa$,
evaluated at $y$. In `inverse_pairing` the component map and the duality
isomorphism both preserve inversion. Applying this to the splitting class
and to the class of the matching pair gives witnesses for the two inverse
values at $b$, completing the verification that $b$ is admissible.

[Uniqueness of the two values](ArchFirstComparisons.md) identifies these
witnesses with the values selected at $b$. The centralizer bound used
for $\Delta_{III_1}$ follows from strong regularity at the original choice.
Finally [choice independence](ArchIndependenceReduction.md) for $D'$
identifies the product at $c'$ with the product at $b$.
