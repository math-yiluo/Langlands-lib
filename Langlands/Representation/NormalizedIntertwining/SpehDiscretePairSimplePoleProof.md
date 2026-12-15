# The simple-pole bound for a Speh block and a square-integrable block

`spehDiscretePairSimplePole` proves `SpehDiscretePairSimplePoleStatement` from
`SpehDiscretePairInputs`. It gives the pole bound in Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)* (1989), §I.6.2 (i), pp. 619–620, assuming the
holomorphy hypothesis for shorter Speh blocks in that statement.

The proof applies `spehDiscretePairSimplePole_of_discretePairPole` from
`SpehDiscretePairSimplePoleReduction` to `discretePairPoles` from `DiscretePairPolesProof`
(§I.4, Lemma (i)). For a Speh block of length one, §I.4 supplies the bound directly.
For length `k + 1 > 1`, the reduction splits off the first segment. The shorter
block exchanges with the square-integrable block at a point shifted by `1/2`,
where the induction hypothesis gives holomorphy. The remaining exchange involves
two square-integrable blocks, so §I.4 bounds its pole.

The descent in `ScaledNormalizedHolomorphy` carries the resulting regular presentation
back along the split embedding. The shift `-k/2` in the remaining exchange occurs
in both the variable and the center of the polar factor, so it cancels. Thus the
factor on the original pair is exactly
`1 − q^((s₀ − s₁) − (s'₀ − s'₁))`. This proves regularity after multiplication
by that factor and leaves open whether the operator itself is regular.
