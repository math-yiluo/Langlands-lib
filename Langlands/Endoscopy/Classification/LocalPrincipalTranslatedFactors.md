# Transfer factors under central translation

The Jacquet comparison in Xu, *On Mœglin's parametrization of Arthur
packets for p-adic quasisplit Sp(N) and SO(N)*, Appendix A, in the proof
of (A.1), involves central translates of Levi tests. This internal
criterion separates two operations on their coefficients. The first
translates a matching pair within the Levi. The second restricts the
ambient factor at the translated pair, using the
[Levi comparison](../SimultaneousTransfer/LeviBifactor.md) for the
normalization of Mœglin and Waldspurger, vol. 1, I.3.3.

## Translation in the Levi

For a Levi row $S$, choose one representative of its stable target.
`CentralTranslation` specifies a locus of pairs containing each source
point paired with this representative. The map $T$ on the locus multiplies
the two entries by the prescribed central elements $z,w$. A factor
$\delta$ on this locus has relative factor given by `data` and agrees
with the coefficients of $S$ on the initial pairs. For each step $x$ to
$Tx$, the individual root contributions correspond by a bijection.
The geometric and dual cycles for $(Tx,x)$ are compared to a fixed
pairing term by `PairingRestriction`, which allows changes by boundaries.
Its inverse pairing value is the scalar $\chi$.

## Comparison with the ambient row

For a map $\iota$ of source indices into an ambient row $R$,
`Row.TranslatedFactors` compares the Levi bifactor after $n$ steps to
an ambient bifactor for the coefficients of $R$. It requires root
restriction at each related pair, pairing restriction at any two such
pairs and, if the source is nonempty, agreement of the two absolute
normalizations at one translated pair. The map $\iota$ need not be
bijective. Under these hypotheses `TranslatedFactorsStatement` gives

$$\Delta_R(\iota y)=\chi^n\Delta_S(y)$$

for every source index $y$ of $S$. This is the coefficient law used
for [deep coset tests](LocalPrincipalCosets.md). Verification of the
matching locus, the two bifactors, their restriction properties and the
base value for actual endoscopic data is separate.
