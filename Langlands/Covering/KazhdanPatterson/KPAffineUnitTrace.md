# A supercuspidal representation detected by one affine character

`kpAffineUnitTrace` proves `KPAffineUnitTraceStatement`. Over a
nonarchimedean local field $F$ of characteristic zero let
$G=\mathrm{GL}_{m+1}(F)$ with $m>0$. Fix a uniformizer and a nontrivial
additive character of the residue field. Let $f$ be `affineGenericTest`
with all weights equal to one on the Iwahori radical $I^+$. There exists an
irreducible smooth supercuspidal representation $\pi$ of $G$ with trivial
scalar action, square integrable modulo the centre, such that for every
Borel Haar measure $\mu$ on $G$,
$$
\operatorname{tr}\pi(f)=\mu(I^+).
$$

## Derivation

This combines the selection argument of `KPWildAuxiliary` with the
multiplicity bound of `KPAffineLinearTrace`. For the given additive
character choose a nonzero parameter at which the Kloosterman sum is
nonzero. The central average of the corresponding selection test has a
nonzero regular orbital integral. Density of tempered traces for the trivial
central character supplies an irreducible tempered representation with
trivial central action and nonzero trace on the selection test. Selection
implies supercuspidality, and essential square integrability together with
unitarity of the central character gives square integrability modulo the
centre.

Expanding the selection test shows that some weight tuple $r$ with
$\prod_i r_i=1$ gives a nonzero trace. To conjugate its test to the chosen
one, put $d_i=\prod_{j\ge i}r_j$. In cyclic order these satisfy
$d_i=r_i d_{i+1}$, including at the last index since $d_0=1$. Lift $d_i$
to units in $F$ and form the corresponding diagonal matrix. Conjugation
preserves $I^+$ and multiplies its $i$th affine coordinate by
$d_i/d_{i+1}=r_i$. The character distribution is conjugation invariant,
so its value on $f$ is nonzero as well. Haar scaling gives nonvanishing for
every choice of measure, leaving only the volume alternative in
`kpAffineLinearTrace`.
