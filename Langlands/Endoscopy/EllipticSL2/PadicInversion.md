# Simultaneous inversion at fixed regular stable integrals

Fix a p-adic field $F$, a group Haar measure $\mu$ and a reference Schwartz–Bruhat test $f_0$ on $\mathrm{SL}_2(F)$. For the norm-one torus of a quadratic field $F[\sqrt d]$, fix a torus Haar measure $dt$, a nontrivial additive character $\psi$ and a pinning scale $t\in F^\times$. Write $v_F$ for the residue-normalized absolute value and $L$ for [the central Tate epsilon](PadicTransfer.md) `padicLambda d ψ`.

For any regular $z$, nonnorm $u$ and quotient measures $\nu$ compatible with $\mu,dt$, `padicTransfer_eq_tateIntegral` proves

$$
 (\operatorname{padicTransfer} f)(z)=C(z) I_z^\kappa(f),\qquad
 C(z)=\kappa(t)\,\mathrm{baseFactor}(v_F,L,z).
$$

The [Tate-weighted integral](TateIntegral.md) can use any separable closure and either embedding. The proof first computes the difference with a compatible family of quotient measures. The group integral divided by the mass of the torus gives the same value for each of the supplied measures at $z$. Thus a single compatible pair at $z$ suffices. `padicTransfer_lecture_tateIntegral` gives the lecture formula at $t=2$, including the factor $\kappa(2)$.

For a torus test $g$, `PrescribesPadicOrbits` asks that for all such choices and all algebraically closed Galois extensions used to compute the stable integral, the two rational integrals of $f$ satisfy

$$
 O_0(f)=\frac{SO_z(f_0)+g(z)/C(z)}2,\qquad
 O_1(f)=\frac{SO_z(f_0)-g(z)/C(z)}2.
$$

Here $O_0$ uses $M_d(z)$ and $O_1$ its scaling by $u$. The coefficient is nonzero by [orbital inversion](OrbitalInversion.md) and `padicLambda_ne_zero`. If $f$ has the same elliptic stable integrals as $f_0$, `prescribesPadicOrbits_iff` proves equivalence with `AllPadicTransfers`, including genuine transfer and all auxiliary comparisons satisfying the parameter identity. One implication uses inversion on a compatible family over the algebraic closure. The other substitutes the fixed stable integral and the formula for the transferred test in the two equations.

`exists_prescribesPadicOrbits_iff` applies this equivalence to a finite family of nonsquares $d_i$ with $d_i d_j$ nonsquare for $i\ne j$. The measures, characters and scales may vary with $i$. A single $f$ preserves [all regular stable integrals](PadicRegular.md) of $f_0$, including the split ones, and gives these two prescribed values for every $i$ if and only if $g_i(z^{-1})=g_i(z)$ for every $i,z$. This uses `exists_padicTransfers_fixed_regular_iff`.

The formulas are derived from the two rational classes and transfer normalization in T. Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, §2.2, pp. 52–53, (2.5.1), pp. 58–59 and Example 3.37, pp. 74–75. The simultaneous assertion follows by combining the local inversion and simultaneous image theorems.
