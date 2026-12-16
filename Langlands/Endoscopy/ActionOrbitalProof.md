# The unit orbital integral as a sum of stabilizer masses

`Langlands.Endoscopy.ActionOrbital.unitMass` proves
[`UnitMassStatement`](ActionOrbital.md) for a left action with closed stabilizer
$H=\operatorname{Stab}_G(x)$. Write $C_g$ for the image of $gK$ in
$H\backslash G$ and $H_g=H\cap gKg^{-1}$ for its associated subgroup of $H$.

## Integrability and the volume formula

At a coset $Ha$, the unit test has value one precisely when $a^{-1}x\in U$.
By `IsUnitTransversal`, this is equivalent to membership in some $C_g$ for
$g\in S$. Pairwise disjointness makes that summand unique. Thus
`orbitFunction_eq_sum_indicator` gives the pointwise identity
$$
1_U(a^{-1}x)=\sum_{g\in S}1_{C_g}(Ha).
$$
The images are open, hence measurable, and compact, hence of finite measure
by regularity of the compatible quotient measure $\nu$. Each indicator is
integrable, so the finite sum is integrable. This argument needs no topology
or measurable structure on the set acted upon.

Integrate the sum term by term. In
[`QuotientCosetSum`](../Analysis/Local/QuotientCosetSum.md),
`measureReal_conjugateIntersection_pos` gives $dt(H_g)>0$.
Now `measureReal_cosetImage_eq_div` applies, and `measureReal_cosetSet`
uses left invariance of $dg$. The normalization $dg(K)=1$ gives
$$
\nu(C_g)=\frac{dg(gK)}{dt(H_g)}=\frac{1}{dt(H_g)},\qquad
O_x(1_U)=\sum_{g\in S}\frac{1}{dt(H_g)}.
$$

## Relative indices

`coe_cosetStabilizer` identifies the carrier of the subgroup used in the
index with `conjugateIntersection H K g`, the set measured in the first
formula. It is open by continuity of $h\mapsto g^{-1}hg$. Pulling $K$ back
along two translations and then along the closed embedding $H\hookrightarrow G$
proves compactness.

For the common compact open subgroup $L\le H_g$,
[`Haar.relIndex_mul_measure`](../Analysis/Local/CompactOpenIndexHaarProof.md)
gives $[H_g:L]dt(L)=dt(H_g)$. The proof takes real values of this identity.
Since $dt(H_g)>0$, the natural number `L.relIndex (cosetStabilizer G H K g)`
is positive, ruling out the zero value used for infinite index. Casting the
identity to $\mathbb C$ and dividing by the nonzero factors gives
$dt(L)/dt(H_g)=[H_g:L]^{-1}$. Distributing $dt(L)$ over the first sum yields
$$
dt(L)\,O_x(1_U)=\sum_{g\in S}[H_g:L]^{-1}.
$$

## Relation to Ngô's calculation

Ngô Bảo Châu, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7),
Publ. Math. IHÉS **111** (2010), §1.7, printed p. 16, fixes the left quotient,
inverse action and normalization of $G(\mathcal O_v)$. In the proof of
Proposition 8.2.5, printed pp. 144–146, the calculation on p. 146 takes
$H=I_{\gamma_\xi}(F_v)$, $K=G(\mathcal O_v)$ and $L=J'_a(\mathcal O_v)$
under the centralizer identification. The theorem gives the measure calculation
for one rational orbit given the finite transversal and subgroup inclusions.
Constructing these data, identifying the indices with automorphism counts
and summing with character weights are separate steps.

Source `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
