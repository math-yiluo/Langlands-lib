# Changing the inducing parabolic

`ChangeParabolicStatement` formulates the independence asserted just after
the trace definition in Waldspurger, *La formule des traces locale tordue*,
arXiv:1205.1100v2, §2.7, p. 39. Work over a characteristic zero
nonarchimedean local field with full Levi height lattice coordinates and
a unitary ambient character.

For a rational chamber system $C$ and any of its chambers $T$, the chart
of $T$ can be made the base of a rational chamber system with the same
indexed parabolic data and the same linear realization of the height
space. This amounts to changing the distinguished index. The common
embedding, twisted origin and compact subgroup allow all the conditions
on the base to be transported.

More generally let $C'$ have the same indexed `LeviCoordinates` and the
same height realization as $C$, with either choice of distinguished
index. If $J$ is a weighted family for $C$, it is a weighted family for
$C'$ and every weighted family for $C'$ equals it. For any probability
Haar measure on the imaginary torus the two `IsRationalPhi` conditions
on a map $\Phi$ then agree. Thus changing the inducing parabolic in this
system preserves the characterization in §6.4. The metric, compact
subgroup and lattice coordinates stay fixed.

The source of the trace equality is comparison of the compact pictures
in general position by the standard intertwining operator between the
two bases. In this comparison one uses the composition factors of the
standard operators together with the $\mu$ factors at the half-shift.
The common change of normalization of the chamber family has value the
identity at zero in the identified picture. The chamber limit and
cyclicity of the finite-rank trace give the same distribution. Regularity
then extends the equality over the imaginary torus. When the character
is nontrivial on the fixed Levi center, `CentralVanishingStatement`
instead gives zero for both families. The final equivalence also uses the
common embedding and twisted origin, which determine the same affine
projection on heights.
