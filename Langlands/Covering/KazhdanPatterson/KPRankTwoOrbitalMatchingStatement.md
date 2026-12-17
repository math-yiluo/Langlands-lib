# Orbital word matching in the rank-two discrete spectrum

`KPRankTwoOrbitalMatchingStatement` states a proposed input for
`KPRankTwoLabelMatchingStatement`. The cover data, central character, Lie
group model, exceptional set, tame outside actions, decomposition containing
the distinguished summand, choice of central labels and test operators $Z$
are as in that statement. In particular, the selected local splittings must
give the specified topology. The comparison assumes trace class for the
labelled cover tests and uses the scaled cover traces of all outside words.

Choose continuous ring identifications of the finite completions with
continuous inverses. On the ordinary side write $T(f)$ for the product of
local tests on the canonical Hilbert space at the selected finite places
$V$, with transported Haar measures $m_v^0$. For positive ratios $r_v$ such
that projection sends the given covering measures to $r_v m_v^0$, set

$$
 U(f)=\frac{\prod_{v\in V}r_v}{\operatorname{kpInfinitePowerScale}(K,2,n)}T(f).
$$

This is the factor `kpOrbitalWordScale` for unscaled orbital matches. The
statement asks for an orthogonal irreducible decomposition of the ordinary
discrete spectrum and bounded operators $L(a,s)$ indexed by real labels and
manifold tests. Their ranges are fixed by the outside spherical subgroups,
they commute with local actions at $V$, and each $T(f)L(a,s)$ has trace-class
discrete compression. For **every** anti-genuine tuple $k$ and every ordinary
orbital match $f$, the scaled covering trace minus the ordinary discrete
word trace with $U(f)L(a,s)$ must be a `LineTrace` as a function of the word.

For each outside-spherical ordinary summand $P$ with a compression weight
of positive real part at some such matched test, require irreducible
admissible local representations $\xi_v$ occurring in $P$. Also require
local admissible pairs $(\delta_v,\xi'_v)$ satisfying `IsKPCharacterLift`.
At each place the two ordinary traces must satisfy
$\Theta_{\xi_v}(f_v)=w_v\Theta_{\xi'_v}(f_v)$ with $|w_v|=1$ for every
match of an anti-genuine test. The distinction allows the negative sign
on matched tests for the odd case discussed by Y. Z. Flicker, *Automorphic
forms on covering groups of GL(2)* (1980), §5.3, p. 181. This formulation
assumes the local identities and does not deduce them from that discussion.

For one tuple $f^0$ with all $\Theta_{\xi_v}(f^0_v)=1$,
the compression weight of $T(f^0)L(a,s)$ must be zero off one label and
$u Q(s)$ at that label, where $|u|=1$ and $Q$ is a `KPManifoldTraceFactor`.

The formulation separates the global identity and the normalization on
contributing summands from the finite transfer calculation. Its origin is
the combination of the orbital scaling in `KPLinearOrbitalWord` and local
character factorization in `KPFiniteTestProduct`. It includes the full
discrete spectrum and does not establish the asserted global identity.
