# Levi tests from the real packets

`WeakGlobalization.WeakLeviTestsStatement` supplies the character hypotheses
of `LeviIsolationStatement` and the real test realization used in
`InducedWeakStatement`. It is the finite character step in the passage from
Arthur, Proposition 6.3.1(iii)(a), to the argument following (6.4.2), and
from Mok (7.3.7) to the isolation in (7.4.17)–(7.4.18).

## Component coordinates

Let $S$ be the Levi component group `M.S` in the sign presentation of
`WeakPacket`. Write $e:X\hookrightarrow S$ for coordinates on the component
set of `RestrictedComparison`. In the regular elliptic case, choose an
origin $x_0$ in the torsor and take $e(b)$ to be the difference from $x_0$.
In the two exceptional cases use **all** ambient components, with the Levi
group equal to the ambient component group. This convention follows the
summation sets of Arthur (4.5.16) and Mok (5.7.23), as in Mok (7.4.5),
(7.4.6) and Remark 7.4.2. The argument only needs injectivity of $e$, so
it works on a subset as well.

The labels belong to the linear dual of $S$ over $\mathbf F_2$. We regard
addition of these labels as multiplication in the monoid `Multiplicative`
of the dual. `Signs.coord` associates to $b$ the character on this monoid
given by $\xi\mapsto(-1)^{\xi(e(b))}$. Only the elementary sign character
`Packet.parityCharacter` from `Packet.CoTempered` is used.

## From labels to distributions

Let $P_v$ be the finite family of real Levi packets at the chosen
auxiliary places, $r_v$ the component restrictions and $\lambda_{v,m}$
the local linear label of a member $m$. Assume `Signs.Covers P`, i.e.
every $\xi$ is a sum of the $\lambda_{v,m_v}\circ r_v$ for one simultaneous
choice of members. This is precisely the conclusion about the Levi in
`WeakPacketStatement`. In the language of `GlobalPacket.Restricted.factor`,
when local pairings are given by the signs of these labels, evaluation of
their pullbacks gives the same finite product of signs. No pairing at a
place outside the chosen family enters this calculation.

`Signs.TraceData` supplies the trace functions $T_{v,m}$ on local tests
and a nonzero scalar $c_{v,m}$ per member. The scalar allows a coefficient
at the origin when restricting a character to a translated fibre.
`TraceData.tests` has coefficient
$c_{v,m}(-1)^{\lambda_{v,m}(r_v(e(b)))}$ at $b$. The statement gives
injectivity of `Signs.coord` and `LeviTests.Covers` for these coefficients,
allowing a common nonzero scalar for each tuple of members. These
conclusions do not require trace independence.

For the realization assertion one supplies the local expansion
`TraceData.Expands`
$$
A_v(b,t_v)=\sum_m c_{v,m}(-1)^{\lambda_{v,m}(r_v(e(b)))}T_{v,m}(t_v)
$$
and a realization of $\prod_v A_v(b,t_v)$ on **one** archimedean test of
`D` for all $b$. Then `D.RealizesLevi` holds for the constructed tests.
If `D.Factors` holds, `LeviFactors` realizes both terms on the same
admissible global test $z\in D.Z$ for all $b$, with common factor
`LeviTests.value`. Distinguished and auxiliary matching tests are
quantified as in `RestrictedComparison.Factors`.

The real trace expansion, realization of decomposable tests and global
factorization are separate inputs. The family conditions in
`Real.RestrictedTrace.Setting.ArchTests` control which parameters occur
at infinity. They do not assert trace expansions or independence.
This step uses neither `Setting.Membership` nor a global trace identity.

## Sources

* J. Arthur, `arthur-2013-endoscopic-classification`, SHA-256
  `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`,
  Proposition 6.3.1(iii)(a), pp. 321–322, 324–326, and §6.4,
  pp. 331–333, 335–336, especially (6.4.2)–(6.4.4) and (6.4.7)–(6.4.11).
* C. P. Mok, `mok-1206-0882-v5`, SHA-256
  `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`,
  Proposition 7.3.1(iii)(a), pp. 198–200, Proposition 7.4.1 and
  Remark 7.4.2, p. 203, and Proposition 7.4.6, pp. 207–208.
