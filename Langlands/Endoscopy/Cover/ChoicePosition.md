# The relative position and comparison for a classical choice

`ChoicePositionStatement` constructs the covered torus maps in the proof
of Proposition 4.5.1 of Kaletha, *Covers of reductive groups and
functoriality*, arXiv:2209.14357v2, pp. 66–68. It gives the comparison on
the fibre of a fixed aligned quasi-split choice, in the split matrix
coordinates of `AlignedComparison`.

Take the inverse datum, the Weil form of the transfer data and a
classical choice for a strongly regular point over a nonarchimedean
local field. Assume that the admissible torus map is an isomorphism,
the image point on the torus maps to the specified group element and
the complementary roots have values different from one. Require continuity
of the Weil χ-characters on their individual root stabilizers. The general
inputs are `AbsoluteEmbeddingStatement`, `TitsParameterStatement`,
`OrbitSquareStatement`, `AlignedComparisonStatement`,
`CharacterSquareStatement` and the Weil uniqueness statement for
$\Delta_I$.

The result identifies the inverse endoscopic element on the common torus,
gives $\Delta_{III_1}=1$ and realizes $\Delta_{III_2}$ by pairing the
classical cocycle $a$. It supplies the signed root extension, its algebraic
χ-character and the fibre pinning normalized by $\Delta_I$. For a pair of
classical matrices $c_H=j(a)c_G$ it gives χ-coordinates and the following
conclusions for **every** such choice of coordinates.

* The two based root pairings give absolute Tits labels $t_G,t_H$.
  Their quotient has square one. The ratio $r_G/r_H$ of the classical
  cochains is realized by a continuous parameter $r$ for $t_G/t_H$.
* The common dual torus embeds topologically into the matrix L-group.
  There is an injective continuous torus L-map for $t_G$ with section
  $m_Gs_0$. For every extra label $t_x$ equipped with a parameter $u_0$
  there is one for $t_H t_x$ with section $j(u_0^{-1})m_Hs_H$. Here
  $m_G,m_H$ are the Tits representatives of the χ-coordinates.
* These maps satisfy `ComparesAtPosition` for any ordinary torus
  correspondence agreeing with the classical pairing on continuous
  cocycles, given bounded cochain lifting.

In particular, `ComparesAtPosition` quantifies over sign realizations
of $t_G/t_H$ and $t_x$ and auxiliary data satisfying `TorusComparisonAt`,
continuity of the projection, naturality, ordinary correspondence and
bounded lifting on the auxiliary torus. It gives the unique relative and
genuine characters and the identification with the signed root extension
preserving the χ-character. For the pinning-normalized prime value
$\Delta$ without $\Delta_{IV}$, `ComparedFibre` yields
$$
\Delta=\Delta'_x(b)\mu(b), \qquad
\Delta\,\nu(y)=\Delta'_x(b)\mu_1(b,y).
$$
The points $b,y$ lie above the chosen point, $\mu_1(b,y)=\mu(b)\nu(y)$
on the whole fibre product and $\nu$ restricts to $\lambda^{-1}$ on the
auxiliary kernel. The hypotheses still require the auxiliary torus data.
The assertion concerns one choice and gives no extension of these
functions from the torus to the entire endoscopic group.
