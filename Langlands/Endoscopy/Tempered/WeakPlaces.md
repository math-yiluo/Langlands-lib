# Fields, central characters and finite places

`WeakGlobalization.WeakPlacesStatement` is the finite-place part of the
[generic assembly](WeakAssembly.md). It takes earlier inputs for the
individual cuspidal classes. It gives the determinant and local tests for
their sum with the original multiplicities. It uses a `Setting` for the
fields, involution, and ambient cuspidal classes. Its chosen lift and
standard image are unrestricted here.

## Earlier inputs

`Places` fixes a totally real $K$, a finite prime $u_0$, and the unique
prime $w_0$ of $E$ above it. The prescribed fields are used in the coordinates
$K_{u_0}, E_{w_0}$. Identifications with independently given fields, Weil
groups, the surjective reciprocity maps in the Artin convention, inertia
and the GL localization maps are supplied by the application. For Arthur
$E/K$ has degree one and the involution is trivial. For Mok the `CMData`
include a totally complex quadratic extension unramified at every finite
place away from $u_0$. The [unitary embedding data](../GlobalPacket/Unitary.md)
for the ambient datum and each block have the same nontrivial involution,
with the prescribed standard parities $\kappa(-1)^{n-1}$ in rank $n$.
One works with their localized embeddings at $u_0$. Arranging particular
characters there, and the required global field and simple automorphic
classes, are earlier existence problems.

The class codes embed rank by rank into actual cuspidal operator
isomorphism classes. Each selected code represents a
[unitarizable fixed class](../GlobalPacket/Blocks.md) for contragredience
after the indicated field automorphism. The Hecke character $\omega_i$ is
the central character of a representative, with component at $w_0$ giving
the determinant of the prescribed Weil action under reciprocity. The
ordinary case uses $\omega_i^2=1$ and trivial central character in
symplectic type. The sign assignments, localization maps, and compatibility
with these cuspidal classes are inputs. No analytic construction of those
maps is asserted.

`Places.determinant` is $\prod_i\omega_i^{m_i}$. Evaluation at $w_0$
must give the product of the local determinants with these powers. In the
ordinary case this character has square one. For a symplectic target the
symplectic blocks have trivial character and the others occur evenly, so
the whole character is trivial. In orthogonal type this construction keeps
the determinant character which enters the outer form or the embedding.

## The two local conditions

* For Arthur, `OrdinaryAt` supplies diagonal quasicharacters at each finite
  $v\ne u_0$, with at most one ramified entry in a block and with all
  blocks outside a single optional exceptional index unramified. This uses
  the spherical description and the disjoint ramification choice on
  p. 323. The proof obligation is diagonalization of every block of the
  full localization and `ArthurPlace.Sparse` for the expansion after
  `ArthurPlace.once`. Dropping repetitions occurs **before** localization.
  Equal local characters from different blocks still count separately.
  Tameness is unnecessary for this bound. See the [diagonal finite-place
  definitions](../Real/ArthurFinitePlace.md).
* For Mok, `UnitaryAt` uses every prime over $v\ne u_0$, including both
  choices at a split place. On each generator the standard representative
  is its underlying representative multiplied by the ambient embedding
  character via reciprocity. Sphericity is supplied on these individual
  underlying images as triviality on inertia and the Deligne group. This
  is an explicit compatibility condition on the simple globalizations
  and embedding twists. The assembled conclusion uses the same underlying
  localization map and [unramified image test](../Real/FiniteLocalCancellation.md)
  on the full generic sum. This gives the spherical parameter test in the
  specified coordinates. No comparison of spherical traces is asserted.

These hypotheses keep the local constraints on the simple blocks even
when they require simultaneous choices. In particular, realizing the
unitary twists and the unramified field conditions is left open. None of
the conditions requires a previously globalized compound parameter.

## Sources

* J. Arthur, `arthur-2013-endoscopic-classification`, SHA-256
  `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`,
  pp. 317–319 Corollary 6.2.4, pp. 320–323 Proposition 6.3.1(i)–(ii),
  especially the character choices on p. 323.
* C. P. Mok, `mok-1206-0882-v5`, SHA-256
  `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`,
  p. 192 Lemmas 7.2.1–7.2.2, pp. 196–199 Corollary 7.2.7 and
  Proposition 7.3.1(i)–(ii).
