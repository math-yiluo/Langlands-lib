# Purely unipotent representatives for the raw elliptic expansion

`UnipotentRawLiftsStatement` connects projection by a central character
in J. Arthur, *A stable trace formula I. General expansions*, §1 (1.4)
and §2 (2.4), (2.6), with the rational unipotent classes in *A measure
on the unipotent variety*, Theorem 8.1, p. 1269 and the number field
extension on p. 1273. It is a derived statement about normalized orbital
integrals and the projected elliptic vector.

Let $S$ contain all infinite places. Take levels hyperspecial outside $S$
and containing the integral levels almost everywhere in each component.
Suppose the tagged conjugacy classes at each finite place outside $S$
represented by rational unipotents form a finite set. For a central
extension assume that the kernel character is trivial on bounded elements
outside $S$. Fix a distribution basis $D$, a raw invariant $a$ and a
coefficient family $C$ satisfying `EllipticInputs`. Assume that $a$
projects to $C$ at every admissible elliptic unipotent label.

* Let $p$ represent a unipotent orbital label, with element $x$, semisimple
  part $s$ and quotient measure $m$ realizing the ratio $r$. Then there is
  a rational representative $b$ in the same component with element $s^{-1}x$,
  semisimple part $1$ and the same orbital class. One can take a quotient
  measure $n$ at $b$ with the same underlying measure as $m$ and ratio $r$.
  Equality of the measures is heterogeneous (`HEq`) because their types
  refer to the two centralizers. The raw scalars satisfy $a(b,n)=a(p,m)$.
* For any finite set $B$ indexing all tagged rational unipotent labels at
  $S$ bijectively, one can choose a family $P$ of measured lifts realizing
  this indexing, each a rational unipotent element with semisimple part $1$.
  For any identity part $p$ the expansion on all tests
  $$
  (C.\mathrm{ellipticVector}(p))(f)=
  \sum_{x\in B} c(x)\,\mathrm{OrbitalLift.value}(P.\mathrm{measure}(x), f)
  $$
  holds exactly for the scalars $c(x)=a(P.\mathrm{rep}(x),P.\mathrm{measure}(x))$.
  Uniqueness is relative to the chosen lifts. The statement does not claim
  uniqueness of the quotient measures or an unprojected trace expansion.
