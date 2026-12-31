# The induction integer for the derived cover of a standard Levi

`NonstandardLeviBoundStatement` derives a strict inequality needed in the
application of induction to the simply connected covers of corresponding
Levi subgroups. See Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VII.9.5, pp. 928–929, and the induction order
in VI.5.8, pp. 703–704. The integer uses the profiles of vol. 1, III.6.1,
p. 376.

Take nonstandard triples $T$ on $(A,B)$ and $U$ on $(C,D)$ over one
field. A `Bound.LeviFace B D` consists of a standard Levi $M$ of $D$
cut out by a cocharacter $\nu$, a simply connected derived cover
$B\to M$, and compatibility of the chosen simple bases under the cover.
The data use `DiagramStandardFace` and `DiagramDerivedCover`.
Composing the two root index maps gives an injection $e$ from the roots
of $B$ to those of $D$ and a corresponding map of simple vertices.

The injection preserves all Cartan pairings and commutes with the ordinary
Galois actions. For each simple vertex $i$ of $B$, let $d(i)$ denote the
number of Galois translates of its connected component. Then
$$
   d(e(i))\le d(i).
$$
Equality holds if the scales of $U$ vary on the component of $e(i)$.

`LeviFace.Compatible` asks that on each simple component of $B$ the scale
$b_U(e(j))$ be a positive rational multiple of $b_T(j)$, with a single
multiplier for that component. Under this hypothesis $N(T)\le N(U)$.
The inequality is strict under the following three conditions.

* `LeviFace.Proper` means that some simple root of $D$ has nonzero value
  on $\nu$.
* `Bound.OneOrbit D` means that every simple vertex of $D$ is a Galois
  translate of a vertex in any given component.
* $N(U)>0$.

The orbit condition accounts for the maximum over components in $N$.
A proper face of a product can retain a whole factor attaining the maximum.
The comparison takes the two triples and their relative simple scales as
inputs. It does not construct the induced triple on the covers.
