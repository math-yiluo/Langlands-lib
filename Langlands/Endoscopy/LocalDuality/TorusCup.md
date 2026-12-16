# Computing the local torus pairing

Ngô §1.6.1 uses the character of a local torus cohomology class associated
with a component of the fixed dual torus. This module specifies the pairing
by the exponential boundary and the local invariant, following the torus
duality in Kottwitz, *Stable trace formula: cuspidal tempered terms* (1984),
Lemma 2.2 and §3.1.2.2. It states the compatibility needed to pass from a
finite calculation to geometric points.

For a field $F$ and a separable closure $K$, `torusAction` is the action of
$\operatorname{Gal}(K/F)$ on the actual cocharacters of $T_K$. The maps
`schemeH1Map` and `torusH1Map` postcompose cocycles with the given group
morphism on $K$-points. The latter is bundled as a homomorphism of abelian
groups. `IsDualPullback` compares two fixed dual points by evaluating on
cocharacters before and after postcomposition with the geometric morphism.

Suppose $F$ is nonarchimedean local. To say that the pairing of $\kappa$
with $y$ has value $v$, `HasTorusValue` requires a finite Galois splitting
field $E$ embedded in $K$ over $F$ with `HasTorusValueOver`. Its witnesses
must satisfy all of the following conditions.

* The isomorphism from tensor cohomology over $E$ to geometric first
  cohomology is given by cocharacter evaluation and inflation on cocycles.
* The fixed character over $E$ agrees with $\kappa$ on cocharacters extended
  through the tower $F\subseteq E\subseteq K$.
* An integral exponential boundary of that character and a tensor cocycle
  mapping to $y$ have an evaluation cup with exponential invariant $v$.
  The invariant uses inflation into $K$.

`TorusCupDescentStatement` compares the two evaluations associated with
$f\colon T\to U$, a fixed dual point of $U$ and its pullback to $T$.
It states equality of values on $y$ and $f_*y$ even with independent
splitting fields and representatives. Taking the identity gives uniqueness
whenever a value exists. The comparison is motivated by inflation to a
common splitting field, where naturality of the cocharacter evaluation and
of the exponential boundary can be applied to the same group of automorphisms.
The statement does not assert existence or perfectness.
