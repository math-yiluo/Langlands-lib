# Transitivity of the inner-form relative factor at infinity

`Arch.Weil.innerFormRelativeFactorTransitivity` proves
[`InnerFormRelativeFactorTransitivityStatement`](ArchInnerFormStatements.md).
For three strongly regular pairs, witnessed values formed with a common
twisting cochain satisfy $r_{12}r_{23}=r_{13}$. This is the product law
of Langlands and Shelstad, *On the definition of transfer factors* (1987),
Lemma 4.1.A. The proof adapts the [Weil relative-factor argument](WeilInnerTransitivityProof.md)
to the archimedean sign pairing. It pulls the three dual elements back to
a common source torus, using `Arch.torusDuality` for the pairing laws.

## Projecting the three cochains

The predicates in `Arch.Weil.Inner` isolate the cocycle and pairing
conditions of the relative invariant in §3.4.

* `HasProjectedValue x f κ v` says that applying the torus map $f$ to the
  cochain $x$ gives a locally constant cocycle whose class pairs with
  $\kappa$ to give $v\in\mathbb C^\times$.
* `PairValue x y l r κ v` imposes those conditions on the relative
  expression $l(x)^{-1}r(y)$. The two input cochains need not individually
  be cocycles.

`pair_mul` takes the product of the three source tori. Each relative
expression becomes the image of the triple cochain under a difference
of maps. For these three maps, `common_quotient` quotients the source by
their common kernel on $K$-points. The maps descend over $F$, and every
cocharacter of this quotient lifts to the source after multiplication by
a positive integer. The images under all three maps determine a point in
the quotient, so their cocycle identities and local constancy give a
single locally constant quotient cocycle.

`projected_mul` pulls the characters back and evaluates them on that
cocycle class. Functoriality and uniqueness recover the original values.
Multiplicativity in the character therefore reduces the pairing identity
to an identity on quotient cocharacters, including those for which only
a multiple lifts.

## The identity on cocharacters

Write $l_{ij},r_{ij}$ here for the two torus maps into the quotient for
pair $ij$, incorporating the changes of tori at repeated points. For a
common $n>0$, suppose the lifted coordinates $\nu_i$ and the three
quotient cocharacters $m_{ij}$ satisfy
$$
 n m_{ij}=(r_{ij})_*\nu_j-(l_{ij})_*\nu_i.
$$
`Triangle.dual` proves
$\kappa_{12}(m_{12})\kappa_{23}(m_{23})=\kappa_{13}(m_{13})$.
The auxiliary predicate `Triangle.Coord` records that the coroot image of
a coordinate is obtained from $y+nd$ by the pinned lattice map and the
chosen torus identification, and records the value of $s_T$ on the image
of $d$. For fixed $y,n$ and identification this value is unique by torsion
freeness of the cocharacter lattice.

Start with $y$ lifting the first coordinate and $d=0$, giving value $1$.
The quotient kernel implies centrality on the $n$th roots of unity, so
all endoscopic roots take values divisible by $n$ on $y$. Thus `move`
can change the choice at a repeated point using the
[transport of pinned coordinates](ArchInnerIndependenceProof.md). The
correction to $d$ lies in the endoscopic coroot span and contributes
value $1$. Within a pair, `step` writes the difference between the second
coordinate and the identified first coordinate as $n\delta$. The
saturation condition in `IsSUElement` makes the character on $m_{ij}$
equal to its value on the image of $\delta$ from the second torus.
Consequently `step` multiplies the recorded value by
$\kappa_{ij}(m_{ij})$. Following $1,2,3$ and going directly from $1$ to
$3$ now give the claimed equality by uniqueness at the third point.

## Cancellation of the changes of choice

The three witnesses can use six different choices. At each repeated
point [`one_side`](ArchInnerTransport.md) supplies an isomorphism, a
change cocycle and its pairing $w_i$. Write $Q_i$ for the quasi-split
part in the first choice at each point and $v_{ij}$ for the original
relative pairing. The other choice has quasi-split part $Q_i w_i$.
Removing the change cocycle multiplies the pairing by $w_i$ on the left
(`adjust_left`) and by $w_i^{-1}$ on the right (`adjust_right`), since
the first coordinate is inverted. Applying `pair_mul` gives
$$
 v_{12}(v_{23}w_2)=v_{13}w_1w_3^{-1}.
$$
By strong regularity, [the middle product is nonzero](ArchQuasiSplitNonzero.md).
Substituting this identity and cancelling $Q_2$ in
$(Q_1/Q_2)v_{12}\,(Q_2w_2/Q_3)v_{23}$ gives
$\bigl(Q_1w_1/(Q_3w_3)\bigr)v_{13}$ as required.
