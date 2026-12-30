# The ordinary local comparison at a transverse point

`Langlands.Ngo.OrdinaryTransverseStatement` is a conditional form of the
local orbital calculation in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Lemma 8.5.7 and §§8.5.8–9, pp. 158–160. It uses the matching
measures and the Kostant normalization of `OrdinaryPair.Comparison`.
The field $k$ here is the residue field at the place, so the factor for
a simple resultant zero is $\#k$. Over a smaller field of cardinality
$q$ this is $q^{\deg v}$.

For an ordinary pair $P$, let $d_H,d_G$ be `endoscopicOrder` and
`ambientOrder`, the orders of the discriminants on the geometric disc
before and after transfer. Write $r$ for `P.exponent`. By
`OrdinaryResultantStatement` these are finite orders with $d_G=d_H+2r$.
The hypothesis $d_H+r\le 1$ allows precisely the triples
$(d_H,d_G,r)=(0,0,0),(1,1,0),(0,2,1)$.

In addition to `Local.GeometricArcCentreStatement` for descent of the
ordinary character, the statement uses four geometric hypotheses.

* `SmallEndoscopicTorsor` and `SmallAmbientTorsor` require unique
  translation between any two integral Lie cosets for the **full**
  section model whenever the corresponding discriminant order is at
  most one. These conditions express the simple transitivity used in
  §8.5.8 and on the endoscopic side of §8.5.9. The fixed basepoints
  come from the Kostant sections.
* `SmallNeutralEquality` requires equality on completed integral
  points of the **neutral** models under the matching isomorphism for
  $d_H\le 1$ and $r=0$.
* `SimpleResultantChart` concerns the third triple. For each matching
  isomorphism and geometric Frobenius lift, use Kottwitz coordinates
  for the ambient neutral model. Require a `RootLineChart` on the
  ambient full fibre as in §§8.3.4–7, and `HasTorusQuotient` for
  the two neutral models with the same Frobenius sign. In the nonsplit
  case `IsNegativeCoroot` requires a loop over the distinguished full
  Picard point whose neutral twist class in Galois coinvariants is
  $-\alpha^\vee$ in a transferred chart, for a root satisfying
  $\kappa(\alpha^\vee)\ne1$. This is the complementary root condition
  of §1.9. The character of the full twist is determined by descent.

The conclusion is the equality of the ambient weighted orbital integral
with $(\#k)^r$ times the stable endoscopic integral for the unit tests.
The geometric hypotheses concern the actions and subgroups themselves.
Constructing their coordinates, proving simple transitivity and identifying
the two local factors for a common global model are separate problems.
