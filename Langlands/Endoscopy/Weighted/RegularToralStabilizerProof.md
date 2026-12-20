# The maximal torus of a rational point of a regular Lie class: proof

Module `Langlands.Endoscopy.Weighted.RegularToralStabilizerProof` proves
`Langlands.Endoscopy.Weighted.RegularToralStabilizerStatement` (module
`Langlands.Endoscopy.Weighted.RegularToralStabilizer`) as the theorem
`Langlands.Endoscopy.Weighted.regularToralStabilizer`. The auxiliary lemmas are in the
namespace `Langlands.Endoscopy.Weighted.RegularToralStabilizerProof`.

Throughout, $F$ has characteristic zero, $K$ is an algebraic closure of $F$, and `d` is
a Galois pinning of $G$ with $F$-torus $j_0 : T_0 \to G$. Its split pinning
`d.toSplitPinning` of $G_K$ has torus $(T_0)_K$ and inclusion $(j_0)_K$. For a tangent
vector $t$ of $(T_0)_K$ over $K$, the coordinates of $t$ are the $\varepsilon$-coefficients
of the dual-number values $\chi(t) = 1 + \varepsilon\,(\cdot)$ of the characters $\chi$.

The proof has two steps. Over $K$, the Weyl group acts freely on regular toral vectors
in characteristic zero, so the scheme centralizer of the image of $t$ in the Lie algebra
of $G_K$ is the pinned torus. The descent statement for this centralizer then passes the
description to the rational element $Y$, keeping the given conjugator.

## The Weyl order

`weyl_unit` shows that $|W|$ is a unit of $K$, where $W$ is the Weyl group of the root
datum of `d.toSplitPinning`. The field $K$ has characteristic zero because
`algebraMap F K` is injective. The root index is finite, so
`Langlands.Ngo.finite_weylGroup` shows that $W$ is finite. Hence $|W|$ is a positive
integer, nonzero in $K$, and therefore a unit.

## The toral evaluation point

`exists_tangent_unit` takes $X$ with `ToralRegular X` and a tangent vector $t$ of
$(T_0)_K$ whose coordinates are the values of $X$. It produces a $K$-algebra map $x$ from
the toral algebra (the symmetric algebra of the character lattice) to $K$ with
`IsToralTangent t x`, sending `rootDiscriminant` to a unit.

The split torus theorem `Langlands.Ngo.toralTangent` gives, for each $K$-algebra $A$, a
bijection $e_A$ from tangent vectors over $A$ to such algebra maps, with
`IsToralTangent ξ (e_A ξ)`. Take $x = e_K(t)$. By `rootDiscriminant_val` the root
discriminant is the product of the linear generators of the roots $\alpha$. The tangent
equation sends each generator to the coordinate of $t$ at $\alpha$, which is
$X(\alpha)$. So $x$ sends the discriminant to $\prod_\alpha X(\alpha)$. Each factor is
nonzero by `ToralRegular X`, hence the product is a unit of the field $K$.

## The full centralizer over the algebraic closure

`fullToralCentralizer` proves `FullToralCentralizer K d.inclusion y` for
$y$ the image under `Lie.kernelBaseChangeEquiv` of `Lie.targetMap d.toSplitPinning.inclusion K t`,
for $t$ and $X$ as above. The predicate asks that $(j_0)_K$ represent the full centralizer
of the preimage of $y$ under that equivalence. This preimage is
`Lie.targetMap d.toSplitPinning.inclusion K t`, which is `toralVector d.toSplitPinning t`.
`GeometricLie.weylUnitCentralizer`, the proof of
`GeometricLie.WeylUnitCentralizerStatement`, applies to the split pinning of $G_K$ with
the unit Weyl order of `weyl_unit` and the point $x$ of `exists_tangent_unit`. It gives
exactly this representability.

## Descent to the rational element

`regularToralStabilizer` fixes $X$ with `ToralRegular X` and $Y$ in
`stableToralClass d X`. Let $t$ be a tangent vector with coordinates $X$ and
$g \in G(K)$ with $\operatorname{Ad}(g)Y_K$ equal to the image of $t$. Rewriting with
this equation, `fullToralCentralizer` gives the hypothesis `FullToralCentralizer` of
`GeometricLie.ToralConjugationStatement` for $Y$ and $g$. Its other hypothesis, that
$(j_0)_K$ is a maximal torus, is the field `d.isMaximalTorus`. The theorem
`GeometricLie.toralConjugation` proves the statement, so both conclusions follow.

- Membership of $Y$ in `stableToralClass d X` is by definition the existence of such a
  pair $(t_0, g_0)$. The first conclusion of `toralConjugation` for $g_0$ gives a
  maximal $F$-torus $j : T \to G$ representing the full centralizer of $Y$.
- For the second part, any commutative representative $j$, tangent vector $t$ and
  conjugator $g$ satisfy the hypotheses above. The second conclusion of
  `toralConjugation` for this $g$ gives a unique isomorphism
  $c : T_K \to (T_0)_K$ with $(j_0)_K \circ c = \operatorname{Int}(g) \circ j_K$, which
  is `ConjugatesTori K j d.inclusion g c`.

The proof does not use the coordinate comparisons of
`Langlands.Endoscopy.Weighted.StableToralClassProof`. The coordinates enter only through
the tangent equation of `Langlands.Ngo.toralTangent`.
