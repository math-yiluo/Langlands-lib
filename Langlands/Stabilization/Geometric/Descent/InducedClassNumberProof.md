# Finite class sets for induced tori: proof

`inducedClassNumber` proves `InducedClassNumberStatement`: for an induced
torus $Z$ over a number field $F$ there is a finite list $B$ of finitely
supported families $b = (b_v)_v$, $b_v \in Z(F_v)$, such that for every
finitely supported family $z$ one can choose $b \in B$ and $a \in Z(F)$ with
$a_v b_v z_v^{-1}$ in a compact subgroup of $Z(F_v)$ at every finite place
$v$. The arithmetic input is the finiteness of class groups of number fields
(Mathlib's instance for `ClassGroup (𝓞 K)`), used through the module
`InducedClassNumberArithmetic`. The route is the one sketched in the
Markdown of `InducedClassNumberStatement`, with the class groups of the
fields $E_i$ below in place of the adelic class number theorem.

## Transport along isomorphisms

`InducedClassNumber.HasFiniteClassRepresentatives G` is the conclusion of
the statement for one group scheme $G$ over $\operatorname{Spec} F$.
`HasFiniteClassRepresentatives.of_iso` transports it from $H$ to $G$ along
an isomorphism $e : G \cong H$: the list is mapped by $e^{-1}$, the rational
point by `rationalPoints.map e.inv`, and the compact subgroups by the
continuous homomorphism `affinePointsTarget e.inv` of local points, using
`localSection_map` and `affinePointsTarget_inv_hom` to compute the image of
$a_v b_v z_v^{-1}$.

## The unit group of a product of fields

Let $E_i$, $i < n$, be number fields finite over $F$ and $A = \prod_i E_i$.
`InducedClassNumber.Model E` is the unit group scheme
`FiniteAlgebraUnits.groupScheme` of $A$, for the basis `modelBasis E`.

* `chart E v` is the isomorphism of topological groups from its local
  points at a finite place $v$ onto the units of
  `LocalAlgebra E v` $= \prod_i F_v \otimes_F E_i$. It is
  `FiniteAlgebraUnits.pointChartHomeomorph` composed with the algebra
  isomorphism $F_v \otimes_F \prod_i E_i \cong \prod_i F_v \otimes_F E_i$
  (`tensorPi`, from `Algebra.TensorProduct.piRight`).
* `rationalPoint E a` is the rational point of the model given by
  $a \in A^\times$, through `FiniteAlgebraUnits.rationalPointsEquiv`.
  `chart_localSection` shows that its local component at $v$ goes to
  $(1 \otimes a_i)_i$, that is to `localUnits E v a`; the proof uses the
  naturality `FiniteAlgebraUnits.affinePointsEquiv_naturality` of the
  identification of points with units along $F \to F_v$.
* `hasFiniteClassRepresentatives_model`: to a family $z$ of local points
  attach the family of units $(\mathrm{chart}_v(z_v))_v$ and, when $z$ is
  finitely supported, its tuple of ideal classes `familyClasses`, a value
  in the finite group $\prod_i \mathrm{Cl}(E_i)$. If two finitely supported
  families $b$, $z$ have the same classes, `exists_mem_integralUnits` gives
  $a \in A^\times$ with $(1 \otimes a)\,\mathrm{chart}_v(b_v)\,
  \mathrm{chart}_v(z_v)^{-1}$ in `integralUnits E v` for every finite $v$.
  Hence $a_v b_v z_v^{-1}$ lies in the preimage of `integralUnits E v`
  under `chart E v`, a compact subgroup since `chart E v` is a
  homeomorphism and `isCompact_integralUnits` holds. The selection lemma
  `exists_finset_of_finite_classes` then produces the finite list.

## Induced tori

Given the induced torus $Z$, its splitting field $L$ is finite Galois over
$F$, hence a number field (`NumberField.of_module_finite`), and so are the
intermediate fields of $L/F$. The Library theorem
`inducedTorusWeilDecomposition` gives intermediate fields $E_i$ and an
isomorphism of $Z$ with the Weil restriction of $\mathbb{G}_m$ from
$\prod_i E_i$; `WeilGmRational.unitsIso` identifies this Weil restriction
with `Model E`. Transport along the composite isomorphism
(`HasFiniteClassRepresentatives.of_iso`) applied to
`hasFiniteClassRepresentatives_model` proves the statement. The argument
covers the empty product, $n = 0$, without a separate case.
