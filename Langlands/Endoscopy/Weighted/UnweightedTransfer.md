# The unweighted ordinary Lie identity at the full Levi subgroup

`Langlands.Endoscopy.Weighted.UnweightedTransfer` specializes the weighted
standard comparison of `Langlands.Endoscopy.Weighted.StandardTransfer` and
`Langlands.Endoscopy.Weighted.StandardLocalTransfer` to the unweighted
ordinary identity between unit functions of Lie algebras. That identity is the
shape of the Lie algebra fundamental lemma of J.-L. Waldspurger, *L'endoscopie
tordue n'est pas si tordue, intégrales orbitales* (manuscript, 2006), §4.9,
p. 52, which §4.11(e) uses as an input. The file eliminates the weight, the
stable recursion and the index coefficients by proof, and transfers the
resulting identity from the field of Laurent series over the residue field of
`F` to `F` at every regular parameter. No ellipticity hypothesis enters.

The file works with the Library's class-sum models (`LieSumData`,
`LocalLieFamily`, `StandardDiagram`). It does not identify these sums with the
orbital integrals and the transfer factor of Waldspurger §§1.6 and 4.7, and it
does not compare the Laurent identity with Ngô's theorem.

## The tower with one node

`StableTower.single : StableTower Unit` has a single node of dimension zero
and no proper induced parameter (`proper _ := Empty`). The instance
`IsEmpty (StableTower.single.proper j)` records this, and
`StableTower.single_stable` proves that the stable value at the node equals
the given trivial value: `StableTower.single.stable J j = J j`. This is
`StableTower.stable_leaf`, since the recursion has no term to subtract.

## Weight one on a zero relative space

`pairedProjectedWeight_eq_one` proves `pairedProjectedWeight W y = 1` for a
submodule `W = ⊥` of a finite-dimensional real inner product space and any
family `y : I → V` with a finite, nonempty index type `I`. The weight is the
Euclidean volume of the convex hull of the projected family in `W`. If `W` is
zero, that hull is the whole of `W`. The parallelepiped of the standard
orthonormal basis, which has volume one (`OrthonormalBasis.volume_parallelepiped`),
is also the whole of `W`.

## Unweighted class sums

For `P : LieSumData F` over a nonarchimedean local field, measures
`m : P.Measures` and coefficients `w : P.C → ℂ`,
`LieSumData.unweightedValue P m w` is

$$\sum_{c} w(c)\,|D(X_c)|^{1/2}\int_{G_{X_c}\backslash G} \mathbf 1_U(g^{-1}X_c)\,d\nu_c ,$$

with `X_c = P.point c`, `|D(X_c)|^{1/2} = lieDiscriminantFactor F (P.point c)`,
the quotient measure `ν_c = m.ν c` and the lattice `U = P.U`. In Lean the
integral is `orbitalIntegral P.G (P.point c) (m.ν c) (unitTest P.U)`. The sum
uses the instance `Fintype.ofFinite P.C`, as `lieClassSum` does.

`LieSumData.value_eq_unweightedValue` proves `P.value m w = P.unweightedValue m w`
under the hypothesis `∀ c q, arthurWeight P.μ (P.Y c q) = 1`. In `P.value` each
integrand is the Arthur weight times the orbit function of the unit.

## The full Levi subgroup

For `C : LocalLevi π σ Set.univ`, where the Levi is the whole group, and
`U : LocalLieFamily C e`:

- `LocalLieFamily.weight_univ` proves
  `arthurWeight (U.family.data c).μ ((U.family.data c).Y k q) = 1` for every
  regular parameter `c`, class `k` and coset `q`. `LocalLieFamily.weight`
  expresses the weight as `pairedProjectedWeight (relativeFlat e σ Set.univ Set.univ) _`.
  That relative space is `fixedFlat e σ Set.univ ⊓ (fixedFlat e σ Set.univ)ᗮ = ⊥`
  (`Submodule.inf_orthogonal_eq_bot`). The family of parabolics is indexed by
  `Fin (n + 1)`, which is nonempty.
- `LocalLieFamily.value_univ` proves
  `U.family.value c w = (U.family.data c).unweightedValue (U.family.measures c) w`.

## The unweighted diagram

Given `R : ParameterRestriction ρ η S T` from the parameters of `(D, ρ, S)` to
those of the endoscopic datum `(H, η, T)`, the definition
`StandardDiagram.unweighted σ M R : StandardDiagram ρ σ S M Unit Unit` has
one endoscopic node `(H, η, T, R)`, the tower `StableTower.single`, the node map
`id` and both indices `leviIndex` and `ambientIndex ()` equal to `1`. `σ` and
`M` give the ordinary side.

`StandardDiagram.Realization.unweighted_equation_iff` proves, for a
realization `X` over `π` and a regular parameter `c`,

`X.Equation c ↔ X.weighted c = (X.induced ()).value (R.map c) (fun _ => 1)`.

So the standard identity of this diagram says that the ordinary class sum with
the character of `X` equals the class sum of the endoscopic node with every
character value `1`. Neither stable subtraction nor coefficient remains.

## Transfer from the Laurent series field

Let `π : UnramifiedQuotient F Γ` and let `(ComparisonFields.laurent π).other`
be the corresponding quotient over the field of Laurent series over the
residue field of `F`. Let `X` and `Y` be local data
(`StandardDiagram.LocalData`) of the unweighted diagram over these two fields,
with the same frames `e`, `es` and the same function `χ` on cocharacters.

`StandardDiagram.LocalData.unweighted_of_laurent` assumes:

- `WeightedFacetIndependenceStatement` (stated in
  `Langlands.Endoscopy.Weighted.WeightedFacetIndependence`);
- comparison data for both local data, `X.Good` and `Y.Good`;
- `WaldspurgerGood N (ringChar (LocalField.ResidueField F))` and
  `Module.finrank ℤ D.X ≤ N`;
- the unweighted identity over the Laurent series field at every integral
  regular parameter.

It concludes that, at every regular parameter `c` over `F`, integral or not,

`X.U.family.value (X.image c) (X.character c) = (X.Ui ()).family.value (R.map c) (fun _ => 1)`.

The proof applies `StandardDiagram.LocalData.of_laurent` to the unweighted
diagram and translates both sides with `unweighted_equation_iff`. The kernel
and toral integrality inputs of `of_laurent` are discharged by the theorems
`GeometricLie.ordinaryKernel` and `ToralIntegral.toralIntegralStatement`.

`StandardDiagram.LocalData.unweighted_of_laurent_univ` is the case
`M = Set.univ` and `T = Set.univ`, where the ordinary and endoscopic Levi
subgroups are the full groups. By `LocalLieFamily.value_univ` both the
hypothesis and the conclusion are identities of unweighted class sums:

`(X.U.family.data (X.image c)).unweightedValue (X.U.family.measures (X.image c)) (X.character c)`
`= ((X.Ui ()).family.data (R.map c)).unweightedValue ((X.Ui ()).family.measures (R.map c)) (fun _ => 1)`.

The left side is the sum of normalized ordinary orbital integrals of the unit
of the ambient lattice, weighted by the character of the local data. The right
side is the sum, with all coefficients one, of normalized orbital integrals of
the unit of the endoscopic lattice.
