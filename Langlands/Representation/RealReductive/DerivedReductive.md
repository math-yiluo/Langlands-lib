# The inherited realizations of the derived group and connected centre

Let `G` be connected, `D` its commutator subgroup, `E` the polynomial
envelope of `D` and `C` the identity component of `E`. The Cartan
automorphism preserves `D`, so `E` and `C` have linear real reductive
structures by `PolynomialEnvelope` and `CompactCartan`.

Connectedness gives `D ≤ C`. A central element of `C` therefore commutes
with `D`, and it commutes with the centre of `G`. These two subgroups
generate `G` by `surjective_derivedCentreMultiplication`. Consequently
the centre of `C` embeds in the intersection of `E` with the centre of
`G`, which is finite by `finite_center_inter_derivedEnvelope`.
`commutator_eq_top_of_finite_center` now makes `C` perfect, so its image
in `G` lies in `D`. Thus `D = C` and in particular `D` is open in `E`.
This gives `derivedReductive` using the ambient involution and the
restricted realization. The Lie radical equals the Lie centre, which is
zero since `D` is connected with finite centre.

The full centre is its own polynomial envelope. Indeed, the commutation
equations with any fixed group element are linear in the ambient
algebra, and real linear functionals separate points. The Cartan
automorphism preserves the centre and its identity component. The
identity component is open in the centre and has the inherited
realization `centralReductive`. This component is connected, and it is
compact when the full centre is compact.

These constructions supply the linear structures for the factors of
the product used by Borel–Wallach, *Continuous Cohomology, Discrete
Subgroups, and Representations of Reductive Groups*, second edition
(2000), II.5.1 and proof of II.5.4, printed pp. 40–41.
