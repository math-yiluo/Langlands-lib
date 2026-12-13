# Induced centres of finite products

`BlockPointModel.IsPointProduct.induced_center` treats an affine group scheme locally of finite type over a field with projections exhibiting a nonempty finite product on every test scheme. If induced tori represent the centre functors of the factors, an induced torus represents the scheme-theoretic centre of the product.

The proof uses the universal property on test points. `exists_lift` inverts the product equivalence on points to combine homomorphisms to the factors and uses `homOfPoints` to construct the resulting map. Reindexing by a positive finite ordinal permits induction starting with a singleton. Each induction step uses `IsInducedTorus.prod` and the binary product equivalence on points to construct an induced torus with the specified projections. Composing with the individual centre maps and lifting gives the centre map to the ambient group. `center_represented` identifies its range and proves monicity. The closed immersion follows from `IsInducedTorus.center_of_represented`.

`induced_center_baseChange` allows the centre maps and product projections to be given over the original scheme before taking a field fibre. Both the product property and the representation of centres persist by base change, using `center_baseChange` for the all-test centre functor.
