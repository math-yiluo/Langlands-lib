# The central double twist: the counit and comultiplication are algebra maps

The module `Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwistBialgebra` proves the
proposition `Langlands.RingTheory.GroupAlgebraComodule.DoubleTwistBialgebraStatement` from
`Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwist`. The theorem

```lean
theorem doubleTwistBialgebra : DoubleTwistBialgebraStatement.{u, v, w, x}
```

keeps the four universes (`u` for `R`, `v` for `M`, `w` for `H`, `x` for `E`) arbitrary. For
every commutative ring \(R\), additive commutative group
\(M\), commutative \(R\)-Hopf algebra \(H\), finite group \(E\) with decidable equality,
bialgebra homomorphism \(r : H \to R[M]\) with `IsCentral r` and twisting data
`D : DoubleTwistDatum R M E`, it proves the four fields of `IsDoubleTwistBialgebra r D`.

- `counit_one` proves \(\varepsilon(1) = 1\).
- `counit_mul` proves \(\varepsilon(F \star G) = \varepsilon(F)\,\varepsilon(G)\).
- `comul_one` proves \(\Delta(1) = 1 = 1 \otimes 1\).
- `comul_mul` proves \(\Delta(F \star G) = \Delta(F)\,\Delta(G)\), with the product on the
  right taken in `DoubleTwist r D ⊗[R] DoubleTwist r D`.

Here \(H_m\) is the weight submodule of weight \(m\) for the coaction
\(\zeta = (r \otimes \mathrm{id}) \circ \Delta_H\) (`weightSubmodule (coaction r).toLinearMap m`),
\(x_m\) the component of weight \(m\), \(\iota_e\) the inclusion of the fibre over \(e\)
(`ofFibre r D e`), \(\star\) the product of `DoubleTwist r D`, fibrewise
\((F \star G)(e) = \sum_{a,b} \tau_e(a, b)\,F(e)_a G(e)_b\), and
\(\varepsilon(F) = \varepsilon_H(F(1))\) and
\(\Delta F = \sum_{e_1, e_2} \sum_m \sigma_m(e_1, e_2)\,(\iota_{e_1} \otimes \iota_{e_2})
\Delta_H(F(e_1 e_2)_m)\) the counit and comultiplication of
`Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwist`.

## Source

The argument is the special case of the proof of Theorem 3.14 of M. H. Weissman,
*Split metaplectic groups and their L-groups*, J. reine angew. Math. 696 (2014), 89–141
(statement p. 109, proof of the bialgebra part p. 110), registered as
`weissman-2014-split-metaplectic-groups`. Weissman verifies that the twisted comultiplication
is an algebra homomorphism (his identity (3.1), p. 110) using the compatibility conditions
(Com1) and (Com2) of Definition 3.12 (p. 109), and then checks the compatibility of the unit
with the comultiplication and of the counit with the multiplication (p. 110). In the special
case of `Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwist`, the twists depend on central
weights and factor through the finite group \(E\). Preservation of weights by \(\Delta_H\) in
both tensor factors plays the role of (Com1), and the field `DoubleTwistDatum.compat`
specializes (Com2).

## Two consequences of the axioms of the datum

- `DoubleTwistDatum.τ_zero_zero`: \(\tau_e(0, 0) = 1\), the field `zero_left` of the
  normalized cocycle \(\tau_e\) (`isSymmetricCocycle_τ`) at \(0\), transported to the units by
  `Units.ext`.
- `GroupAlgebraDoubleTwist` supplies `DoubleTwistDatum.σ_zero`, giving \(\sigma_0(e_1, e_2) = 1\). The field `compat` at \(a = b = 0\)
  reads \(\sigma_0\,\tau_{e_1 e_2}(0,0) = \sigma_0\,\sigma_0\,\tau_{e_1}(0,0)\,\tau_{e_2}(0,0)\).
  By `τ_zero_zero` this is \(\sigma_0 = \sigma_0^2\) in the group \(R^\times\), and
  cancellation (`mul_left_cancel`) gives \(\sigma_0 = 1\).

## The counit

- `doubleTwistCounit_one`: \(\varepsilon(1) = \varepsilon_H(1) = 1\) by `evalFibre_one` and
  `Bialgebra.counit_one`.
- `doubleTwistCounit_mul`: by `evalFibre_mul`, the value of \(F \star G\) at \(1\) is the
  twisted product of \(F(1)\) and \(G(1)\) for the cocycle \(\tau_1\). The field `τ_one`
  (\(\tau_1 = 1\)) turns this cocycle into the constant function \(1\), and
  `twistMul_one_cocycle` (applied to the comodule `isComodule_coaction r`) identifies the
  twisted product with the product of \(H\). `Bialgebra.counit_mul` concludes.

## The comultiplication

- `map_weightProj_comul`: if \(r\) is central and \(x \in H_a\), then
  \((P_a \otimes P_a)(\Delta_H x) = \Delta_H x\), where \(P_a\) is `weightProj` of weight
  \(a\). The map \(P_a \otimes P_a\) is \((P_a \otimes \mathrm{id}) \circ (\mathrm{id} \otimes
  P_a)\) (`LinearMap.rTensor_comp_lTensor`), and `lTensor_weightProj_comul` (which uses
  centrality) and `rTensor_weightProj_comul` show that each factor fixes \(\Delta_H x\).
- `map_ofFibre_mul_map_ofFibre_of_ne`: for \(t, s \in H \otimes H\), the product
  \((\iota_{e_1} \otimes \iota_{e_2})(t) \cdot (\iota_{e_1'} \otimes \iota_{e_2'})(s)\) vanishes
  if \(e_1 \ne e_1'\) or \(e_2 \ne e_2'\). By induction on \(t\) and \(s\) it suffices to treat
  pure tensors, where `Algebra.TensorProduct.tmul_mul_tmul` and `ofFibre_mul_ofFibre_of_ne`
  make one tensor factor zero.
- `map_ofFibre_mul_map_ofFibre_of_weight`: if \((P_a \otimes P_a)(t) = t\) and
  \((P_b \otimes P_b)(s) = s\), then
  \((\iota_{e_1} \otimes \iota_{e_2})(t) \cdot (\iota_{e_1} \otimes \iota_{e_2})(s) =
  \tau_{e_1}(a, b)\,\tau_{e_2}(a, b)\,(\iota_{e_1} \otimes \iota_{e_2})(t s)\). The proof
  replaces \(t\) and \(s\) by \((P_a \otimes P_a)(t)\) and \((P_b \otimes P_b)(s)\) and proves
  the resulting identity for all \(t, s\) by induction on both. On pure tensors
  \(p \otimes q\) and \(p' \otimes q'\), `ofFibre_mul_ofFibre_same` and `twistMul_of_mem`
  (with `weightProj_mem`: \(P_a p, P_a q \in H_a\) and \(P_b p', P_b q' \in H_b\)) give
  \(\iota_{e_1}(P_a p) \star \iota_{e_1}(P_b p') =
  \tau_{e_1}(a, b)\,\iota_{e_1}(P_a p \cdot P_b p')\), and likewise over \(e_2\). The proof
  collects the scalars with `TensorProduct.smul_tmul'`, `TensorProduct.tmul_smul` and
  `smul_smul`.
- `doubleTwistComul_one`: \(1\) has weight \(0\) (`one_mem_weightSubmodule`), so
  `weightScale_of_mem` and `σ_zero` show that the weight scaling by \(\sigma(e_1, e_2)\) fixes
  \(1\) for all \(e_1, e_2\). With `Bialgebra.comul_one` (\(\Delta_H 1 = 1 \otimes 1\)) the
  definition gives \(\Delta(1) = \sum_{e_1, e_2} \iota_{e_1}(1) \otimes \iota_{e_2}(1)\), and
  `one_eq_sum_ofFibre` with bilinearity of \(\otimes\) shows that
  \(1 \otimes 1 = \bigl(\sum_{e_1} \iota_{e_1}(1)\bigr) \otimes
  \bigl(\sum_{e_2} \iota_{e_2}(1)\bigr)\) is the same sum.
- `doubleTwistComul_ofFibre_mul_ofFibre_of_mem`: for central \(r\), \(x \in H_a\) and
  \(y \in H_b\),
  \(\Delta(\iota_e x \star \iota_{e'} y) = \Delta(\iota_e x)\,\Delta(\iota_{e'} y)\).
  `doubleTwistComul_ofFibre_of_mem` writes the right side as the double sum over
  \(e_1, e_1'\) of
  \(\sigma_a(e_1, e_1^{-1} e)\,\sigma_b(e_1', e_1'^{-1} e')\,
  (\iota_{e_1} \otimes \iota_{e_1^{-1} e})(\Delta_H x) \cdot
  (\iota_{e_1'} \otimes \iota_{e_1'^{-1} e'})(\Delta_H y)\)
  (`Finset.sum_mul_sum`, `smul_mul_smul_comm`).
  - If \(e \ne e'\), the left side is \(\Delta(0) = 0\) by `ofFibre_mul_ofFibre_of_ne`, and every
    summand on the right vanishes by `map_ofFibre_mul_map_ofFibre_of_ne`: either
    \(e_1 \ne e_1'\), or \(e_1 = e_1'\) and then \(e_1^{-1} e \ne e_1^{-1} e'\).
  - If \(e = e'\), the left side is \(\tau_e(a, b)\,\Delta(\iota_e(x y))\) by
    `ofFibre_mul_ofFibre_same` and `twistMul_of_mem`, and \(x y \in H_{a+b}\)
    (`mul_mem_weightSubmodule`), so `doubleTwistComul_ofFibre_of_mem` expands it as
    \(\sum_{e_1} \tau_e(a, b)\,\sigma_{a+b}(e_1, e_1^{-1} e)\,
    (\iota_{e_1} \otimes \iota_{e_1^{-1} e})(\Delta_H(x y))\). On the right, for fixed \(e_1\)
    only \(e_1' = e_1\) survives (`Finset.sum_eq_single` and
    `map_ofFibre_mul_map_ofFibre_of_ne`). On that fibre pair, `map_weightProj_comul` for \(x\)
    and \(y\) and `map_ofFibre_mul_map_ofFibre_of_weight` give the scalar
    \(\sigma_a(e_1, e_2)\,\sigma_b(e_1, e_2)\,\tau_{e_1}(a, b)\,\tau_{e_2}(a, b)\) with
    \(e_2 = e_1^{-1} e\) times \((\iota_{e_1} \otimes \iota_{e_2})(\Delta_H x\,\Delta_H y)\), and
    \(\Delta_H x\,\Delta_H y = \Delta_H(x y)\) (`Bialgebra.comul_mul`). The scalars agree by
    `compat a b e₁ (e₁⁻¹ * e)`, since \(e_1 e_2 = e\) (`mul_inv_cancel_left`):
    \(\sigma_{a+b}(e_1, e_2)\,\tau_e(a, b) =
    \sigma_a(e_1, e_2)\,\sigma_b(e_1, e_2)\,\tau_{e_1}(a, b)\,\tau_{e_2}(a, b)\), read in \(R\)
    through `Units.val_mul` and rearranged by `ring`.
- `doubleTwistComul_ofFibre_mul_ofFibre`: the same identity for arbitrary \(x, y \in H\). Both
  sides are additive in \(x\) and in \(y\), so `induction_on_weights` (every element is a sum of
  homogeneous ones) reduces it to the previous lemma.
- `doubleTwistComul_mul`: the identity for arbitrary \(F, G\). By `sum_ofFibre_evalFibre`,
  \(F = \sum_e \iota_e(F(e))\) and \(G = \sum_{e'} \iota_{e'}(G(e'))\). Both sides expand over
  \(e, e'\) (`Finset.sum_mul_sum`, `map_sum`) and agree termwise by the previous lemma.

## The statement

`doubleTwistBialgebra` introduces the data and the centrality hypothesis and assembles
`IsDoubleTwistBialgebra r D` from `doubleTwistCounit_one`, `doubleTwistCounit_mul`,
`doubleTwistComul_one` and `doubleTwistComul_mul`. The proof uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.
