# Extending the common scalar algebra to a local field

In the product comparison of Clozel (1990), §6.1, pp. 282–285, each place of the totally real field uses the same cyclic scalar extension after base change to the corresponding completion. This module constructs the extended scalar algebra for any such local field with inertia-fixed evaluations.

`exists_component_evaluation` uses the coordinate idempotents of a finite product. Their sum is one, so a field-valued evaluation is nonzero on at least one of them. Multiplying by this idempotent shows that the evaluation kills the kernel of the corresponding projection. This also proves `InertiaFixed.pi` by factoring each geometric evaluation.

The singleton product of the original extension has inertia-fixed evaluations by transport from the extension field. Tensoring with the local field preserves this property, and `cyclicAlgebraBaseChange` gives cyclicity of the tensor product of the same degree. In particular it is reduced. `relativeScalars` and `relativeTensor` apply the field factorization to it. `relativeGenerator` transports the tensor automorphism to those coordinates. The transport preserves cyclicity and acts on pure tensors by the original Frobenius generator on the right.
