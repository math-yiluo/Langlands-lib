# Restricted tensors on translated rational orbits

For a positive split coordinate $t$, `kpSectionScalar` is the local component of the positive scalar section of determinant norm $t$. The linear slice evaluates a local test after left translation by this scalar. The cover slice uses its canonical $n$th power lift. Both translations are trivial at every finite place.

## Linear and cover products

Select a finite set of finite places and all the infinite places. At a rational matrix $x$, conjugate by an adele $a$, using its norm-one component to parametrize the quotient orbit. For linear factors which are the usual unit tests outside the selected set, `kpSection_linear_slice_product` evaluates the full linear tensor on the orbit at split coordinate $t$. It gives the product of the selected local slices on the corresponding conjugates, multiplied by the indicator of integrality of $a^{-1}xa$ at all remaining places. Indeed the split scalar of $a$ cancels under conjugation, so one can evaluate the translated restricted product directly and apply `kpTraceTailProduct_eq`.

`kpSection_cover_slice_eval` computes a cover tensor with genuine local factors for the inverse character at split coordinate $t^n$ above the class of a norm-one lift. Choose a restricted family lifting the scalar section at $t$. Its adelic image raised to the $n$th power belongs to the lifted split centre and has determinant norm $t^n$. Multiplying by it gives the desired split coordinates. In each local factor this power is independent of the lift since the kernel is killed by $n$.

Suppose $x^n$ is regular semisimple. Fix a restricted family representing its rational lift and assume `kpTraceTailAgreement` for this family and the selected set. With the standard cover units off that set, `kpSection_cover_slice_product` evaluates the projected cover orbit as the product of the selected local cover slices times the **same** linear integrality indicator. Its proof represents the conjugator by a restricted family and applies the preceding calculation to the conjugated lift, which has determinant norm one. The complementary product follows from tail agreement and the finite-place identities. The selected terms are the local cover orbit functions on the root centralizer quotients.

These identities derive from the split coordinates and the restricted orbit and tail formulas in `KPTraceRestrictedOrbit` and `KPTraceTailProduct`.
