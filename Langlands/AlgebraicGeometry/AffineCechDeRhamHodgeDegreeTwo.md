# The overlap form of a degree-two class in the first Hodge step

Let \(f\colon X\to\operatorname{Spec}R\) be a morphism with a supplied affine
open cover \(U\). A cochain of total degree two is a triple \((a,b,c)\) of a
function two-cochain, a one-form one-cochain and a two-form zero-cochain.

`positiveFormCocyclesTwo f U` is the submodule of the degree-two cocycles
`cocyclesTwo f U` whose function component \(a\) vanishes, and
`mem_positiveFormCocyclesTwo_iff` unfolds this condition. The cocycle
equation \(\partial b+da=0\) shows that the overlap one-form \(b\) of such a
cocycle is Čech-closed (`cechD_overlapForms_of_fst_zero`). The linear map
`overlapFormCocycle f U` sends a cocycle of positive form degree to its
overlap one-form, an element of the kernel of the Čech differential on
one-cochains of one-forms.

For the remaining statements suppose that \(f\) is smooth and separated, that
the cover is finite, and that the first de Rham cohomology on the cover
surjects onto its space of first function Čech classes. Given a function
one-cocycle \(a\), lift its class to a de Rham class represented by
\((a',b')\). The difference \(a'-a\) is a function boundary \(\partial t\).
Since \(\partial b'=da'\), the Čech differential of \(b'-dt\) is \(da\)
(`exists_form_primitive_of_toStructureH1_surjective`).

If two cocycles with zero function component represent the same class, their
difference is \(D_1(a,b)\) with \(\partial a=0\). Its overlap one-form is
\(\partial b-da\). The first calculation makes this difference a Čech
boundary, giving `exists_form_boundary_of_eq_degreeTwo_class`. Thus the
overlap form of a representative of positive form degree determines a
well-defined Čech class of one-forms.
