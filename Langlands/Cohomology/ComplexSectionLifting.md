# Lifting to finite rows of analytic sections

The functor `analyticModuleToComplexSheaf` uses the inclusion of the
constant functions to regard an analytic module as a sheaf of complex
vector spaces. Its exactness follows by detecting exactness on the
underlying abelian sheaves.

`exists_freeToOver_coefficients_of_vanishesNear` applies the long exact
sequence's degree-one obstruction to the epimorphism defined by a
generating row. The open slice is identified with the open subspace to
apply vanishing near the subset. A lift to the free sheaf gives the
coefficients by evaluation at the smaller open.
[Cartan, exposé 19, §§2–3](https://numdam.org/item/SHC_1951-1952__4__A19_0/)
