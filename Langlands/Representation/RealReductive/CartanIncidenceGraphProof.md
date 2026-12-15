# Differentiating the incidence equations

`cartanIncidenceGraph` pulls back three polynomial systems along linear projections. The first uses the group matrix and its adjoint, the second the adjoint and both flag matrices, and the third the upper matrix and the arguments. The gallery graph supplies the local argument function. Substituting compatible data into all three systems gives the local vanishing assertion.

Differentiate the product by the chain rule. The first system gives a real Lie algebra element $X$ and determines the adjoint variation. After substitution in the second system, `cartanFlagDifferential` solves for the lower and upper variations. In the third, `cartanGalleryGraph` gives the parameter variation and its positive determinant identity. If the group matrix variation is zero, multiplication by the inverse group matrix gives $X=0$. Both flag variations and the adjoint variation then vanish, and the gallery equations force zero argument variation as well.
