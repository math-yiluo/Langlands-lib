# Epimorphisms induced on analytic module cohomology

`ComplexAnalyticCohomologyEpiStatement` gives an epimorphism in degree \(q\) from vanishing of degree \(q+1\) cohomology of the kernel and degree \(q\) cohomology of the cokernel. This is a consequence of the two short exact sequences associated to a morphism in an abelian category.

The proof maps both sequences to sheaves of complex vector spaces using the exact functor `complexAnalyticModuleToComplexSheaf`. The long exact sequences in right-derived global sections give epimorphisms on cohomology onto and out of the image. Their composite is the map on analytic module cohomology.
