# The root condition in the prescribed Kostant coordinates

`Langlands.Ngo.KostantCameralRootStatement` concerns the evaluation supplied
with a pinned Kostant orbit over the integers of a local field. Assume good
characteristic for its based datum. Then this evaluation satisfies
`Cameral.Evaluation.IsRoot`. On every test and in every auxiliary torsor
inducing the outer torsor, evaluation into cameral families is injective
and has image exactly the families satisfying the root conditions.

It also satisfies `Cameral.Evaluation.Regular`. Evaluation in a chosen
frame over a regular semisimple parameter is bijective, and there is a
unique identification with each corresponding cameral torus compatible
with evaluation on all tests.

This is an internal application of the twisted cameral description of the
regular centralizer in Ngô §§2.4–2.5. The orbit specifies its evaluation
by normalization on split affine tests. The conclusion allows the use of
endoscopic transfer in those coordinates on the integral disc as well as
on its generic fibre, as needed in §8.5.8.
