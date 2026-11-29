# Quantitative representatives of regular Cartan conjugators

Fix a regular Cartan and a compact set in a finite-dimensional semisimple algebra over a characteristic-zero nonarchimedean local field. For a regular parameter `y` in the Cartan and a conjugate, both in that compact set, `cartanConjugatorHeight` finds a unit realizing the same conjugation with size bounded by a constant times a fixed power of `max 1 ‖η(y)‖⁻¹`. Size is the largest entry norm of the left regular matrix and its inverse in a fixed basis. The coefficient uses a compatible local field norm. The bound depends on the Cartan, basis and compact set.

One finite Galois extension and one split matrix product chart work for the whole Cartan. The chart coordinates of the compact set are bounded because they are continuous linear functions. The scalar extension and chart preserve the distinguished adjoint coefficient, and the extension norm agrees on the base field. The split product conjugator estimate therefore bounds the entries of a new representing unit and its inverse in this chart. Linear comparison of chart entries with left regular matrix entries bounds its size in the scalar extension. Quantitative descent of unit intertwiners returns a unit over the original field, giving the asserted power bound.

This is a Lie algebra representative estimate of the kind used in the compact-truncation method of Harish-Chandra, *Harmonic Analysis on Reductive p-adic Groups*, Part VIII §2, Theorem 18.

`CartanConjugatorHeightProperty` gives the underlying proposition before the additional typeclass hypotheses of `CartanConjugatorHeightStatement` are imposed.
