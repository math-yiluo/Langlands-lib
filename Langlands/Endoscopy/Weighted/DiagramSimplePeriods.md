# Generators for periods of the simply connected torus

This is a lattice calculation for comparing the logarithmic cups in the normalization problem of Mœglin–Waldspurger I.6.3 (13), p. 164.

Fix a base of the flipped root datum. `AbsoluteTorus.simpleProduct` multiplies the simple coroots with the specified scalar arguments. `Weights` supplies a character for each simple coroot, evaluating to its argument there and trivially on every other simple coroot. The characters recover each coordinate of `simpleProduct`, proving its injectivity under this hypothesis.

For surjectivity, `eval_mem` uses the integral span of the base. The range of `simpleProduct` contains each simple coroot value and is closed under multiplication and integer powers. It therefore contains the evaluation of any element of the coroot lattice. Generation by all coroots in the cover data now gives `Cover.simple_surjective`.

For a scalar map between absolute tori, `ScalarMap.periods` uses the cover on the source and the characters on the target. A degree-zero period can be written as a simple product. Its image is the simple product of the scalar images. Injectivity on the target forces every scalar image to be one. Writing each argument as a scalar period proves generation in the kernel itself. `period_ext` consequently reduces equality of homomorphisms on that kernel to the simple period coroots.
