# Stable coordinates from imaginary trace data

This is a criterion for the stable form of compact type control in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4, pp. 461–462. The passage to the stable quotient follows IV.2.3, p. 447. The use of imaginary evaluations comes from the entire parameter description in IV.1.4, p. 433.

For a `Target` $B$ with test space $E$ and stable quotient $E/N$, `StableTwists` takes an ordinary `TraceModel` on $E$. In the auxiliary application the tests already satisfy the central character condition. The spectral labels are orbits of a group $H$ on a set $V$. Each index $j$ specifies a label $\nu_j$, a twist dimension, and linear functionals on tests at every imaginary parameter in that dimension. Assume the following.

* Their common kernel, over all indices and imaginary twists, is exactly $N$.
* For each index the evaluations on tests agree on imaginary twists with an `Expansion` in ordinary coordinates at $\nu_j$. The same finite linear combination with entire changes of parameter works for all twists and all tests for that index.

`StableTwistCoordinatesStatement` asserts that there is a unique linear coordinate map on the quotient, evaluated at all pairs of indices and complex parameters, which is entire in the parameter on each class and has the prescribed imaginary values (`Realizes`). Every such map has the same expansion property on representatives. It is `Compatible`, meaning that it is injective and its value on the class of a test at $(j,z)$ vanishes if all ordinary coordinates of the test at type $\nu_j$ vanish. This gives `StableTwists.model`, a stable model in the sense of `FiniteTypeTransfer`.

For each finite bound on left and right compact types there is a finite set of spectral types outside which all imaginary evaluations vanish on every test satisfying that bound. Conversely, for each finite set of spectral types there is a finite bound on compact types such that every test with this imaginary support has a representative of its **class** satisfying the bound.

Indeed the expansion gives entire functions. Uniqueness from the imaginary locus extends linearity and vanishing on $N$, and gives uniqueness on the quotient. The kernel assumption gives injectivity. The type restriction of the expansion gives compatibility, so the compact comparison for stable models applies. Imaginary vanishing at a given index is equivalent to vanishing at every complex twist there. This criterion takes the kernel characterization and the ordinary trace model as inputs. It does not assert a stable Paley–Wiener homeomorphism.
