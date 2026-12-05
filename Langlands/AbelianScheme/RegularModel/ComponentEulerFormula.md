# The Euler characteristic of a sum of curve components

The component-wise Euler identity in the Stacks Project, *Semistable
Reduction*, Lemmas 11.1–11.2, follows from the change when a component
is adjoined. Suppose a divisor with coefficient vector `n` has Euler
characteristic `χ(n)`. Adjoining component `i` adds its Euler
characteristic `bᵢ` and subtracts `Σⱼ nⱼ aⱼᵢ`, where `a` is the
symmetric intersection matrix.

The proof inducts on the sum of the coefficients. The double
intersection sum changes by twice `Σⱼ nⱼ aⱼᵢ` and the diagonal term
`aᵢᵢ`. Thus the doubled Euler characteristic is the weighted sum of
`2bᵢ + aᵢᵢ` minus the double intersection sum. The identity applies
to all nonnegative coefficient vectors bounded by the chosen total
divisor.
