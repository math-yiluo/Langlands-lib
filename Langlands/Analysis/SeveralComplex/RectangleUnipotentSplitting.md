# Splitting products of two unipotents across a rectangle

`exists_unipotent_split_near_rectangle_face` factors the product
`(1 + U (f p)) * (1 + V (g p))` near a vertical segment with a compact set of
complex parameters. The continuous complex linear maps `U` and `V` take values
in a normed algebra and each image consists of square-zero elements. The
factors are analytic and invertible on open neighborhoods of the closed
left and right half-strips. Their overlap lies in the prescribed open set.

The proof applies `exists_analytic_approximation_on_rectangle_finiteDimensional`
to the two coefficient functions on a smaller closed rectangle. The approximate
product extends in the rectangular coordinate along with its inverse, the
product of the two opposite unipotents in reverse order. A product neighborhood
of the compact set of coefficient values makes the normalized transition
uniformly close to the identity. After shrinking the parameter neighborhood,
`exists_rectangle_mul_split_of_small_bound` factors the normalized transition.
Multiplying the left factor by the approximate product recovers the original
transition.

The factorization supplies the matrix step in the gluing of generators across
a face in Cartan's proof of Theorem A on compact cubes. See [Cartan's Séminaire
1951–1952, exposé 19, §§2–3](https://numdam.org/item/SHC_1951-1952__4__A19_0/).
