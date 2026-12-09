# Evaluation of ordered induction in stages

`orderedNestedToFlat` maps the outer induction of the actual inner product
representations to the product on the ordered flat labels. The coefficient
map is the inverse of `glRefinementLinearEquiv`. In each inner block it uses
the rank transports prescribed by the ordered refinement.

`orderedNestedToFlat_eval` evaluates the flattened section at a left Levi
translate of a group element. It first evaluates the outer section at the
group element, then applies the inner evaluations at the entries of the
Levi element. The factor from normalized induction is the outer half-modulus.
The proof applies the pure-tensor formula for the inner sections and the
inverse evaluation formula for ordered refinement.

`orderedNestedToFlat_productFunctional_eval` takes the product of the
inducing forms in this identity. On flat pure tensors the form transport
sends the product over the flat labels to the iterated product over the
inner labels. The tensor universal property gives the formula for arbitrary
coefficients. The use of ordered induction in stages in local-coefficient
factorization is in Shahidi, *On certain L-functions*, Amer. J. Math. 103
(1981), pp. 338–340.
