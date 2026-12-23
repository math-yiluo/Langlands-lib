# The invariant term attached to an ambient label

In Arthur, *A stable trace formula II*, §1, pp. 11–13, formula (1.4) sums over rational semisimple classes in the quotient and then over unipotent labels in a local component orbit. `InvariantTerm A e` records choices at one rational lift $s$. It includes a model of the global descendant, a compatible local slice through the diagonal of $s$, the descendant basis and coefficient families, and the ordinary germ transport and basis hypotheses. The condition `onSlice` fixes only the semisimple class of the given label $e$.

`fibre` takes the rational conjugacy class of the image of $s$, retaining the component. The localization equality follows from `ordinary_quotientClass` on the slice and functoriality of the rational diagonal. `orbit` applies the inverse of the ordinary Jordan correspondence to $e$. The chosen `coordinate` represents this orbit. Applying the forward correspondence back to it proves `jordan`, which identifies its transported form with the ambient basis form.

`value` uses the descendant elliptic coefficient on the resulting orbit and divides by the order of the rational component group in the quotient. By `ordinary_eq_iff`, any other coordinate yielding the same ambient form belongs to the same orbit. Consequently `value_eq` allows that coordinate in the sum. When the full centralizer in the quotient is connected, `value_of_connected` uses the diagonal equality and the connected specialization of `normalizedRationalOrbit` to recover a single coefficient as in (1.6).

The definition does not include the outer level indicator. It supplies the inner expression given a lift, compatible models and the local Jordan hypotheses. No equality with the ambient coefficient is part of the data.
