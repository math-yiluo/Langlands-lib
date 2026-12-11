# Minor weights of non-decreasing weight vectors

Module: `Langlands.Representation.Archimedean.LowestKTypeWeights`, namespace
`Langlands.Archimedean.LowestKType`.

`minorWeight c e i = e + ∑_{j : n - (j + 1) ≤ i} c_j` (from `ComplexMinorProduct`), for
`c : Fin n → ℕ` and `e : ℤ`. `rightWt c e p = e + ∑_{j ≥ p} c_j` (module `LowestKTypeVector`).

## Results

* `minorWeight_succ`: `minorWeight c e (i + 1) = minorWeight c e i + c_{n - (i + 2)}`.
* `minorWeight_zero_of`: if `c_{n - 1} = 0`, then `minorWeight c e 0 = e`.
* `exists_minorWeight`: every non-decreasing `w : Fin n → ℤ` equals `minorWeight c e` for some
  `c` and `e`. Take `e = w 0`, `c_{n - 1} = 0` and `c_j = w (n - 1 - j) - w (n - 2 - j) ≥ 0` for
  `j + 1 < n`. The equality follows by induction on the index from `minorWeight_succ` and
  `minorWeight_zero_of`.
* `rightWt_eq_minorWeight_rev`: `rightWt c e p = minorWeight c e (rev p)`, with
  `rev p = n - 1 - p`. The two index sets `{j : p ≤ j}` and `{j : n - (j + 1) ≤ n - 1 - p}`
  coincide.
* `ofFn_comp_revPerm`: `List.ofFn (f ∘ rev) = (List.ofFn f).reverse`.

## Provenance

Derived bookkeeping. With `rightWt_eq_minorWeight_rev`, the highest weight of the lowest
`U(n)`-type vector is the decreasing rearrangement of the weights of the characters, as in the
parametrization of `U(n)`-types by decreasing integer sequences in D. A. Vogan, Jr., *The
unitary dual of GL(n) over an archimedean field*, Invent. Math. 83 (1986), 449–505, (5.4),
p. 459.
