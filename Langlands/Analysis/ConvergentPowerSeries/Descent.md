# Polynomial ideals in convergent and formal power series

Let `J` be an ideal of `MvPolynomial σ ℂ`, `O` the ring of convergent power series and `ℂ⟦X⟧` the
ring of formal power series.

## Main results

- `flat_mvPowerSeries`: `ℂ⟦X⟧` is flat over the polynomial ring. It is the adic completion of the
  polynomial ring at the ideal of the variables (`MvPowerSeries.toAdicCompletionAlgEquiv`), and
  adic completions of Noetherian rings are flat.
- `map_inf_eq_of_flat`, `mem_map_of_mul_mem_map_of_flat`: for a flat extension, extending ideals
  commutes with finite intersections and with the colon by an element outside a prime ideal.
- `mem_map_polynomialToConvergent_of_coe_mem` (descent): a convergent series that lies in
  `J ℂ⟦X⟧` lies in `J O`. It agrees with an element of `J O` up to any order
  (`exists_mem_coeff_eq_of_mem_map`), so it lies in `J O + 𝔪^k` for every `k`. Krull's
  intersection theorem in the Noetherian local ring `O` (`Noetherian`) then gives membership.
- `mem_map_of_mul_mem_map`, `mem_map_inf`: the two flatness properties for the extension of
  polynomial ideals to `O`, obtained by descent.
