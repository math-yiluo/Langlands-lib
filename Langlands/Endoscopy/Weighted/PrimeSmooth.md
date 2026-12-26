# Smoothness of Arthur's functions `d'_Q`

The module `Langlands.Endoscopy.Weighted.PrimeSmooth` proves Arthur's Lemma 6.1
(*The trace formula in invariant form*, Ann. of Math. 114 (1981), §6). Let `φ` be a smooth
function on `i𝔞_M^*` and `Q` a face. Then the function
`c'_Q = dPrime R a (fun _ => φ) Q`, defined by its formula off finitely many hyperplanes,
extends smoothly. Precisely, `dPrime_smooth` gives a smooth function that agrees with `c'_Q` on
`primeRegular R a Q`. `tendsto_dPrime` states the same for `d'_Q` of a `(G, M)`-family `d`.

## The proof

The proof avoids Arthur's skewed projections. It goes by induction on the number `n` of simple
roots of a chamber (`dPrime_smooth_chamber`). A face `Q` is a chamber of its own space
(`FaceReduction`), so faces reduce to chambers.

Let `P` be a chamber with simple roots `Δ`, and let `x_α = iΛ(α)`. For a proper face `Q ⊊ P`, the
chamber `Q` of `𝔞_Q` has `n − |faceIndices a P Q| < n` simple roots (`card_simpleRoots_face`,
`faceIndices_nonempty`). The induction hypothesis therefore gives smooth functions `g_Q` equal to
`c'_Q`. Put

`N = vol(Δ) (φ − ∑_{Q ⊊ P} chamberCoeff_Q · g_Q)`.

This is smooth. By the inversion formula (`exists_dPrime_inversion`, `theta_mul_inv_theta_inter`),
`N = (∏_{α ∈ Δ} x_α) c'_P` on a dense open set.

`N` vanishes on the hyperplane `x_γ = 0` of each simple root `γ`. To see this, let `Q₁` be the
wall face of `γ` and `b` its space. Apply the inversion formula to the chamber `Q₁` of `b` and
the function `φ ∘ extendParam b a`. By `theta_wall_mul_inv` and `dPrime_faceSpace`, its terms
are the terms of `N` attached to faces `Q ⊆ Q₁`. The other terms of `N` contain the factor
`x_γ`. This gives `N ∘ extendParam b a = 0` on a dense open subset of `b^*`, hence everywhere.
Every parameter with `x_γ = 0` is extended from `b` (`extendParam_restrictParam_of_wall`).

The forms `x_α` are pairwise independent (`exists_separating_param`). So
`GMFamily.smooth_factor_hyperplanes` writes `N = (∏ x_α) u` with `u` smooth. Then `u = c'_P` on a
dense open set, and on all of `primeRegular R a P` by continuity (`continuousOn_dPrime_const`,
`Set.EqOn.of_subset_closure`).

## Sources

J. Arthur, *The trace formula in invariant form*, Ann. of Math. (2) 114 (1981), 1–74, §6: the
inductive definition (6.2) of `c'_Q`, its closed form (6.3) and Lemma 6.1, p. 33 (literature id
`arthur-1981-trace-formula-invariant-form`). Arthur states the lemma for the chamber `P`;
`dPrime_smooth` covers every face `Q`, which is the chamber case applied in the space
`faceSpace R a Q`.
