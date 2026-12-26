# Arthur's inversion of the functions `d'_Q`

The module `Langlands.Endoscopy.Weighted.PrimeInversion` proves `exists_dPrime_inversion`. Let
`P` be a chamber of a Levi space and `φ` a smooth function on the parameter space. Off finitely
many hyperplanes and where `θ_P` does not vanish,

`φ(Λ) = ∑_{Q ∈ 𝓕(M), Q ⊆ P} θ_P(Λ) θ_P^Q(Λ)⁻¹ c'_Q(Λ)`,

where `θ_P^Q = theta a (P ∩ leviRoots R Q)` and `c'_Q = dPrime R a (fun _ => φ) Q`. This is
Arthur's relation (6.2) (Arthur, *The trace formula in invariant form*, 1981, §6) for the
chamber `P`.

The proof applies `GMFamily.splittingFormula` (Arthur 2005, Lemma 17.4) to the family that is
`θ_P` on `P` and `0` on the other chambers (`isFamily_chamberTheta`). This is a family because
`θ_P` vanishes on the wall of each simple root (`theta_eq_zero_of_mem`), and it is smooth by
`contDiff_theta`. The second family is the one constant on chambers with value `φ`.
`cQM_eq_sum_chambers` evaluates the coefficients `c_M^Q` of the first family. `dPrime_paramProj`
removes the projection of the parameter to `𝔞_Q` in the splitting formula.

## Sources

- J. Arthur, *The trace formula in invariant form*, Ann. of Math. (2) 114 (1981), 1–74, §6,
  (6.2), p. 33. For `Q = P`, (6.2) reads `c_P θ_P⁻¹ = ∑_{R ⊃ P} c'_R (θ_P^R)⁻¹`; multiplying by
  `θ_P` gives the formula above. Arthur's parabolics `R ⊃ P` are the faces `Q ⊆ P` here.
- J. Arthur, *An introduction to the trace formula*, §17, Lemma 17.4, printed pp. 97–98, in
  *Harmonic Analysis, the Trace Formula, and Shimura Varieties*, Clay Math. Proc. 4, AMS (2005).
