# Cochains on a permutation module trivialized on a cyclic kernel

The module `Langlands.Endoscopy.Weighted.ArithmeticTorusCochain` contains the pure
group-cohomology algebra behind the explicit computation of the local torus class
at an arithmetic Frobenius. Nothing here mentions fields. Fields and Galois groups
enter only when the results are applied.

## Setting

- `H` and `G` are groups, and `ρ : H →* G` is surjective.
- `χ : H →* Multiplicative (ZMod n)` is a cyclic character with `n ≠ 0`, and `ρ`
  is injective on `ker χ`.
- `ρV` is a representation of `H` on an `R`-module `V`.
- `a' : G → G → V` is a function whose inflation `(h₁, h₂) ↦ a' (ρ h₁) (ρ h₂)` is
  an inhomogeneous `2`-cocycle of `H` with values in `V`.
- `π₀ : V`, and `β : H → V` satisfies
  `a' (ρ h₁) (ρ h₂) - carry(χ h₁, χ h₂) • π₀ = ρV h₁ (β h₂) - β (h₁ h₂) + β h₁`.

Here `carry(a, b) = (a.val + b.val) / n` is `cyclicCarry` from
`Langlands.ClassFieldTheory.Local.CyclicClass`, the cocycle defining the cyclic
algebra class of `π₀`. In the application, `G` is the Galois group of a finite
Galois splitting field `E/F` of degree `n`, and `H` is the Galois group of the
compositum `L` of `E` with the unramified extension of degree `n`. The character
`χ` is the cyclic coordinate of the unramified part, `V = Lˣ`, `a'` is a
fundamental cocycle of `E/F`, and `π₀` is a uniformizer of `F`.

## Construction

- `shifted ρ a' β h r = a' (ρ h) ((ρ h)⁻¹ r) - β h`. This is the cochain of the
  permutation module `Map(G, V)` that `a'` induces by the classical formula
  `A(g)_r = a(g, g⁻¹ r)`, corrected on the diagonal by `β`. The theorem
  `shifted_mul` proves the twisted cocycle relation
  `shifted (h₁ h₂) r = shifted h₁ r + ρV h₁ (shifted h₂ ((ρ h₁)⁻¹ r)) - carry(χ h₁, χ h₂) • π₀`.
- `rep ρ χ r` picks a representative of the right coset of `ρ (ker χ)` containing
  `r`. `mv ρ χ r` is the element of `ker χ` that carries the representative to
  `r` (`mv_ker`, `mv_spec`). Because `ρ` is injective on `ker χ`, the theorem
  `mv_translate` gives `mv ((ρ m)⁻¹ r) = m⁻¹ mv r` for `m ∈ ker χ`.
- `corr r = -shifted (mv r) r` is a `0`-cochain, and `corrected` subtracts its
  coboundary from `shifted`. This is Shapiro's lemma made explicit: on `ker χ`
  the twisted relation has zero carry, so `shifted` restricted to `ker χ` is the
  coboundary of `corr` (`shifted_ker`).

## Results

- `corrected_mul`: `corrected` satisfies the same twisted relation as `shifted`.
- `corrected_ker`: `corrected m = 0` for `m ∈ ker χ`.
- `corrected_inv`: for `m ∈ ker χ`,
  `ρV m (corrected h ((ρ m)⁻¹ r)) = corrected h r`. To prove it, write
  `m h = h (h⁻¹ m h)` and use that the carry vanishes when one argument is `0`
  (`cyclicCarry_zero_left`, `cyclicCarry_zero_right`).
- `corrected_norm`: if `χ φ = ofAdd 1` and `2 ≤ n`, then
  `∑_{i < n} ρV (φ^i) (corrected φ ((ρ (φ^i))⁻¹ r)) = π₀` for every `r`. The proof
  expands `corrected (φ^k)` by induction on `k`. The carry `carry(k, 1)` is `0`
  for `k + 1 < n` and `1` for `k = n - 1`, and `corrected (φ^n) = 0` because
  `φ^n ∈ ker χ`.
