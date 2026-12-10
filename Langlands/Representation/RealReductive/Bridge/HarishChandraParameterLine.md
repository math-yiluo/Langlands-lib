# Harish-Chandra parameters along an affine line

Module `Langlands.Representation.RealReductive.Bridge.HarishChandraParameterLine`.

Let `H` be a split Cartan subalgebra (`IsSplitCartan H`) of a finite-dimensional complex Lie
algebra `L`. In the Library an infinitesimal character `χ` (an algebra homomorphism from the
centre of `U(L)` to `ℂ`) has Harish-Chandra parameter `Λ` (`IsHarishChandraParameter H Λ χ`)
when, for some weight basis `B` and some real-regular `X ∈ H`, every central `z` satisfies
`z - χ(z) ∈ vermaIdeal H X (Λ + B.rho X)` (module
`Langlands.Representation.RealReductive.InducedInfinitesimalCharacterStatement`). This module
shows that the weight basis and the real-regular element can be fixed once for all, and deduces
that the values of central elements depend polynomially on the parameter along an affine line.
This is the polynomial dependence of `χ_Λ(z)` on `Λ` given by the Harish-Chandra isomorphism
(Knapp 1986, §VIII.5), obtained here from the Verma ideal lemmas of the Library.

## Results

- `Langlands.RealReductive.WeightBasis.rho_eq_rho B B' X`: the half-sum `B.rho X` of the roots
  with positive real part at `X` does not depend on the weight basis. Each root is the weight of
  exactly one vector of either basis, so the two sums run over the same roots.
- `IsHarishChandraParameter.sub_mem_vermaIdeal hC h B₀ hX₀ z`: if `χ` has Harish-Chandra
  parameter `Λ`, then `z - χ(z) ∈ vermaIdeal H X₀ (Λ + B₀.rho X₀)` for every weight basis `B₀`
  and every real-regular `X₀`. Proof: replace the basis by the previous item and the regular
  element by the Library lemma `WeightBasis.sub_mem_vermaIdeal_rho`.
- `IsHarishChandraParameter.unique hC h h'`: two infinitesimal characters with the same
  Harish-Chandra parameter are equal (`eq_of_sub_mem_vermaIdeal`: a scalar is determined by its
  class modulo a Verma ideal).
- `exists_polynomial_isHarishChandraParameter hC B₀ hX₀ Λ₀ Λ₁ z`: for a central `z` there is a
  polynomial `p` such that every infinitesimal character with Harish-Chandra parameter
  `Λ₀ + s Λ₁` takes the value `p(s)` at `z`. Proof: the Library lemma
  `exists_polynomial_sub_mem_vermaIdeal` gives `p` with
  `z - p(s) ∈ vermaIdeal H X₀ (Λ₀ + B₀.rho X₀ + s Λ₁)` for every `s` (`z` commutes with `H`);
  compare with the second item.
