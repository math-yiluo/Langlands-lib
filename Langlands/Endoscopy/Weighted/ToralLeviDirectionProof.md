# Integral directions detecting the roots vanishing on a toral vector: proof

`Langlands.Endoscopy.Weighted.toralLeviDirection` proves
`ToralLeviDirectionStatement` (module `Langlands.Endoscopy.Weighted.ToralLeviDirection`).

Let `P` be a root datum with finite root index, finite free character lattice `X` and
cocharacter lattice `Y`, let `K` be a field in which the order of the Weyl group `W` is
invertible, and let `Z : X →ₗ[ℤ] K`. The theorem gives `ν : Y` with
`⟨α, ν⟩ = 0 ↔ Z α = 0` for every root `α`, and `⟨w χ, ν⟩ = ⟨χ, ν⟩` for every `w ∈ W`
fixing `Z` and every `χ : X`.

## Auxiliary results

- `ToralLeviDirection.exists_pairing_ne_zero`: for a perfect pairing
  `p : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ` with `Y` finite free and finitely many nonzero vectors
  `v s` of `X`, some `ν : Y` has `p (v s) ν ≠ 0` for all `s`. With a basis `b` of `Y`,
  each `v s` gives the rational functional `c ↦ ∑ⱼ p (v s) (b j) * c j` on `J → ℚ`. It is
  nonzero because `v s ≠ 0` and the pairing is perfect. Mathlib's
  `Module.Dual.exists_forall_ne_zero_of_forall_exists` (finite avoidance over the infinite
  field `ℚ`) gives `c` on which all these functionals are nonzero. A common denominator
  (`IsLocalization.exist_integer_multiples`) makes `m • c` integral, and
  `ν = ∑ⱼ (m c j) • b j` works.
- `ToralLeviDirection.fixing P Z`: the subgroup of Weyl elements `w` with
  `Z (w χ) = Z χ` for all `χ`.

## Proof of the theorem

1. The hypothesis `IsUnit (Nat.card W : K)` forces `Nat.card W ≠ 0`, so `W` is finite.
   Let `A = fixing P Z` and `N = ∑_{w ∈ A} w`, a `ℤ`-linear endomorphism of `X`.
   Reindexing the sum by right multiplication gives `N (u χ) = N χ` for `u ∈ A`.
2. If `Z α = 0`, the reflection `s_α χ = χ - ⟨χ, α^∨⟩ α` fixes `Z`, so `s_α ∈ A` and
   `N α = N (s_α α) = -N α`. As `X` is torsion free, `N α = 0`.
3. Every `w ∈ A` gives `Z (w α) = Z α`, so `Z (N α) = |A| · Z α`. By Lagrange's theorem
   (`Subgroup.card_subgroup_dvd_card`) `|A|` divides `|W|`, so `|A|` is invertible in `K`.
   Hence `N α ≠ 0` when `Z α ≠ 0`.
4. Apply `exists_pairing_ne_zero` to the vectors `N α` with `Z α ≠ 0`, obtaining `ν₀`.
   Let `ν` be the cocharacter corresponding under the perfect pairing to the functional
   `χ ↦ ⟨N χ, ν₀⟩`, so `⟨χ, ν⟩ = ⟨N χ, ν₀⟩`.
5. For a root `α`: if `Z α = 0` then `⟨α, ν⟩ = ⟨0, ν₀⟩ = 0` by step 2. If `Z α ≠ 0`
   then `⟨α, ν⟩ = ⟨N α, ν₀⟩ ≠ 0` by the choice of `ν₀`. For `w ∈ W` fixing `Z`, `w ∈ A`,
   and `⟨w χ, ν⟩ = ⟨N (w χ), ν₀⟩ = ⟨N χ, ν₀⟩ = ⟨χ, ν⟩` by step 1.

The reducedness hypothesis of the statement is not used. This is the standard
argument that, when the Weyl order is invertible, the roots vanishing on a semisimple
toral element form a Levi subsystem: averaging over the stabilizer of the element
produces a direction defining that Levi subsystem.
