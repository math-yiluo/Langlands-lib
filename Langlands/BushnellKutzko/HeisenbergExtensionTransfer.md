# Extending a scalar extension through an equivalence of coinduced representations

Module: `Langlands.BushnellKutzko.HeisenbergExtensionTransfer`.

`exists_extension_coind_equiv` is an abstract form of Bushnell and Kutzko, *The admissible dual of
GL(N) via compact open subgroups* (1993), Propositions (5.1.14)–(5.1.16), printed p. 163, and
(5.1.19), printed p. 165, for two nested orders. The data are subgroups
`J₁ ≤ Q ≤ U`, `H₁ ≤ J₁`, `H₂ ≤ J₂ ≤ U`, `B` and `UB ≤ Q` of a group `G`, with
`B ∩ U ⊆ UB`, `Q` and `J₂` of finite index in `U` and `H₂` of finite index in `J₂`, and
representations `η₁` of `J₁` and `η₂` of `J₂` such that:
- `ηᵢ` is finite-dimensional, acts by scalars `θᵢ` on `Hᵢ` and has trace zero off `Hᵢ`; `η₁` is
  irreducible, the space of `η₂` is nonzero, and `J₁` normalizes `H₁`;
- `θ₁` and `θ₂` agree on `H₁ ∩ H₂`;
- every element intertwining `η₁` lies in `J₁ B J₁`, every element of `B` intertwines `η₂`,
  and `y⁻¹J₂y ∩ J₂` has finite index in `J₂` for `y ∈ B`;
- `U y U ∩ B ⊆ UB y UB` for `y ∈ B`, that is, every element of `U y U` lying in `B` is in
  `UB y UB`;
- a normal finite-index subgroup `N ≤ H₁` of `J₁` acts trivially on `η₁` and on the
  coinduction `Λ₂` of `η₂` to `U`;
- `dim η₂ · (U : J₂) = (U : Q) · dim η₁`.

The conclusion is a representation `ηQ` of `Q` on the space of `η₁`, restricting to `η₁` on `J₁`,
such that the coinductions of `η₂` and of `ηQ` to `U` are equivalent and every element of `B`
intertwines `ηQ` with itself.

The proof:
- `exists_eigenvector_coindOfLe_of_scalar` gives a vector of `Λ₂` on which `H₁` acts by `θ₁`.
- `exists_split_of_eigenvector` gives `η₁` as a direct summand of `Λ₂|J₁`.
- The intertwining of `η₁` inside `U` lies in `J₁ (B ∩ U) J₁ ⊆ Q`. With the dimension equation,
  `extensionFromInducedDegree` produces `ηQ` and the equivalence of coinduced representations.
- For `y ∈ B`: `y` intertwines `η₂`, hence `Λ₂` (`intertwines_coindOfLe_of_intertwines`), hence
  the equivalent coinduction of `ηQ`. By `exists_intertwines_of_intertwines_coindOfLe` some
  `a y b`, with `a, b ∈ U`, intertwines `ηQ`, and so `η₁`. Write `a y b = j c j'` with `j, j' ∈ J₁`
  and `c ∈ B`. Then `c ∈ U y U ∩ B` is `u' y v'` with `u', v' ∈ UB`, and `y` lies in
  `Q (a y b) Q`. Intertwining is constant on such double cosets
  (`intertwines_mul_left_right_iff`).

In the source, `Q = U¹(𝔅_m) J¹_M`, `U = U¹(𝔄_m)`, `B = B^×` and `UB = U¹(𝔅_m)`, and the
double-coset hypothesis is (5.1.20), which is (1.6.1).
