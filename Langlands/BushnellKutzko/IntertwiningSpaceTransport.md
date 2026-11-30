# Transport of intertwining spaces along an injective homomorphism

The module `Langlands.BushnellKutzko.IntertwiningSpaceTransport` defines

`intertwiningSpaceTransport φ hφ e he ρ x :
  intertwiningSpace (ρ.comp e.toMonoidHom) (ρ.comp e.toMonoidHom) x ≃ₗ[ℂ] intertwiningSpace ρ ρ (φ x)`.

Here `φ : G →* H` is an injective group homomorphism, `J ≤ G` and `K ≤ H` are subgroups,
`e : J ≃* K` is an isomorphism with `e j = φ j` for all `j ∈ J`, `ρ` is a complex
representation of `K`, and `x ∈ G`. The space `intertwiningSpace ρ ρ (φ x)` consists of the
linear maps `T` with `T ∘ ρ(φ(x) k φ(x)⁻¹) = ρ(k) ∘ T` for `k ∈ K ∩ φ(x)⁻¹ K φ(x)` (Bushnell–
Kutzko, *The admissible dual of GL(N) via compact open subgroups* (1993),
`bushnell-kutzko-1993-admissible-dual-gln`, SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`, §4.1, printed p. 144, and
(5.1.7), printed p. 160; PDF page = printed page + 12). The equivalence keeps the underlying
linear map in both directions.

It is the linear form of the Library theorem `selfIntertwines_comp_mulEquiv_iff`. The point
is that `φ` identifies `J ∩ x⁻¹ J x` with `K ∩ φ(x)⁻¹ K φ(x)`: an element `k` of the second
group is `φ(j)` with `j = e⁻¹(k) ∈ J`, and `φ(x) k φ(x)⁻¹ = φ(j')` with `j' ∈ J`, so
`x j x⁻¹ = j'` by injectivity of `φ`.

The equivalence is used for the scalar restriction `Aut_E(V) → Aut_F(V)`, which carries the
`E`-linear units of an order onto the units of the order commuting with `E`, and for the
identification `GL_n(F) ≃ Aut_F(F^n)`.
