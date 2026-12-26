# Statement: a quasi-split group is determined by its L-group up to inner automorphisms

The module `Langlands.Stabilization.Elliptic.DualGroupQuasiSplitDeterminationStatement`
defines the proposition
`Langlands.Stabilization.Elliptic.DualGroupQuasiSplitDeterminationStatement`. It states the
theorem and does not prove it.

## The statement

Let `F` be a number field, `Γ = Gal(F̄/F)`, and let `H`, `H'` be quasi-split groups over `F`
(`IsQuasiSplit`, which includes connected reductivity). Let `𝒢, 𝒢' ⊆ GL_n(ℂ) × Γ` be the
groups of two matrix L-groups (`MatrixLGroup Γ`, with the connectedness proofs `c`, `c'` of
their fibres over `1`), and suppose:

1. `DualModel F H ⟨n, 𝒢, c⟩` and `DualModel F H' ⟨n, 𝒢', c'⟩`: the first matrix L-group is
   an L-group of `H` and the second one of `H'`. A dual model identifies, for every maximal
   torus of the group, the roots of an embedded maximal torus of the dual group with the
   coroots of the group over `F̄`, and realizes the Galois action on the cocharacters by
   conjugation with elements of the L-group (`IsDualEmbedding`).
2. The two dual groups are equal: `Ĝ := dual ⟨n, 𝒢, c⟩ = dual ⟨n, 𝒢', c'⟩`.
3. There is a dense subset `Ξ ⊆ Γ` such that for every `σ ∈ Ξ` there are `g, g', h` with
   `(g, σ) ∈ 𝒢`, `(g', σ) ∈ 𝒢'`, `h ∈ Ĝ` and `g y g⁻¹ = (g' h) y (g' h)⁻¹` for all `y ∈ Ĝ`.

Then `H` and `H'` are isomorphic over `F`.

Since the elements of `𝒢` over `σ` form a single coset of `Ĝ × {1}`, hypothesis 3 says that
the two L-groups induce the same outer automorphism of `Ĝ` at every `σ ∈ Ξ`.

## Source

A. Borel, *Automorphic L-functions*, in *Automorphic Forms, Representations and
L-Functions*, Proc. Sympos. Pure Math. 33, Part II (1979), 27–61, registered as
`borel-1979-automorphic-l-functions` (the volume's Part II PDF, SHA-256
`c890894fe19783890cc4def2c5bf92a18d71619acf8ba7005aefce4984fe70d6`). Printed page numbers
are given; the PDF page is the printed page plus 9.

- §2.1 and §2.3, printed pp. 29–31: the L-group `ᴸG = Ĝ ⋊ Γ`, where `Γ` acts on `Ĝ` through
  the action `μ_G` of `Γ` on the based root datum of `G`, transported to the dual based root
  datum and realized by automorphisms of `Ĝ` preserving a splitting.
- Remark 2.4(3), printed p. 31: "Let G' be a k-group which is isomorphic to G over k̄.
  Then G and G' are inner forms of each other if and only if ᴸG is isomorphic to ᴸG' over
  Γ_k. … In particular, since two quasi-split groups over k which are inner forms of each
  other are isomorphic over k, it follows that if G, G' are quasi-split and ᴸG ≅ ᴸG' over
  Γ_k then G and G' are k-isomorphic."

The statement is this remark in the matrix model. Choose maximal tori of `H` and `H'`; the
dual models embed their dual tori as maximal tori of `Ĝ`, and conjugating one embedded torus
to the other inside `Ĝ` gives an isomorphism of the root data of `H` and `H'` over `F̄`
matching coroots with roots of `Ĝ`; so `H` and `H'` are isomorphic over `F̄`. The Galois
action on the based root datum of `H` is recovered from the outer automorphisms of `Ĝ`
induced by the elements of `𝒢`; the map `Γ → Out(Ĝ)` is continuous and `Out(Ĝ)` is
discrete, so by hypothesis 3 and the density of `Ξ` the two L-groups induce the same map
`Γ → Out(Ĝ)`. Hence `H` and `H'` have isomorphic based root data with Galois action, and
quasi-split groups with this property are isomorphic.
