# Statements: the isogeny `Z(Ĝ̄)⁺ → Z(Ĝ)^Γ`

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
559–632 (SHA-256 `fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`), §5.3,
printed pp. 598–599. The objects are those of `Langlands.Endoscopy.Rigid.RefinedCenter`, for an
arbitrary valid object `[Z → G]` of `𝓡` and a separable closure `K` of an arbitrary field `F`.
Surjectivity also assumes that `q : G → Ḡ` is a central isogeny. The file states the results and
does not prove them.

## `CenterImageStatement`

For every `ṡ ∈ Z(Ĝ̄)⁺`:

1. its image `centerImage ṡ ∈ Z(Ĝ)` is `Γ`-fixed. This is the defining property of `Z(Ĝ̄)⁺` as the
   preimage of `Z(Ĝ)^Γ`, checked on character modules: `ṡ` is trivial on
   `I π₁(G) ⊆ π₁(Ḡ)` and `q_* : π₁(G) → π₁(Ḡ)` is `Γ`-equivariant;
2. if `ṡ` lies in the identity component `Z(Ĝ̄)⁺∘`, then its image lies in `Z(Ĝ)^{Γ,∘}`. If
   `n m ∈ I π₁(G)` with `n ≠ 0`, then the image of `m` in `π₁(Ḡ)/I π₁(G)` is torsion, so `ṡ` is
   trivial on it.

So the isogeny induces a map `π₀(Z(Ĝ̄)⁺) → π₀(Z(Ĝ)^Γ)`. For `[Z → H]` this is the map through which
an isomorphism of refined endoscopic data induces an isomorphism of the underlying ordinary data.

## `CenterImageSurjectiveStatement`

If `q : G → Ḡ` is a central isogeny (`GroupScheme.IsCentralIsogeny X.q`: finite, flat and
surjective, locally of finite presentation, with central scheme-theoretic kernel), then every
`s ∈ Z(Ĝ)^Γ` is the image of some `ṡ ∈ Z(Ĝ̄)⁺`. Applied to `[Z → H]`, this is the assertion
of §5.3 that every endoscopic datum `(H, ℋ, s, η)` with `s ∈ Z(Ĥ)^Γ` comes from a refined
endoscopic datum `(H, ℋ, ṡ, η)`. Kaletha works over local fields of characteristic `0` with
`Ḡ = G/Z`, and the quotient map `G → G/Z` by the finite central subgroup `Z` is a central
isogeny. In positive characteristic, `X.IsValid K` together with this hypothesis does not identify
`Z` with the kernel of `q`. Take `G = Ḡ = 𝔾_m`, `q = id` and `Z = μ_p`: here `μ_p(K) = 1`. The
statement does not use such an identification.

Proof idea: on character modules. A central isogeny maps a maximal torus `T` of `G` onto a maximal
torus `T̄` of `Ḡ`, with `X_*(T) → X_*(T̄)` injective and the coroots of `G` mapped onto those of `Ḡ`.
So `π₁(G) → π₁(Ḡ)` is injective, since both groups are quotients by the same coroot lattice. A
`Γ`-fixed character of `π₁(G)` extends to `π₁(Ḡ)` because `ℂˣ` is divisible. Any extension is
trivial on `I π₁(G)`, since `q_*` is `Γ`-equivariant.

The hypothesis on `q` is needed. `X.IsValid K` constrains `q` only on `K`-points, and so does not
exclude an inseparable `q` with non-central kernel. Let `F = K` be an algebraic closure of `𝔽₂`,
`Z = 1` and `G = Ḡ = PGL₂`, and let `q` be the Frobenius isogeny, the base change of the
`𝔽₂`-Frobenius of the split `PGL₂`. Then `q` is bijective on `K`-points, so `X` is valid. But
`q_*` is multiplication by `2` on `π₁(PGL₂) = ℤ/2`, so `centerImage ṡ = 1` for every `ṡ`. The
non-trivial character of `π₁(G)` is `Γ`-fixed and is not in the image. The Frobenius kernel of
`PGL₂` is not central, so this `q` is not a central isogeny.
