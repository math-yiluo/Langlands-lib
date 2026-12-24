# Statements: refined endoscopic data

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
559–632 (SHA-256 `fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`), §5.3,
printed pp. 598–599. The notions are those of `Langlands.Endoscopy.Rigid.RefinedDatum`, for a
separable closure `K` of an arbitrary field `F` and a homomorphism `q : W → Gal(K/F)`. The file
states the results and does not prove them.

## `RefinedCocycleStatement`

If `(H, 𝓗, ṡ, η)` is a refined endoscopic datum refining `D` (`IsRefinedEndoscopicDatum`), then
the cocycle of `D` is trivial: `D.cocycle w = 1` for every `w`. So the ordinary endoscopic datum
underlying a refined one has `s ∈ Z(Ĥ)^Γ`, as in Kaletha p. 598.

Proof idea: `s = jH(χ ∘ p)` with `χ = centerImage ṡ`, which is `Γ`-fixed
(`CenterImageStatement` of `Langlands.Endoscopy.Rigid.RefinedCenterStatement`), and `p` is
`Γ`-equivariant, so `χ ∘ p` is fixed by the Galois action on the dual torus. The Galois condition
of `IsDualGroupData` for `𝓗` gives, for each `w`, some `(g₀, w) ∈ 𝓗` with `g₀ s g₀⁻¹ = s`, and the
condition `ad s (g₀, w) = (a(w) g₀, w)` of the datum gives `a(w) = s g₀ s⁻¹ g₀⁻¹ = 1`.

## `RefinementExistsStatement`

Let `D` be an endoscopic datum with trivial cocycle, and let `H` with its splitting, dual torus
and embedding of `Z` satisfy the conditions `dualGroup`, `endoscopic`, `dualTori` and `center` of
`IsRefinedEndoscopicDatum`. Then some `ṡ ∈ Z(Ĥ̄)⁺` makes `(H, 𝓗, ṡ, η)` a refined endoscopic datum
refining `D`: every endoscopic datum with `s ∈ Z(Ĥ)^Γ` comes from a refined one (Kaletha p. 598).
The dual group `Ĝ` of the matrix model is assumed reductive (`MatrixLGroup.IsReductiveModel`), and
`q` has dense image.

The statement also assumes that `XH.q : H → H̄` is a central isogeny
(`GroupScheme.IsCentralIsogeny`: finite, flat and surjective, locally of finite presentation, with
central scheme-theoretic kernel). In Kaletha's setting `H̄ = H/Z` for the finite central `Z`, and
the quotient map has this property. The hypothesis is needed because `XH.IsValid K` constrains `q`
only on `K`-points. Take the example of `Langlands/Endoscopy/Rigid/RefinedCenterStatement.md`:
`F = K` an algebraic closure of `𝔽₂`, `Z = 1`, `H = H̄ = PGL₂`, and `q` the Frobenius isogeny.
There `centerImage ṡ = 1` for every `ṡ`. So for `G = H = PGL₂`, the endoscopic datum with
`s = -1 ∈ Z(SL₂)` has no refinement.

Proof idea: `s` is semisimple, so it lies in a torus of `Ĝ` and hence in `Ĥ = Cent(s, Ĝ)°`; it
commutes with `jH(T̂_H)`, so `s = jH(t)` (`IsDualGroupData.centralizer_le`). The element `t` is
trivial on the coroots of `H` (`apply_eq_one_of_isDualRootHom` and `IsDualGroupData.roots_eq`),
so `t = χ ∘ p` for a character `χ` of `π₁(H)`. As the cocycle is trivial, `s` commutes with 𝓗, so
`t` is fixed by the image of `q`, hence by `Γ` (the action on `π₁(H)` is continuous and `q` has
dense image). By `CenterImageSurjectiveStatement`, applied to `XH` with the central isogeny
hypothesis, `χ = centerImage ṡ` for some `ṡ ∈ Z(Ĥ̄)⁺`.

## `RefinedIsomorphismStatement`

If `g` is an isomorphism of refined endoscopic data from `(H, 𝓗, ṡ, η)` to `(H', 𝓗', ṡ', η')`
(`IsRefinedIsomorphism`), then `g` is an isomorphism of the underlying ordinary endoscopic data
(`IsEndoscopicIsomorphism`), as asserted in Kaletha p. 599. The converse fails in general: two
non-isomorphic refined data may have isomorphic underlying data.

Proof idea: `g s g⁻¹` is central in `g Ĥ g⁻¹ = Ĥ'`, so the conjugation by `x` in
`IsDualToConjugation` does not move it, and `g s g⁻¹ = jH'(χ₁ ∘ p')` with
`χ₁ = centerImage ṡ ∘ β⁻¹_*`. The character `centerImage ṡ ∘ β⁻¹_*` is the image of `β̄(ṡ)`, and
`β̄(ṡ) ṡ'⁻¹` lies in `Z(Ĥ̄')⁺∘`, so its image `χ = χ₁ · (centerImage ṡ')⁻¹` lies in `Z(Ĥ')^{Γ,∘}`
(`CenterImageStatement`). Then `g s g⁻¹ = jH'(χ ∘ p') · s'`, with `z = 1`.
