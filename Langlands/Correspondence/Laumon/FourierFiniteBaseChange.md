# Arithmetic Fourier base change from a comparison of character sheaves

For an extension `k ⊂ k₁` of finite fields and a prime `ℓ` different from their
characteristics, put `Λ = Profinite.padicAlgClRingObj ℓ`. Let `ψ` and `ψ₁` be
the additive characters over `k` and `k₁` with values in `PadicAlgCl ℓ`.
`fourierFiniteBaseChangeOfArtinSchreierIso` takes an isomorphism between the
pullback of the condensed character sheaf of `ψ` along `𝔸¹_{k₁} → 𝔸¹_k`
and the condensed character sheaf of `ψ₁`. It constructs a natural isomorphism
on arithmetic bounded constructible complexes

\[
g^* \operatorname{FT}_{\psi} \;\cong\; \operatorname{FT}_{\psi_1} g^*,
\qquad g \colon \mathbb A^1_{k_1} \longrightarrow \mathbb A^1_k.
\]

The function `fourierPlaneBaseChange` is the map on the product of the affine
line and its dual induced by `g` on both factors. Its square with the second
projection is cartesian by pasting the cartesian square for affine-line base
change with the square defining the product. The map also commutes with the
first projection. The product of the two coordinates pulls back to the product
of the two new coordinates, so the pulled-back pairing is the standard pairing
over `k₁`.

The kernel over `k` pulls back in the derived category to the Artin–Schreier
sheaf of that pairing in degree zero. For the pairing on the plane over `k₁`,
`nonempty_artinSchreierSheafOfIsoOfLineChange` applies the supplied line comparison
to identify the two ordinary sheaves. Applying the degree-zero functor and
lifting through the full bounded constructible subcategory identifies the
pulled-back kernel with the kernel for `ψ₁`.

The functor comparison views the schemes over `k₁` as schemes over `k` by
composition with the finite morphism `Spec k₁ → Spec k`. It commutes pullback
past the shift, uses `compactSupportBaseChangeIso` for the second projection,
and uses monoidal pullback to move past tensoring with the kernel. Composition
of pullbacks takes care of the first projection. The kernel isomorphism then
identifies the remaining tensor functors, giving the displayed natural
isomorphism.

This is the proper-base-change part of (1.2.2.9), printed p. 144, in G. Laumon,
*Transformation de Fourier, constantes d'équations fonctionnelles et conjecture
de Weil* (1987). The related compact-support comparison is (1.2.3.5), printed
pp. 145–146. For `ψ₁ = ψ ∘ Tr_{k₁/k}`, the construction takes the isomorphism of
condensed character sheaves on the line as input. Laumon's Frobenius trace formula
(1.1.3.3), printed p. 139, identifies this character for the additive group.
Literature ID `laumon-1987-fourier-weil`, SHA-256
`c666e214ae586651b9f171f6a39d755e58f96379970ffa98bafb2d9be591fc8e`.
