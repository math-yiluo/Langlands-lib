# Finite constant-field base change for the arithmetic Fourier transform

`fourierCommutesWithFiniteBaseChange` proves
`Langlands.Henniart.Laumon.FourierCommutesWithFiniteBaseChangeStatement`. For finite fields
`k ⊂ k₁`, a prime `ℓ` different from their characteristic, and any additive character `ψ` of
`k` with values in `PadicAlgCl ℓ`, it supplies a natural isomorphism

\[
g^*\operatorname{FT}_{\psi} \cong
\operatorname{FT}_{\psi\circ\operatorname{Tr}_{k_1/k}}g^*,
\qquad g \colon \mathbb A^1_{k_1} \longrightarrow \mathbb A^1_k.
\]

Both functors act on arithmetic bounded constructible complexes. Pullback is
`schemeUpperStar ℓ (fourierLineBaseChange k k₁)`. The character on `k₁` is
`ψ.compAddMonoidHom (Algebra.trace k k₁).toAddMonoidHom`.

The theorem applies `fourierFiniteBaseChangeOfArtinSchreierIso` to the original and
trace characters. This construction compares the two Fourier functors by compact-support
base change for the second projection, composition of pullbacks along the first projection,
and compatibility of pullback with tensor products and the shift. Its input is the
comparison of the ordinary Artin–Schreier sheaves on the affine line. [Fourier base change from character sheaves](FourierFiniteBaseChange.md)

`artinSchreierTraceBaseChangeIso` gives that input. With \(q=\#k\) and \(d=[k_1:k]\), the
trace root on the Lang covers has coordinate \(T(u)=\sum_{i<d}u^{q^i}\). The equality
\(T(u)^q-T(u)=u^{q^d}-u\) gives its map over the line, and translation by \(a\) on the new
cover induces translation by \(\operatorname{Tr}_{k_1/k}(a)\) on the old one. The two
character sheaves are identified via the same character image on the new cover. The final
proof transports the isomorphism along the equality of the two Lean expressions for the
affine-line map using `CondensedRing.upperStarEqToIso`. [Artin–Schreier trace comparison](ArtinSchreierTraceBaseChange.md) and [trace cover proof](ArtinSchreierTraceCover.md)

Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture
de Weil* (1987), identifies the trace character in the additive case of the Frobenius
trace formula (1.1.3.3), printed p. 139. Fourier base change is (1.2.2.9), printed p. 144,
and the related compact-support comparison is (1.2.3.5), printed pp. 145–146.
Literature ID `laumon-1987-fourier-weil`, SHA-256
`c666e214ae586651b9f171f6a39d755e58f96379970ffa98bafb2d9be591fc8e`.
