# Base change for the Artin–Schreier sheaf of a function

Let `k` and `k₁` be finite fields and let `s : Spec k₁ ⟶ Spec k` be a morphism. Suppose a scheme
`X` is equipped with structure maps to both spectra and its map to `Spec k` factors through `s`.
For any condensed commutative coefficient ring `R`, consider characters `χ` of `k` and `χ₁` of
`k₁` with values in the global sections of `R`. The theorem
`nonempty_artinSchreierSheafOfIsoOfLineChange` takes an isomorphism between the pullback of
the character sheaf of `χ` to the new affine line and the character sheaf of `χ₁`. For any global
function `b` on `X` it gives an isomorphism between the two sheaves
`condensedArtinSchreierSheafOf R k X χ b` and `condensedArtinSchreierSheafOf R k₁ X χ₁ b`.

The map from `X` to the affine line over `k` determined by `b` is the composite of the map
determined by `b` over `k₁` with `AffineSpace.map PUnit s`, by `AffineSpace.homOfVector_map`.
The proof transports along that equality, applies `CondensedRing.upperStarComp`, and pulls
back the supplied isomorphism along the map determined by `b` over `k₁`. These are ordinary
module pullbacks on the pro-étale site.

This is the pullback step for the kernel of Laumon's Fourier transform, defined in
*Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil*
(1987), (1.2.1.1), printed p. 141. That kernel uses the pairing as its function. In the
trace case the theorem takes the comparison of condensed character sheaves on the line
as a hypothesis. The Frobenius trace formula (1.1.3.3), printed p. 139, identifies the
character over the larger field as the original character composed with the field trace.
Literature ID `laumon-1987-fourier-weil`, SHA-256
`c666e214ae586651b9f171f6a39d755e58f96379970ffa98bafb2d9be591fc8e`.
