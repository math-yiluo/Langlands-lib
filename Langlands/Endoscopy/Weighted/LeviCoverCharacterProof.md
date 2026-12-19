# The rational characters of `R_sc`, `R` and `D`

Module `Langlands.Endoscopy.Weighted.LeviCoverCharacterProof`. The theorem
`Langlands.Endoscopy.Weighted.leviCoverCharacter` proves
`LeviCoverCharacterStatement` (module
`Langlands.Endoscopy.Weighted.LeviCoverHeightInputs`) in all universes
`u v w`, with no further hypothesis. Its axioms are `propext`,
`Classical.choice` and `Quot.sound`.

Source: J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
Math. Ann. 343 (2009), §1.3, p. 107 (the preimage \(H_{sc}\) of a subgroup
\(H\) in the simply connected cover \(G_{SC}\) of the derived group) and §4.4,
p. 147 (the equality \(v^L_R(l)=v^{L_{sc}}_{R_{sc}}(l)\), which rests on the
identification of \(\mathfrak a_{R_{sc}}\) with \(\mathfrak a_R^D\)). The
source uses the comparison of characters without proof.

## Statement

Notation of `LeviCoverHeightInputs`: `D = P.D` the connected centralizer,
`R = L.R` a Levi subgroup of `D` with inclusion `j = L.l ≫ L.p : R ⟶ D`
containing the maximal torus `C.t : T* ⟶ D` (`L.torus`), and
`Cv : CentralizerCover L` with `Cv.d : D_der ⟶ D` the derived subgroup,
`Cv.πD : D_SC ⟶ D_der` its simply connected cover, `Cv.iR : R_sc ⟶ D_SC`
representing the preimage of `R`, and `Cv.πR : R_sc ⟶ R`. Then

- (a) every rational character of `R_sc` has a positive multiple of the form
  `characterRestrict Cv.πR χ'` with `χ'` a rational character of `R`;
- (b) every rational character `χ` of `R` with `characterRestrict Cv.πR χ = 0`
  has a positive multiple of the form `characterRestrict j ψ` with `ψ` a
  rational character of `D`.

## Proof

All the group-theoretic input is in the Library; the proof assembles it.

1. *Covers and inclusions.* `Cv.isCover` makes `D` connected reductive,
   `Cv.d` a closed immersion (`IsDerivedSubgroup`) and `Cv.πD` a central
   isogeny, hence a central fppf cover
   (`CoverPreimage.isCentralFppfCover_of_isCentralIsogeny`). The inclusion `j`
   is a monomorphism: `L.p` is one by `IsRelativeParabolicSubgroup.mono`, and
   `L.l` is a closed immersion by `IsRelativeLeviSubgroup.isClosedSubgroup`.
2. *Central torus.* The published `reductiveCentralDerivedProduct` gives a
   closed central torus `i : Z ⟶ D` and a derived subgroup `d₀` of `D` whose
   multiplication morphism is an epimorphism. Since `d₀` and `Cv.d` represent
   the same subgroup functor they differ by an isomorphism over `D`, so the
   multiplication morphism of `i` and `Cv.d` is an epimorphism, and
   `CoverPreimage.isCentralFppfCover_centralProduct` makes
   `centralProduct i Cv.d : Z × D_der ⟶ D` a central fppf cover (Milne,
   *Algebraic Groups* (2017), Proposition 12.46(b)). This step is the same as
   in `splitTorusCentralizerCoverPreimage_of_inputs`.
3. *`Z ⊆ R`.* The values of `i` are central, so they commute with the
   maximal torus `C.t` (`C.maximal.1 : IsMaximalTorus C.t`), and the published
   `IsMaximalTorus.exists_factor_of_commute` factors `i = f ≫ C.t`. Then
   `iM = f ≫ L.tR : Z ⟶ R` satisfies `iM ≫ j = i` by `L.torus`. This is where
   the hypothesis that `R` contains a maximal torus of `D` enters: it gives
   `R · D_der = D`.
4. *`R_sc` as a fibre product.* Let `SI = subgroupIntersection (Cv.πD ≫ Cv.d) j`
   be the fibre product `D_SC ×_D R`, with projections `fst'` and `snd'`. The
   map `e₁ : R_sc ⟶ SI` is `pullback.lift Cv.iR Cv.πR` (by `Cv.leviMap`); the
   map `e₂ : SI ⟶ R_sc` is `Cv.representsR.liftOfLE fst'`, since the points of
   `fst'` map into `R`. Comparing after the monomorphisms `Cv.iR` and `j`:
   `e₁ ≫ e₂ = 𝟙`, `e₁ ≫ snd' = Cv.πR` and `e₂ ≫ Cv.πR = snd'`.
5. *(a).* Apply the published `CoverPreimage.exists_nsmul_eq_characterRestrict`
   to `characterRestrict e₂ χ`: it gives `n > 0` and `χ'` on `R` with
   `characterRestrict snd' χ' = n • characterRestrict e₂ χ`. Restricting along
   `e₁` and using `e₁ ≫ snd' = Cv.πR`, `e₁ ≫ e₂ = 𝟙` gives
   `characterRestrict Cv.πR χ' = n • χ`.
6. *(b).* From `e₂ ≫ Cv.πR = snd'`, the character `χ` restricts to `0` on
   `SI`. Then `CoverPreimage.exists_characterRestrict_eq_nsmul_of_preimage`
   (module `Langlands.GroupScheme.SimplyConnected.CoverPreimageCharacterExtension`)
   gives `n > 0` and `ψ` on `D` with `characterRestrict j ψ = n • χ`: `χ` is
   trivial on `R ∩ D_der` (the image of `R_sc`), the character
   `(z, x) ↦ χ(iM z)` of `Z × D_der` descends, after a positive multiple, to
   `D`, and the two characters of `R` agree on the image of
   `Z × (R ∩ D_der)`, which is all of `R`.

## Relation to the source route

By duality, (a) is the injectivity of
\(\mathfrak a_{R_{sc}}\to\mathfrak a_R\) and (b) is the inclusion of
\(\mathfrak a_R^D\) in its image, and both follow from \(R_{sc}\to R\cap D_{der}\)
being a central isogeny and from \(R/(R\cap D_{der})\cong D/D_{der}\). The Lean
proof follows this route with the central product `Z × D_der ⟶ D` in place of the quotients:
the passage through central isogenies and through the finite group
\(Z\cap D_{der}\) is done by fppf descent of homomorphisms to `𝔾ₘ`
(`exists_characterRestrict_eq_nsmul_of_fpqc`), which is why both parts
produce a positive multiple rather than the character itself. No Galois
averaging is used.
