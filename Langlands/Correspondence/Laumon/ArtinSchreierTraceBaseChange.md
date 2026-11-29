# The arithmetic Artin–Schreier sheaf under finite extension of the constant field

`Langlands.Henniart.Laumon.artinSchreierTraceBaseChangeIso k k₁ ℓ ψ` is an isomorphism

`(CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) (AffineSpace.map PUnit (Spec.map (CommRingCat.ofHom (algebraMap k k₁))))).obj (condensedArtinSchreierSheaf (Profinite.padicAlgClRingObj ℓ) k (condensedFourierCharacter k ℓ ψ)) ≅ condensedArtinSchreierSheaf (Profinite.padicAlgClRingObj ℓ) k₁ (condensedFourierCharacter k₁ ℓ (ψ.compAddMonoidHom (Algebra.trace k k₁).toAddMonoidHom))`.

Here `k ⊂ k₁` are finite fields (`[Field k] [Fintype k] [Field k₁] [Fintype k₁] [Algebra k k₁]`),
`ℓ` is a prime different from their characteristic (`[Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
[Fact (ringChar k₁ ≠ ℓ)]`), and `ψ : AddChar k (PadicAlgCl ℓ)` is a character. The sheaves are the
condensed Artin–Schreier sheaves with coefficients `ℚ̲̄_ℓ = Profinite.padicAlgClRingObj ℓ` and
characters transported by `condensedFourierCharacter` (module
`Langlands.Correspondence.Laumon.FourierRealization`). The isomorphism says that the pullback
along `𝔸¹_{k₁} → 𝔸¹_k` of `Lψ` is `L(ψ ∘ Tr_{k₁/k})`. The character agrees with the
Frobenius trace formula for `J = 𝔾_a` in Laumon (1987), (1.1.3.3), p. 139.

## Proof

- `isUnit_card_padicAlgCl` (private): `card k = p^n` is a unit in `MonObj.Γ ℚ̲̄_ℓ`, a power of the
  unit `p` (`isUnit_ringChar_condensed`, `FiniteField.card`).
- `condensedFourierCharacter_compTrace`: composing the condensed character with the trace is the
  condensed character of `ψ ∘ Tr`; the two characters agree pointwise by definition.
- `artinSchreierTraceBaseChangeIso`: with the `Invertible` instances from these units, it is the
  isomorphism chosen from `nonempty_upperStar_condensedArtinSchreierSheaf_iso` (module
  `Langlands.Correspondence.Laumon.ArtinSchreierTraceCover`) for `Λ = ℚ̲̄_ℓ` and
  `χ = condensedFourierCharacter k ℓ ψ`, followed by `eqToIso` along
  `condensedFourierCharacter_compTrace`.

The definition uses `Nonempty.some` to select a witness of the isomorphism.

## Sources

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), 131–210, `laumon-1987-fourier-weil`, Exemple (1.1.3),
  (1.1.3.3), printed p. 139. SHA-256
  `c666e214ae586651b9f171f6a39d755e58f96379970ffa98bafb2d9be591fc8e`.

## Axioms

`#print axioms artinSchreierTraceBaseChangeIso`, checked in the pinned environment, lists only
`propext`, `Classical.choice` and `Quot.sound`.
