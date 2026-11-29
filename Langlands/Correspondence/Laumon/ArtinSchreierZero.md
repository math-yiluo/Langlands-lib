# The Artin–Schreier sheaf of the zero function

`Langlands.Henniart.Laumon.condensedArtinSchreierSheafOfZeroIso Λ k X ψ` is an isomorphism

`condensedArtinSchreierSheafOf Λ k X ψ 0 ≅ 𝟙_`

of condensed modules on `X`. Here `Λ` is a commutative condensed ring object
(`Sheaf (coherentTopology Profinite) Ab` with `MonObj` and `IsCommMonObj`), `k` is a finite field
with `card k` invertible in `MonObj.Γ Λ`, `ψ : AddChar k (MonObj.Γ Λ)` is a character, and `X` is
any scheme over `Spec k`. The left side is weil-conjectures' Artin–Schreier sheaf `Lψ(f)` of the
global function `f = 0`: the pullback, along the morphism `X → 𝔸¹_k` defined by `f`, of the
condensed Artin–Schreier sheaf `condensedArtinSchreierSheaf Λ k ψ` on `𝔸¹_k`.

This is the rigidification of the Artin–Schreier sheaf at the origin, Laumon (1.1.3.1), p. 139,
for `J = 𝔾_a`, pulled back along `X → Spec k`: the restriction of `Lψ` to the origin of `𝔸¹_k` is
trivial.

## Proof

Write `q = card k` and `L : 𝔸¹_k → 𝔸¹_k` for the Artin–Schreier map `u ↦ u^q − u`
(`AffineSpace.artinSchreierMap PUnit (Spec k) q`).

1. `homOfVector_zero_comp_artinSchreierMap`: the zero section `X → 𝔸¹_k` followed by `L` is the zero
   section, since `0^q − 0 = 0`. Both morphisms lie over `Spec k`, and their coordinates agree by
   `AffineSpace.artinSchreierMap_appTop_coord` and `AffineSpace.homOfVector_appTop_coord`.
2. `condensedArtinSchreierSheafOfZeroEqIso`: so `Lψ(0)` is equal, hence isomorphic by `eqToIso`, to
   the pullback of `Lψ` along the composite of the zero section with `L`.
3. `condensedArtinSchreierSheafPullbackIso`: the pullback `L^*Lψ` is the unit. Weil-conjectures'
   `condensedArtinSchreierProjector_evaluation` states that the image under `L^*` of the inclusion
   of `Lψ` (the image of the character projector) composed with the counit onto the regular module
   is an isomorphism. The regular module is the monoidal unit of the module category.
4. `condensedArtinSchreierSheafOfZeroIso`: compose the iso of step 2, the comparison
   `CondensedRing.upperStarComp` of the pullback along a composite with the composite of the
   pullbacks, the pullback along the zero section of the iso of step 3, and the inverse of the
   unit comparison `Functor.Monoidal.εIso` of the monoidal pullback functor.

Step 3 uses the hypothesis that `card k` is invertible in `MonObj.Γ Λ`. Step 4 is assembled from
separate definitions because the kernel times out on the single-term version.

## Sources

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), 131–210, `laumon-1987-fourier-weil`, Exemple (1.1.3),
  (1.1.3.1), p. 139.

## External declarations and their axioms

The theorem and the definitions of this module depend only on `propext`, `Classical.choice` and
`Quot.sound`, checked with `#print axioms` in the pinned environment. They use weil-conjectures'
`condensedArtinSchreierSheaf`, `condensedArtinSchreierSheafOf`,
`condensedArtinSchreierProjector_evaluation`, `AffineSpace.artinSchreierMap`,
`AffineSpace.artinSchreierMap_appTop_coord`, `CondensedRing.upperStar` and
`CondensedRing.upperStarComp`, and Mathlib's `AffineSpace.homOfVector`, `AffineSpace.hom_ext` and
`Functor.Monoidal.εIso`.
