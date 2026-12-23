# Open stabilizers of the Galois action on the characters of a torus

Module `Langlands.GroupScheme.Torus.CharacterGaloisOpenStabilizer`, namespace
`Langlands.GroupScheme.characterLattice`.

Let `T` be a torus over a field `F` (`IsTorus T.toGrp`) and `K` a separable closure of `F`
(`IsSepClosure F K`). The group `Γ = Gal(K/F)` (`K ≃ₐ[F] K`, with Mathlib's Krull topology) acts
on the character lattice `X^*(T_K)` by `characterLattice.galoisRepresentation F K T`. This
module proves that every character has an open stabilizer in `Γ`, and the consequence for
homomorphisms into `Γ` with dense range.

## Results

- `exists_finiteDimensional_galoisRepresentation_eq_self T hT`: there is an intermediate field
  `E` of `K / F`, finite-dimensional over `F`, such that every element of `E.fixingSubgroup`
  fixes every character of `T_K`.
- `isOpen_setOf_galoisRepresentation_eq T hT χ ψ`: for characters `χ`, `ψ` of `T_K`, the set
  `{σ ∈ Γ | σ χ = ψ}` is open in `Γ`. For `ψ = χ` this set is the stabilizer of `χ`.
- `exists_galoisRepresentation_eq_of_denseRange hq T hT σ χ`: if `q : W →* Γ` is a homomorphism
  from a group `W` with dense range (`DenseRange q`), then for every `σ ∈ Γ` and every character
  `χ` there is `w ∈ W` with `q(w) χ = σ χ`. So the `Γ`-orbits on `X^*(T_K)` are the `W`-orbits.
  Continuity of `q` is not needed. A surjective `q` has dense range
  (`Function.Surjective.denseRange`). The image of the Weil group `W_F` in `Γ` is dense
  (Tate, *Number theoretic background*, Corvallis 1979, (1.4.1)–(1.4.2)).

## Proofs

- For the first result, `torusFiniteGaloisSplitting` gives a finite Galois extension `K' / F`
  over which `T` splits. Since `K` is separably closed, `IsSepClosed.lift` embeds `K'` into `K`
  over `F`; let `E` be the image (`φ.fieldRange`), a field isomorphic to `K'` and therefore
  finite-dimensional over `F`. The torus `T` splits over `E`: the splitting over `K'` is
  transported along `Spec E → Spec K'` with `GroupScheme.baseChangeCompIso`. This argument is
  the one of
  `Langlands.Endoscopy.LocalDuality.NormalizerCocycleLift.exists_finiteGalois_torusAction_eq`,
  which treats cocharacters. Then `WeilProductRestriction.galoisRepresentation_eq_self_of_mem_fixingSubgroup`
  says that the elements of `E.fixingSubgroup` act trivially on `X^*(T_K)`.
- For the second, let `τ` be in the set, so `τ χ = ψ`. The left coset
  `τ · E.fixingSubgroup` contains `τ` and is open (`IntermediateField.fixingSubgroup_isOpen`,
  `IsOpen.leftCoset`). It lies in the set, because `(τ g) χ = τ (g χ) = τ χ = ψ` for
  `g ∈ E.fixingSubgroup`.
- For the third, the set `{τ | τ χ = σ χ}` is open by the second result and contains `σ`. A map
  with dense range meets every nonempty open set (`DenseRange.exists_mem_open`).
