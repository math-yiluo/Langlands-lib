# The unramified line of a character at separably closed points

The module `Langlands.Correspondence.Laumon.UnramifiedLineGeometricPointStatement` states two
facts about the complex of the arithmetic unramified line of a character at separably closed
points of `Spec k`. It defines one auxiliary map, `pullbackTransportScalar`, and proves one
identity of morphisms of schemes, `strictResidueGalois_spec_comp_baseHom`. It states the two
propositions and does not prove them.

Sources: Laumon (1987), (2.1.2) and Remarque (2.1.2.1), printed p. 152 (a `ℚ̄_ℓ`-sheaf on a field
is the Galois module of its fibre at a geometric point), and (2.5.2), printed p. 165; Henniart
(1988), §4.3; the paragraph S4 of §2 of the design note
`notes/henniart/laumon-local-fourier-weil-conjectures-design.md`.

## Notation

`k` is a field, `ℓ` a prime and `Λ = Profinite.padicAlgClRingObj ℓ` the condensed coefficient ring
`ℚ̲̄_ℓ`. For a scheme `A`, `D(A)` is the derived category of `Λ`-module objects on the pro-étale
site of `A`; for `a : A ⟶ B`, `La^* : D(B) ⥤ D(A)` is the derived pullback, a monoidal functor with
unit isomorphism `εIso`, and for `h : m ≫ a = a'` the isomorphism
`leftDerivedUpperStarCompOfEq Λ h : L(a')^* ≅ La^* ⋙ Lm^*` is the composition isomorphism
`L(m ≫ a)^* ≅ La^* ⋙ Lm^*` transported along `h`. For an unramified
character `χ` in `LocalNumerical.ladicUnramifiedCharacters (LaurentSeries k) (SeparableClosure
(LaurentSeries k)) ℓ`, `V = unramifiedLineComplex ℓ χ` is the complex in degree zero of the
arithmetic line `unramifiedLine k ℓ χ` on `Spec k`
(`Langlands.Correspondence.Laumon.LocalFourierBaseChange`).

`k̄ = strictResidueRing k` is the residue ring `R^nr/(t)` of the strict target trait, with the map
`strictResidueBaseHom k : k →+* k̄`. For `σ` in the Galois group of the separable generic closure
of the end field, `τ = strictResidueGalois σ` is the automorphism of `k̄` induced by `σ`. For `σ'`
in the absolute Galois group of `k((t))`, `completionRestriction k σ'` is its restriction to that
Galois group. `pointComplexMap Λ h` (`Langlands.Correspondence.Laumon.FourierFiniteCycles`) is the
map of stalk coefficient complexes `RΓ(Spec ℤ, Rπ_* -)` induced by a map `h` of complexes on a point
`Spec F`, `π : Spec F ⟶ Spec ℤ`; its cohomology modules are modules over `Γ Λ`, and
`Profinite.PadicAlgCl.constRingHom ℓ : ℚ̄_ℓ →+* Γ Λ` gives the constant scalars.

## Definition and lemma

- `pullbackTransportScalar Λ h T`, for `a : A ⟶ B`, `m : A ⟶ A` with `h : m ≫ a = a`, a complex
  `V` on `B` and a trivialization `T : La^* V ≅ 𝟙`, is the endomorphism of the unit of `D(A)`
  ```
  𝟙 ≅ Lm^* 𝟙 ⟶ Lm^* La^* V ⟶ La^* V ⟶ 𝟙
  ```
  formed by the unit isomorphism of `Lm^*`, `Lm^* T⁻¹`, the inverse of the composition
  isomorphism `La^* V ≅ Lm^* La^* V` (`leftDerivedUpperStarCompOfEq Λ h` at `V`), and `T`. The map
  `Lm^* La^* V ⟶ La^* V` is the descent datum of the pullback along `a` for the automorphism `m`
  over `B`; `T` carries it to the unit.
- `strictResidueGalois_spec_comp_baseHom σ`: `Spec τ ≫ Spec (k ⟶ k̄) = Spec (k ⟶ k̄)`, from
  `strictResidueGalois_comp_baseHom` (the automorphism `τ` fixes `k`).

## Statements

- `UnramifiedLineGeometricTrivialStatement`: for every finite field `k`, prime `ℓ`, unramified
  character `χ`, separably closed field `Ω` and ring homomorphism `φ : k →+* Ω`, the pullback
  `L(Spec φ)^* V` is isomorphic to the unit of `D(Spec Ω)`. This is the fact that a lisse
  `ℚ̄_ℓ`-sheaf on `Spec k` becomes constant over a separably closed field (Laumon (2.1.2.1): its
  fibre at a geometric point is a Galois module, and the Galois group of a separably closed field
  is trivial).
- `UnramifiedLineResidueScalarStatement`: for every finite field `k`, prime `ℓ`, unramified
  character `χ`, element `σ'` of the absolute Galois group of `k((t))` with
  `τ = strictResidueGalois (completionRestriction k σ')`, and every trivialization
  `T : L(Spec (k ⟶ k̄))^* V ≅ 𝟙`, the map induced in degree `0` by `pointComplexMap Λ s`, for
  `s = pullbackTransportScalar Λ (strictResidueGalois_spec_comp_baseHom _) T`, sends every `v` to
  `constRingHom ℓ (χ σ') • v`. In the language of Laumon (2.1.2.1): the fibre of the line at the
  geometric point `Spec k̄` is the Galois module `ℚ̄_ℓ` on which the residue automorphism of `σ'`
  acts by `χ(σ')`.

## Remarks

- The action is by pullback along `Spec τ`: on degree-zero sections, the map `Lm^* La^* V ⟶ La^* V`
  sends a section `v` of `La^* V` to its pullback along `m`. This is the convention of
  `fieldMonodromy` (`fieldMonodromy_eq_resOver` and `fieldPullbackStalkIso_hom_naturality` in
  `Langlands.Correspondence.Laumon.FieldMonodromyStalk`: the monodromy of `σ` is restriction along
  the automorphism `Spec σ` of the geometric point), for which the second conjunct of
  `UnramifiedLineMonodromyStatement` gives the scalar `χ(σ')` on the generic stalk of the line
  pulled back to the punctured end.
- The second statement holds for every trivialization `T`: two trivializations differ by an
  automorphism of the unit, and on the separably closed point `Spec k̄` such an automorphism is a
  constant scalar, which commutes with the descent datum.
- The two statements are the inputs, besides the generic `PointUnitScalarStatement`
  (`Langlands.Correspondence.Laumon.PointUnitScalarStatement`), of
  `UnramifiedStrictLineReductionStatement`
  (`Langlands.Correspondence.Laumon.UnramifiedStrictLineReductionStatement`).
