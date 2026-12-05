# Reference cuspidal pairs for a unitary supercuspidal class

This file contains `Langlands.Automorphic.Unramified.exists_referencePair`. For one unitary supercuspidal class at a place with a single place above it, it builds a cuspidal class over the lower field and a weak base change of it over the upper field, and it computes their local supports at the two places. It takes the cuspidal cyclic lift `TraceFormula.CuspidalCyclicBaseChangeLiftAnyDegreeStatement.{0, 0, 0}` as a hypothesis.

## Statement

The data are the following.

- A cyclic prime-degree step `S` of p-adic fields, and a weak cyclic base change `Ch` of `S` (`IsWeakCyclicBaseChange S Ch`) that is certified by σ-lifts on supercuspidals for every `σ ≠ 1` in `Gal(S.top/S.base)`.
- A cyclic Galois extension `E/F` of number fields in `Type`, unramified at the infinite places (`IsUnramifiedAtInfinitePlaces F E`), with compact adele quotients and `[E : F] = S.degree`.
- A finite place `v` of `F` with a unique place `w` of `E` above it, both of residue characteristic `p`.
- `ℚ_p`-algebra isomorphisms `αF : S.base ≃ F_v` and `αE : S.top ≃ E_w` that commute with `S.embedding` and the completion map.
- A supercuspidal class `π` of `GL_{k+1}(S.base)` whose cuspidal datum is unitary.

The conclusion provides cuspidal operator realizations `T` over `F` and `U` over `E` of `GL_{k+1}`, and smooth representations `ρF` of `GL_{k+1}(S.base)` and `ρE` of `GL_{k+1}(S.top)`, with the following properties.

1. `T` and `U` are unitarizable.
2. The class of `U` is a weak base change of the class of `T` (`IsoClass.IsWeakBaseChangeOf` at universes `.{0, 0, uP, uP}`).
3. `ρF` is a local component of the class of `T` at `v` through `αF` (`HasPadicLocalComponent`). Its supercuspidal support is the single datum of `π`.
4. `ρE` is a local component of the class of `U` at `w` through `αE`. Its supercuspidal support is `Ch k π`.
5. Every class of `Ch k π` is unitary.

## Helper lemmas

- `hasPadicLocalComponent_of_mapEquiv`: let `a : S.base ≃+* F_v` be a ring isomorphism that agrees pointwise with `αF`. If the component at `v` of a presentation of `T`, pulled back along `GL_{r+1}(a)`, is equivalent to `ρ`, then `ρ` is a p-adic local component of the class of `T`. The two pullbacks agree entrywise.
- `hasPadicLocalComponent_universeLift_of_mapEquiv`: the same conclusion at presentation universe `uP`, from a presentation at universe `0`. It uses `P.universeLift` and `CuspidalSpectralPresentation.universeLiftLocalEquiv`, after rewriting with `CuspidalSpectralPresentation.universeLift_localComponent`.

## Proof

1. *Unitary central character.* Choose a representative `A'` of `π`. It is unitarizable because `π` is unitary, so its central character `ω` has absolute value one (`Classification.exists_hasScalarCharacter_norm_one_of_isUnitarizable`). Let `a` and `b` be `αF` and `αE` as ring isomorphisms. They are homeomorphisms by `VirtualRepresentation.PadicSupercuspidal.continuous_algEquiv` and `padicFieldAt_topology_eq`. Transport `A'` to an irreducible supercuspidal representation `R` of `GL_{k+1}(F_v)` with central character `ω ∘ a⁻¹` (`isSupercuspidal_comp_fieldEquiv`).
2. *Reference places.* Choose a generator `σ₀` of `Gal(E/F)`, so the order of `σ₀` is `[E : F] = S.degree`. A nontrivial element of `S.Gal` also has order `S.degree` (`isCyclicAlgebra_of_ne_one`), so `S.degree ≠ 1` and `σ₀ ≠ 1`. The infinite places split with cyclic shift action (`TraceFormula.unramifiedInfiniteCyclicSplit`). `TraceFormula.exists_cyclicShiftSplit_finite`, applied three times, gives distinct places `v₁`, `v₂` different from `v` that split with cyclic shift action, and an auxiliary place `vaux` outside `{v, v₁, v₂}`.
3. *Reference class over `F`.* `exists_unitaryPresentation_localComponent_equiv` (in `Langlands/Automorphic/Unramified/CyclicReferenceLift.lean`) gives `T₀` with unitary central character and a presentation `D₀` at universe `0` with irreducible admissible components. Its components at `v₁` and `v₂` are supercuspidal and its component at `v` is equivalent to `R`.
4. *Cyclic lift.* Apply the hypothesis `CuspidalCyclicBaseChangeLiftAnyDegreeStatement.{0, 0, 0}` to `F`, `E`, `σ₀`, `l = [E : F]`, `T₀`, `D₀`, `v₁`, `v₂`. It gives `U` and a presentation `Q` at universe `0`. The proof uses the following clauses of that statement:
   - existence of `U` and `Q`;
   - clause 1, unitary central character of `U`;
   - clause 2, the arithmetic weak base change of spectral systems;
   - clause 5 at the place `v`, which has one place `w` above it, read as `IsLiftAtDistinguishedTensor w hw σ₀ [E : F]` for the components at `v` and `w`;
   - clause 6 at `w`, irreducibility and admissibility of the component of `Q`.

   Clauses 3 and 4 are not used. The universe parameters of the statement are all `0`: the fields are in `Type`, and both presentations are at universe `0`.
5. *Identification with `Ch`.* The automorphism `σ_S = galoisTransport S w a b hab τ_w` of `S.top` is not `1` (`galoisTransport_ne_one`). The certification of `Ch` at `σ_S` gives an admissible representation `τ` of `GL_{k+1}(S.top)` that is a σ-lift of `A'` and has supercuspidal support `Ch k π`. In particular `τ` is irreducible. `nonempty_equiv_of_isSigmaLift_uniquePlace` (in `Langlands/Automorphic/Unramified/UniquePlaceSigmaLiftIdentification.lean`) shows that the component of `Q` at `w`, pulled back along `GL_{k+1}(b)`, is equivalent to `τ`.
6. *Unitarity of `Ch k π`.* Let `χ` be the unitary central character of `U`. The component of `Q` at `w` has central character `χ_w` (`localComponent_hasCentralCharacter`). Through the equivalence of step 5, `τ` has central character `χ_w ∘ b`, of absolute value one. `CyclicPrimeStep.isUnitary_of_isSupercuspidalSupport` (in `Langlands/Correspondence/WeakCyclicBaseChangeSupportUnitarity.lean`) then shows that every class of `Ch k π` is unitary. This is where `IsWeakCyclicBaseChange S Ch` is used.
7. *Conclusion.* Put `T = T₀`, `ρF` the universe lift of `A'` and `ρE = τ`. `T` and `U` are unitarizable by `isUnitarizable_of_hasUnitaryCentralCharacter`. The weak base change of classes comes from clause 2 through `isWeakBaseChangeOf_isoClass_iff`, applied to the universe lifts of `D₀` and `Q`. The local components follow from `hasPadicLocalComponent_universeLift_of_mapEquiv`. The support of `ρF` is a singleton by `Classification.SegmentSocleDerivativesProof.isSupercuspidalSupport_singleton`.
