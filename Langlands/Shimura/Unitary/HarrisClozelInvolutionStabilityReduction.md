# Clozel's involution stability from strong multiplicity one

This module states and proves the implication

`HarrisClozelInvolutionStabilityReductionStatement :=
  DivisionStrongMultiplicityOneStatement → HarrisClozelInvolutionStabilityStatement`

(namespace `Langlands.Shimura.HarrisClozel`), proved as
`harrisClozelInvolutionStabilityReduction`.

- The premise `DivisionStrongMultiplicityOneStatement` (module
  `Langlands.Shimura.Unitary.DivisionStrongMultiplicityOneStatement`) is
  strong multiplicity one for the unit group of a central division algebra
  over a totally complex number field (Badulescu 2008, Theorem 5.1(c), with
  Flath's factorization): two closed irreducible summands of the canonical
  `L²([G])` whose finite local constituents are isomorphic outside a finite
  set of finite places are isometrically equivalent.
- The conclusion `HarrisClozelInvolutionStabilityStatement` (module
  `Langlands.Shimura.Unitary.HarrisClozelInvolutionStabilityStatement`) is
  Clozel 1991, Corollary 3.4 (p. 108), for the Harris division transfer: a
  closed irreducible summand `T` of `L²([G])`, `G` the unit group of a CM
  division datum `D`, whose finite constituents at almost all places match in
  matrix charts the local components of a conjugate self-dual cuspidal
  representation `π` of `GL_{r+1}` over `E`, satisfies `IsInvolutionStable D T`:
  `T ∘ θ ≅ T` isometrically, `θ = divisionAdelicInvolution D`.

This module does not prove the premise; it proves only the implication.

## Proof

The argument is Clozel's proof of Corollary 3.4: the involution moves the
local component at a place to the conjugate place, where conjugate
self-duality and the Gelfand–Kazhdan theorem identify it with the original
component, and strong multiplicity one concludes. Since strong multiplicity
one is used in its isometric form, multiplicity one is not needed separately.

`isInvolutionStable_of_strongMultiplicityOne` carries the argument, in the
setting of the target statement.

1. `A` is nontrivial since `finrank_E A = (r + 1)²` is positive. Let
   `θ = divisionAdelicInvolutionContinuous D`. It preserves `A_G G(E)`
   (`divisionAdelicInvolution_mem_canonicalRationalSubgroup_iff`, using that
   `D` is a division datum) and `θ ∘ θ = id`
   (`divisionAdelicInvolution_involutive`); both from the module
   `Langlands.Shimura.Unitary.DivisionAdelicInvolutionRational`.
2. Pullback along `θ` is a unitary operator `U` of `L²([G])` with
   `U ∘ R(θ g) = R(g) ∘ U` (`canonicalL2Automorphism`,
   `canonicalL2Automorphism_rightAction`). Its image `T' = U(T)` is closed
   irreducible, and `U` restricts to an isometric equivalence
   `V : T ∘ θ ≅ T'` (`Subrepresentation.mapIsometry`,
   `isClosedIrreducible_mapIsometry`, `mapIsometryEquiv`,
   `isometry_mapIsometryEquiv`; module
   `Langlands.Shimura.Unitary.CanonicalL2Automorphism`).
3. Local step (`isFiniteConstituent_conjFinitePlace_of_equiv`). Let `bad` be
   the exceptional set of the hypothesis. Take a finite place `p` with `p` and
   `q = c(p)` outside `bad`, with local constituents `τ_p`, `τ_q` of `T`
   matching `π_p`, `π_q` in charts. Then:
   - `nonempty_equiv_localComponent_cmConjugation` gives `π_p ∘ α ≅ π_q ∘ ι`.
     It is `Langlands.Global.Harris.nonempty_equiv_localComponent_conjPlace`
     (module `Langlands.Automorphic.HarrisConjPlaceInverseTranspose`), stated
     there for `fieldConj E`, transported to `cmConjugation E₀ E` by
     `cmConjugation_toRingEquiv_eq_fieldConj` (the two automorphisms of `E`
     coincide), via the auxiliary `nonempty_equiv_localComponent_of_eq_fieldConj`.
     Its local inputs, irreducibility of `π_p` and `π_q` and admissibility of
     `π_q`, come from the hypothesis on `P`.
   - `nonempty_equiv_comp_divisionLocalInvolution` (module
     `Langlands.Shimura.Unitary.DivisionLocalInvolutionTransfer`) gives
     `τ_p ∘ θ_p ≅ τ_q`.
   - `isFiniteConstituent_of_equiv_comp` then shows that `τ_q` is a local
     constituent of `T'` at `q`: composing the embedding `τ_p → T` along
     `ofPlace p` with `τ_q ≅ τ_p ∘ θ_p` and `V`, and using
     `θ (ofPlace q g) = ofPlace p (θ_p g)` (`divisionAdelicInvolution_ofPlace`),
     gives an injective intertwining map from `τ_q` into `T'` restricted along
     `ofPlace q`. Irreducibility and admissibility of `τ_q` come from its being
     a constituent of `T`.
4. Let `bad' = bad ∪ c(bad)`. For `q ∉ bad'`, put `p = c(q)`; then `q = c(p)`
   (`conjFinitePlace_conjFinitePlace`), and `p`, `q ∉ bad`. By step 3, `τ_q`
   is a local constituent at `q` of both `T'` and `T`. The premise, applied to
   `T'` and `T` with the exceptional set `bad'`, gives an isometric equivalence
   `W : T' ≅ T`, and `W ∘ V : T ∘ θ ≅ T` is isometric.

`harrisClozelInvolutionStabilityReduction` introduces the data of the target
statement, takes `FiniteDimensional E A` from `D.finite`, and applies
`isInvolutionStable_of_strongMultiplicityOne`.

The main theorem uses `maxRecDepth 20000` and `maxHeartbeats 1000000` for
elaboration.

## Sources

- Clozel 1991, *Représentations galoisiennes associées aux représentations
  automorphes autoduales de GL(n)*, Publ. Math. IHÉS 73, §3.1,
  Corollaire 3.4 and its proof, printed p. 108.
- Badulescu 2008, *Global Jacquet–Langlands correspondence, multiplicity one
  and classification of automorphic representations*, Theorem 5.1(c),
  printed p. 413, through the premise.
