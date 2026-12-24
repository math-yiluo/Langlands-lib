# Transport between two pinned dual groups in one matrix L-group

The module `Langlands.Endoscopy.Cover.PinnedDualGroupTransport` compares two pinned dual groups
`D : PinnedDualGroup P b L` and `D' : PinnedDualGroup P b' L` in the same matrix L-group `L`.
The bases `b` and `b'` of the split pairing `P` may differ. The module shows the following.
The pinning of `D'` goes to the pinning of `D` under a pinned isomorphism `φ`. On complex
points, `φ` is conjugation by a matrix `g` of `L.dual`. When the two torus embeddings are
conjugate up to the Weyl group, `D'` is a transport of `D` in the sense of
`PinnedDualGroup.IsTransport` (module `Langlands.Endoscopy.Cover.PinnedDualGroupChange`).

## Declarations

- `exists_mem_weylGroup_coweightEquiv` (namespace `Langlands.Endoscopy.Cover`). Let
  `e : RootPairing.Equiv Q R.flip` identify a root pairing `Q` over `ℤ` with the flip of `R`,
  and let `w` lie in the Weyl group of `Q`. Then some `ω` in the Weyl group of `R` satisfies
  `ω.coweightEquiv y = e.weightEquiv (w.weightEquiv (e.weightEquiv.symm y))` for all
  coweights `y` of `R`.

  The proof is induction over the generators of the Weyl group
  (`RootPairing.weylGroup.induction`). A reflection `s_a` of `Q` is conjugated to the
  reflection of `R.flip` at `e.indexEquiv a`
  (`RootPairing.Equiv.weightEquiv_reflection`). That map is the coreflection of `R`, which is
  the coweight action of the reflection of `R` at `e.indexEquiv a`. Weights transform
  covariantly and coweights contravariantly, so the product `x z` corresponds to
  `ω_z ω_x`.
- `PinnedDualGroup.map_innerIso` applies `Langlands.GroupScheme.rationalPoints_map_innerIso_hom`
  to `D.group`. On complex points, `D.group.innerIso x` acts by `h ↦ x h x⁻¹`.
- `PinnedDualGroup.matrix_innerIso`: the matrix of `x h x⁻¹` is
  `D.matrix x * D.matrix h * (D.matrix x)⁻¹`.
- `PinnedDualGroup.exists_pinnedIso_inner D D'` gives a complex point `x` of `D.group` and a
  pinned isomorphism `f : D'.pinning.Iso D.pinning` with
  `f.groupIso = groupIso D D' ≪≫ D.group.innerIso x`. The isomorphism
  `groupIso D D' : D'.group ≅ D.group` comes from
  `Langlands.Endoscopy.Cover.PinnedDualGroupSchemeIso`.

  The proof runs as follows.
  1. `SplitPinning.exists_inner_comp_based` corrects `groupIso D D'` by an inner automorphism
     `g₁`. The result carries the torus of `D'` to that of `D` and induces a based equivalence
     `e` of root data.
  2. The pinned isomorphism theorem `pinnedIsomorphism` lifts `e` to a pinned isomorphism `f`.
     `IsSplitTorus.iso_ext_of_character_congr` shows that `f` has the same torus
     isomorphism.
  3. Comparing `f` with the corrected isomorphism gives an automorphism of `D.group` that
     fixes the pinned torus. By `SplitPinning.exists_eq_rootScalingIso`, it is a simple-root
     scaling.
  4. The adjoint quotient `adjointQuotientExistence` and the lifting of rational points
     along it (`exists_rationalPointLift`, over the algebraically closed field `ℂ`) show that
     the scaling is inner, by a complex point `x₂`
     (`SplitPinning.innerAction_basePointIso_rootScaling`,
     `SplitPinning.innerAction_basePointIso_lift`).
  5. The point is `x = x₂ g₁`.
- `PinnedDualGroup.exists_matrix_eq_conj D D'` gives `g : L.dual` and a pinned isomorphism `f`
  with `D'.matrix h = g * D.matrix (f h) * g⁻¹` for every complex point `h` of `D'.group`.
  The matrix `g` is `(D.matrix x)⁻¹` for the point `x` of `exists_pinnedIso_inner`. The
  identity follows from `matrix_innerIso` and `matrix_groupIso_hom`.
- `PinnedDualGroup.exists_isTransport D D' hg₀`. Assume that
  `D'.torusEmbedding t = g₀ * D.torusEmbedding (weylOnDual P ω₀ t) * g₀⁻¹` for all `t`, for
  some `g₀ : L.dual` and some Weyl element `ω₀` of `P`. Then there are `g`, `ω` and `φ` with
  `IsTransport D D' g ω φ`.

  The proof takes `g` and `φ = f` from `exists_matrix_eq_conj`, which give the field
  `matrix_eq`. It remains to find `ω` for the field `datum_eq`.
  1. Let `x` be the complex point of `D.group` with matrix `g⁻¹ g₀`. Compare the hypothesis
     with `matrix_eq` on the torus, using `SplitPinning.Iso.map_inclusion`. The result is
     `x · i(t_D(ω₀ t)) · x⁻¹ = i(φ_T(t_{D'}(t)))`. Here `i` is the torus inclusion of the
     pinning of `D`, `t_D` and `t_{D'}` are the maps `torusPoint`, and `φ_T` is the torus
     isomorphism of `f`.
  2. Every complex point of the torus of `D` has both forms `t_D(ω₀ t)` and `φ_T(t_{D'}(t))`.
     `PinnedDualGroup.torusPoint_surjective` gives surjectivity of `torusPoint`,
     `weylOnDual P ω₀` is invertible, and `φ_T` is an isomorphism. So conjugation by `x`
     preserves the complex points of the torus. Over the infinite field `ℂ`,
     `normalizerPointsInfiniteField` then puts `x` in `normalizerPoints`. That is, `x` acts on
     the torus through an automorphism `ρ` (`IsNormalizingPoint`).
  3. `StarActionIndependence.exists_weyl_of_isNormalizingPoint` gives an element `w` of the
     Weyl group of the root datum of the pinning of `D` with `w χ = ρ⁻¹ ≫ χ` on characters.
     So `ρ ≫ χ = w⁻¹ χ`.
  4. `exists_mem_weylGroup_coweightEquiv`, applied to `D.datum` and `w⁻¹`, gives `ω₁` in the
     Weyl group of `P` with `D.datum (w⁻¹ χ) = ω₁^∨ (D.datum χ)`.
  5. Steps 1 and 2 give `φ_T(t_{D'}(t)) = ρ(t_D(ω₀ t))`. Evaluate a character `χ` of the
     torus of `D` on both sides with `characterValues_map_groupHom` and the fields
     `characterValues_torusPoint`. This shows that `t` takes the same value at
     `D'.datum (φ_T ≫ χ)` and at `ω₀^∨ (ω₁^∨ (D.datum χ))`. That value is the value of `t`
     at `(ω₁ ω₀)^∨ (D.datum χ)`. The points of `Hom(Y, ℂ^×)` separate the cocharacters
     (`TransferFactor.DualTits.eq_of_forall_dual`), so `datum_eq` holds with `ω = ω₁ ω₀`.

## Mathematical role

Langlands–Shelstad, *On the definition of transfer factors* (Math. Ann. 278, 1987), §2.6.1,
compares two Γ-splittings of the dual group. This module supplies the part of that comparison
that does not involve the Weil group. Any two pinnings of the dual group are conjugate, through
a pinned isomorphism that is inner on complex points. The induced identifications of the dual
torus with `Hom(Y, ℂ^×)` differ by a Weyl element when the two torus embeddings are conjugate
up to the Weyl group. The converse is `PinnedDualGroup.IsTransport.torusEmbedding_eq`. Without that hypothesis the two fields `datum` may differ by
an automorphism of `P` outside the Weyl group, such as a diagram automorphism.
The module does not choose the conjugator `g` to commute with a Weil section. That stronger
conclusion is the statement `PinnedDualGroup.SplittingConjugacyStatement`.
