# Galois levels of the étale fundamental group of a connected affine scheme

`Langlands/AlgebraicGeometry/FiniteEtaleGaloisLevels.lean`, namespace
`Langlands.FiniteEtaleGalois`.

Let `Z` be a connected scheme with a geometric point `z : Spec Ω ⟶ Z` (`Ω` separably closed),
and let `π₁(Z, z) = Aut (fiber z)` be the automorphism group of the fibre functor of the Galois
category `Z.FiniteEtale` of finite étale `Z`-schemes (Mathlib's `PreGaloisCategory`, with the
fibre functor `Scheme.FiniteEtale.fiber z` of the WeilConjectures package). This file turns
the pointed Galois objects of `Z.FiniteEtale` into a system of finite quotients of `π₁(Z, z)`,
each acting on a ring of functions, and checks that for `Z` affine on which a prime `p`
vanishes this system satisfies the hypotheses of the Artin–Schreier descent of
`Langlands/Cohomology/ArtinSchreierContinuousVanishing.lean`. The result is the vanishing of the
continuous cohomology `Hⁿ(π₁(Z, z), 𝔽_p)` with trivial coefficients for `n ≥ 2`, which is part
of Katz, *Local-to-global extensions of representations of fundamental groups* (Ann. Inst.
Fourier 36, 1986), Lemma (1.4.3), p. 79. Katz proves it in (1.4.6), pp. 80–81, through the
direct limit of the Hochschild–Serre spectral sequences of the finite connected Galois covers
of `Z`. The proof here is instead a cochain-level adaptation of Serre's argument for a field
(*Galois Cohomology*, II.2.2, Proposition 3, p. 75: the Artin–Schreier sequence and the additive
acyclicity of a separable closure), carried out at the finite Galois levels.

## Declarations

General facts:

- `eq_zero_or_eq_one_of_isIdempotentElem`: on a connected scheme the only idempotent global
  sections are `0` and `1`.

The action on functions (`Y` a scheme, `P : Y.FiniteEtale`):

- `autRingEquiv σ`, for `σ : Aut P`: the ring automorphism `σ^*` of `Γ(P, ⊤)`, pullback of
  functions along `σ` (`autRingEquiv_apply`).
- `autRingHom P : (Aut P)ᵐᵒᵖ →* RingAut Γ(P, ⊤)`, `op σ ↦ σ^*`; pullback is contravariant, so
  the opposite group acts on the left.
- `mulSemiringAction P` (a local instance): the resulting action of `(Aut P)ᵐᵒᵖ` on `Γ(P, ⊤)`,
  with `op σ • b = σ^* b` (`smul_def`).
- `structureRingHom P : Γ(Y, ⊤) →+* Γ(P, ⊤)`, pullback along the structure morphism
  (`structureRingHom_apply`); `smul_structureRingHom`: automorphisms fix these functions.
- `isAffine_left`: over an affine base, the total space of `P` is affine.
- `eq_one_of_smul_eq`: over an affine base, an element of `(Aut P)ᵐᵒᵖ` acting trivially on
  `Γ(P, ⊤)` is `1`.
- `nontrivial_of_isConnected`, `charP_of_isConnected`: for `Y` connected and `P` connected,
  `Γ(P, ⊤)` is a nonzero ring, of characteristic `p` when `p = 0` in `Γ(Y, ⊤)`.
- `exists_sum_smul_eq_one_of_isConnected`: for `Y` connected affine and `P` connected, some
  `t : Γ(P, ⊤)` has `∑ σ : (Aut P)ᵐᵒᵖ, σ • t = 1`.

Artin–Schreier covers:

- `pow_sub_pullback_snd_appTop`: if a ring map `φ : Γ(U, ⊤) ⟶ R` sends `t` to `r ^ p - r`, then
  `t` pulled back to the base change of `Spec R ⟶ Spec Γ(U, ⊤)` along `U ⟶ Spec Γ(U, ⊤)` is
  `ω ^ p - ω`, with `ω` the pullback of `r`.
- `exists_finite_etale_surjective_pow_sub_eq`: on a scheme `U` with `p = 0` in `Γ(U, ⊤)`, every
  `t : Γ(U, ⊤)` becomes of the form `ω ^ p - ω` after pullback along some finite, étale and
  surjective morphism `V ⟶ U`.

Levels (`Z` connected, `z` a geometric point):

- `levelHom z A : Aut (fiber z) →* (Aut A.obj)ᵐᵒᵖ`, for a pointed Galois object `A`: the
  composite of Mathlib's `autMulEquivAutGalois` and the projection `AutGalois.π` to the
  automorphisms of `A`. `fiber_map_levelHom`: the automorphism `levelHom z A σ` of `A` moves the
  point of `A` as `σ` does.
- `levelHom_surjective`; `mem_ker_levelHom`: the kernel of `levelHom z A` is the stabilizer of
  the point of `A`; `isOpen_ker_levelHom`: this kernel is open;
  `exists_ker_levelHom_le`: every open normal subgroup of `π₁(Z, z)` contains the kernel of some
  `levelHom z A`.
- `exists_level_root`: for `Z` affine with `p = 0` in `Γ(Z, ⊤)`, every `b : Γ(A, ⊤)` becomes
  `r ^ p - r` after pullback along a morphism of pointed Galois objects `A' ⟶ A`, the kernel of
  `levelHom z A'` lies in that of `levelHom z A`, and pullback along `A' ⟶ A` intertwines the
  actions of `π₁(Z, z)` through the two levels.
- `subsingleton_continuousCohomology_fiber`: for `Z` connected affine with `p = 0` in
  `Γ(Z, ⊤)` and every `n`,
  `continuousCohomology.{0, u + 1, 0} (n + 2) (TopRep.of (ContRepresentation.trivial (ZMod p)
  (Aut (fiber z)) (ULift.{u + 1} (ZMod p))))` is a subsingleton.

## Proofs

`eq_zero_or_eq_one_of_isIdempotentElem`. The basic open set of an idempotent is clopen
(`Scheme.isClopen_basicOpen_of_isIdempotentElem`), hence empty or everything; an idempotent is
determined by its basic open set (`Scheme.eq_of_basicOpen_eq_of_isIdempotentElem`), and the
basic open sets of `0` and `1` are `⊥` and `⊤`.

`smul_structureRingHom`. An automorphism of `P` commutes with the structure morphism to `Y`.

`isAffine_left`. A finite morphism is affine, so its source is affine over an affine target
(`isAffine_of_isAffineHom`).

`eq_one_of_smul_eq`. Over an affine base `P` is affine, so a morphism of its total space that
acts as the identity on global sections is the identity (`ext_of_isAffine`); a morphism of
finite étale `Y`-schemes is determined by the morphism of total spaces
(`Scheme.FiniteEtale.hom_ext`), so the automorphism is trivial.

`nontrivial_of_isConnected`, `charP_of_isConnected`. A connected object of `Y.FiniteEtale` has
connected, hence nonempty, total space (`Scheme.FiniteEtale.connectedSpace_of_isConnected`),
so its ring of global sections is nonzero (`Scheme.component_nontrivial`); the prime `p` maps
to `0` along `structureRingHom P`, so `CharP.charP_iff_prime_eq_zero` applies.

`exists_sum_smul_eq_one_of_isConnected`. The structure morphism of `P` is étale between affine
schemes, so `Γ(Y, ⊤) → Γ(P, ⊤)` is an étale ring map (`HasRingHomProperty.appTop`); an étale
algebra is formally unramified and of finite presentation, hence essentially of finite type,
as `exists_sum_smul_eq_one` requires (Mathlib's instances). The
action of `(Aut P)ᵐᵒᵖ` is by `Γ(Y, ⊤)`-algebra automorphisms (`smul_structureRingHom`). It is
faithful (`eq_one_of_smul_eq`), and `Γ(P, ⊤)` has no idempotents other than `0` and `1`, `P`
being connected. `Langlands.ConnectedRing.exists_sum_smul_eq_one` gives the element.

`pow_sub_pullback_snd_appTop`. The global sections of the base change are computed by
`Scheme.pullback_fst_toSpecΓ_appTop`: the pullback of `t` is the pullback of `φ t` along the
second projection; then substitute `φ t = r ^ p - r`.

`exists_finite_etale_surjective_pow_sub_eq`. This follows
`Scheme.exists_etale_surjective_pow_sub_eq_appTop` of the WeilConjectures package (file
`WeilConjectures/AlgebraicGeometry/Sites/ArtinSchreier.lean`) and adds finiteness. Let
`φ : Γ(U, ⊤) → Γ(U, ⊤)[y]/(yᵖ - y - t)`. The algebra is étale, being the standard étale algebra
of `(yᵖ - y - t, 1)` (`Scheme.standardEtalePairArtinSchreierRingEquiv`); it is finite, since
`yᵖ - y - t` is monic (`Polynomial.Monic.finite_adjoinRoot`); and it is faithfully flat, since
the polynomial is monic of degree `p ≠ 0` (`AdjoinRoot.faithfullyFlat_of_monic`), so `Spec φ`
is surjective. The base change `pullback.fst U.toSpecΓ (Spec.map φ)` is then finite, étale and
surjective, and the class of the variable is a root by `pow_sub_pullback_snd_appTop`.

`levelHom_surjective` is `AutGalois.π_surjective`. `mem_ker_levelHom`: by `fiber_map_levelHom`
(that is, `autMulEquivAutGalois_π`), `σ` fixes the point of `A` if and only if
`levelHom z A σ` fixes it, and an automorphism of the connected object `A` fixing a point of
its fibre is the identity (`evaluation_aut_injective_of_isConnected`). `isOpen_ker_levelHom`:
stabilizers of points of fibres are open in the topology of `Aut (fiber z)`
(`stabilizer_isOpen`). `exists_ker_levelHom_le`: these stabilizers form a basis of
neighbourhoods of `1` (`nhds_one_has_basis_stabilizers`), and an open subgroup is a
neighbourhood of `1`.

`exists_level_root`. Since `A` is affine with `p = 0` on it,
`exists_finite_etale_surjective_pow_sub_eq` gives a finite étale surjective `g : V ⟶ A` and
`ω` with `ω ^ p - ω = g^* b`. The composite `V ⟶ A ⟶ Z` is a finite étale `Z`-scheme `P'` with a
morphism `π' : P' ⟶ A`. As `g` is surjective, the point of `A` lifts to a point `a'` of the fibre
of `P'` (`Scheme.FiniteEtale.surjective_fiber_map_of_surjective`), and a Galois object `B` with
a morphism `h : B ⟶ P'` and a point over `a'` exists (`exists_hom_from_galois_of_fiber`). Put
`A' = B` with this point and `k = h ≫ π'`, a morphism of pointed objects. For each `σ`, the two
morphisms `levelHom z A' σ ≫ k` and `k ≫ levelHom z A σ` of the connected object `A'` agree at
the point of `A'` (by `fiber_map_levelHom` and the naturality of the action of `Aut (fiber z)`
on fibres), so they are equal (`evaluation_injective_of_isConnected`). Applying `k^*` gives the
compatibility of the actions; the same naturality shows that the stabilizer of the point of
`A'` fixes the point of `A`, that is, the inclusion of kernels; and `h^* ω` is the required
root of `r ^ p - r = k^* b`.

`subsingleton_continuousCohomology_fiber`. Apply
`Langlands.HomogeneousCochain.subsingleton_continuousCohomology_of_artinSchreier` to the
levels `levelHom z A`, indexed by the pointed Galois objects `A`, with the rings
`B A = Γ(A, ⊤)` and the actions above. Each `(Aut A)ᵐᵒᵖ` is finite (`Aut` of a connected object
of a Galois category is finite), each `Γ(A, ⊤)` has characteristic `p`
(`charP_of_isConnected`), and the hypotheses are, in order, `levelHom_surjective`,
`exists_sum_smul_eq_one_of_isConnected` (trace one),
`Langlands.ConnectedRing.exists_castHom_eq_of_pow_eq_self` (the solutions of `b ^ p = b` are
constants, `Γ(A, ⊤)` having only the idempotents `0` and `1`), `exists_level_root`,
`isOpen_ker_levelHom` and `exists_ker_levelHom_le`. The group `Aut (fiber z)` is compact and
totally disconnected by Mathlib's instances on the automorphism group of a fibre functor.
