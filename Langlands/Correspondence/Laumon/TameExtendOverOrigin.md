# Tame covers with `p`-group monodromy above a Kummer level extend over the origin

Katz (1986), Lemma (1.3.2), pp. 74–75, characterizes the special coverings of `𝔾_m` over a
field `K` of characteristic exponent `p` (tame at zero, with geometric monodromy group having a
unique `p`-Sylow subgroup) as the coverings whose inverse image under the `N`-th power map, for
some `N ≥ 1` prime to `p`, and a finite Galois extension of constants `K'/K` extends to a finite
étale covering of the affine line with `p`-group monodromy (conditions 4) and 8) of the lemma);
the proof of Main Theorem (1.4.1), p. 77, works with these extensions. The extension over the
origin rests on the following fact: a covering that is tame at the origin and has `p`-group
monodromy is unramified there, because its inertia at the origin acts through a group that is at
once of order prime to `p` and a `p`-group.

The module `Langlands.Correspondence.Laumon.TameExtendOverOrigin` proves this fact, and the
resulting extension, in the Library's setting. Let `k` be a finite field of characteristic
`p = ringChar k`, `k'` a finite separable extension of `k`, `n` an integer with `(n : k') ≠ 0`,
`e` an end and
`q = kummerConstantMap k k' n e : gmOpen k' ⟶ gmOpen k` the Kummer and constant-extension map
(`Langlands.Correspondence.Laumon.KummerConstantMap`), which pulls the coordinate `x` of `𝔾_m,k`
back to `x' ^ (-ε n)`, `ε = e.coordinateExponent`. Write
`jG = gmToSpecPolynomial k' : gmOpen k' ⟶ Spec k'[X]` for the open immersion of
`Langlands.Correspondence.Laumon.ExtendOverOrigin`. The main theorem is
`exists_hasPGroupMonodromy_fiberKernel_pullback_eq`: if a finite étale cover `E` of `𝔾_m,k` is
tame at `e.opposite` and `q^* E` has `p`-group monodromy at a geometric point `y₀` of `𝔾_m,k'`,
then there is a finite étale cover `Z` of `Spec k'[X]` with `p`-group monodromy at `y₀ ≫ jG`
such that the automorphisms of the fibre functor at `y₀` acting trivially on the fibre of
`jG^* Z` are those acting trivially on the fibre of `q^* E`.

The proof is derived and follows no particular source: it combines the extension criterion of
`Langlands.Correspondence.Laumon.ExtendOverOrigin` (which rests on weil-conjectures's
`exists_pullback_toOpen_iso_of_forall_inertia`), the comparison of inertia groups of
`Langlands.Correspondence.Laumon.EndInertiaBridge`, the tame exponent of
`Langlands.Correspondence.Laumon.EndTameGalois` and the transport of automorphisms of fibre
functors of `Langlands.Correspondence.Laumon.FiberAutomorphismTransport`.

## Statements on Galois categories and fundamental groups

Here `fiberKernel F X` is the subgroup of the automorphisms of a functor `F` to finite sets
acting trivially on `F.obj X` (`Langlands.CategoryTheory.Galois.FiberActionKernel`).

- `mem_of_pow_mem_of_coprime`: in a group, if `g ^ a` and `g ^ b` lie in a subgroup `H` and `a`,
  `b` are coprime natural numbers, then `g ∈ H`.
- `exists_isConnected_fiberKernel_eq`: for a fibre functor `F` of a Galois category and an object
  `E`, there is a connected object `X` with `fiberKernel F X = fiberKernel F E`.
- `fiberKernel_eq_of_iso`: for a functor `F` from a category to finite sets and an isomorphism
  `X ≅ Y`, `fiberKernel F X = fiberKernel F Y`.
- `exists_pow_mem_fiberKernel_of_forall`: let `F`, `F'` be fibre functors of a Galois category
  with values in the finite sets of the universe of its morphisms, `X` an object and `p : ℕ`. If
  every automorphism `g` of `F` has a power `g ^ p ^ m` in `fiberKernel F X`, then every
  automorphism `g'` of `F'` has a power `g' ^ p ^ m` in `fiberKernel F' X`.

For the next statements `f : X ⟶ Y` is a morphism of schemes in a universe `u`, `Ω` a
separably closed field in `Type u` and `y : Spec Ω ⟶ X`; `fiber y` is weil-conjectures's fibre
functor on finite étale covers and `pullbackPathHom f y : Aut (fiber y) →* Aut (fiber (y ≫ f))`
its homomorphism of automorphism groups.

- `mem_fiberKernel_pullback_iff`: an automorphism `a` of `fiber y` lies in
  `fiberKernel (fiber y) (f^* P)` if and only if `pullbackPathHom f y a` lies in
  `fiberKernel (fiber (y ≫ f)) P`, for every finite étale cover `P` of `Y`.
- `pullbackPathHom_surjective_of_isOpenImmersion`: for an open immersion `j : U ⟶ Y` with `U`
  and `Y` connected and `Y` regular and locally noetherian, and `b : Spec Ω ⟶ U`, the
  homomorphism `pullbackPathHom j b` is surjective.
- `hasPGroupMonodromy_iff`: a finite étale cover `E` of `X` has `p`-group monodromy at `y`
  (`HasPGroupMonodromy p y E`, `Langlands.Correspondence.Laumon.ProPCoverComparison`) if and only
  if every automorphism `g` of `fiber y` has a power `g ^ p ^ m` in `fiberKernel (fiber y) E`.
- `hasPGroupMonodromy_of_hasPGroupMonodromy`: for `X` connected and a second geometric point
  `y' : Spec Ω' ⟶ X`, `Ω'` separably closed in `Type u`, `HasPGroupMonodromy p y E` implies
  `HasPGroupMonodromy p y' E`.
- `ActRel.pow`: if automorphisms `b`, `b'` of the fibre functors at two geometric points of `Y`
  are related along `ψ : Ω →+* Ω'` (`ActRel ψ b b'`,
  `Langlands.Correspondence.Laumon.FiberAutomorphismTransport`), then so are `b ^ m` and
  `b' ^ m`.
- `fiberAutOfRingEquiv s σ h`: for `s : Spec Ω ⟶ Y`, a ring automorphism `σ` of `Ω` and a proof
  `h` of `Spec σ ≫ s = s`, the automorphism of `fiber s` given by weil-conjectures's
  `fiberPrecompIso`; `fiberAutOfRingEquiv_smul_left`: it sends a point `z` of a fibre to the
  point with underlying morphism `Spec σ ≫ z`.

## Statements at an end

Write `K = endField k`, `Ω = endGenericClosure k`, `Ω̄ = AlgebraicClosure Ω`,
`ι = endClosureInclusion k : Ω →+* Ω̄` and `t` for the image in `Ω` of the uniformizer
`endUniformizer k .zero`.

- `FourierEnd.coordinateExponent_opposite`: `e.opposite.coordinateExponent = -e.coordinateExponent`.
- `actRel_pullbackPathHom_gmLocalMonodromy` (`k` any field): let `f : X ⟶ gmOpen k` be a
  morphism, `y : Spec Ω ⟶ X`, `σ` a ring automorphism of `Ω`, `τ` an element of `Gal(Ω/K)` with
  `τ x = σ x` for all `x`, and `α` an automorphism of `fiber y` such that `α • z` has underlying
  morphism `Spec σ ≫ z` for every point `z` of every fibre. Then, for every end `e₀`,
  `ActRel ι (pullbackPathHom f y α) (gmLocalMonodromy k e₀ τ)`.
- `gmEndPoint_opposite_eq` (`k`, `k'` any fields with `k'` an algebra over `k`, `n : ℕ`): let
  `c : k' →+* Ω` restrict on `k` to the constants and `ϖ` be a unit of `Ω` with `ϖ ^ n = t`. Then
  `gmEndPoint k e.opposite = Spec ι ≫ gmSpecHom c ϖ ≫ kummerConstantMap k k' n e`.
- `exists_pullback_gmToSpecPolynomial_iso_of_valuation`: let `k'` be a perfect field, `Ω` a
  separably closed field in the same universe, `v` a valuation of `Ω` with values in `ℝ≥0`,
  `c : k' →+* Ω` with `v (c a) = 1` for `a ≠ 0`, and `ϖ` a unit of `Ω` with `v ϖ < 1`; let
  `φ : k'[X] →+* Ω` be the evaluation at `ϖ` over `c`, and assume that every element of `Ω` is a
  root of a polynomial over `k'[X]` whose image under `φ` is separable. Let `Z` be a connected
  finite étale cover of `gmOpen k'` such that every ring automorphism `σ` of `Ω` with `σ ∘ φ = φ`
  and `v (σ b - b) < 1` for all `b` integral over the image of `φ` satisfies
  `Spec σ ≫ t = t` for the underlying morphisms `t` of the points of the fibre of `Z` at
  `gmSpecHom c ϖ`. Then `Z` is isomorphic to `jG^* Z'` for a finite étale cover `Z'` of
  `Spec k'[X]`.
- `exists_aut_mem_fiberKernel_of_inertia`: let `k` be a finite field, `k'` a finite extension
  of `k`, `n ≠ 0`, `c : k' →+* Ω` restricting to the constants on `k`, `ϖ` a unit of `Ω` with
  `ϖ ^ n = t`, and `y = gmSpecHom c ϖ`. Let `E` be a finite étale cover of `gmOpen k`, tame at
  `e.opposite`, such that every automorphism `g` of `fiber y` has a power `g ^ p ^ m` in
  `fiberKernel (fiber y) (q^* E)`. Let `σ` be a ring automorphism of `Ω` fixing the image of the
  evaluation `φ : k'[X] →+* Ω` at `ϖ` over `c`, with `endClosureValuation k (σ b - b) < 1` for
  every `b` integral over the image of `φ`. Then there is an automorphism `α` of `fiber y` in
  `fiberKernel (fiber y) (q^* E)` such that `α • z` has underlying morphism `Spec σ ≫ z` for
  every point `z` of every fibre at `y`.
- `isRegular_spec_polynomial`: for a field `k'`, the scheme `Spec k'[X]` is regular.
- `exists_hasPGroupMonodromy_fiberKernel_pullback_eq`: the main theorem, as stated in the
  introduction; `y₀ : Spec Ω₀ ⟶ gmOpen k'` is any geometric point with `Ω₀` separably closed in
  `Type u`, and the hypotheses on `k'` and `n` are the instances `Module.Finite k k'`,
  `Algebra.IsSeparable k k'` and `NeZero (n : k')`.

## Proofs

- `mem_of_pow_mem_of_coprime`: Bézout's identity `1 = a u + b v` in `ℤ` (`Nat.gcd_eq_gcd_ab`)
  gives `g = (g ^ a) ^ u (g ^ b) ^ v`.
- `exists_isConnected_fiberKernel_eq`: the kernel of the action on `F.obj E` is the kernel of
  the homomorphism from `Aut F` onto its image in the permutations of `F.obj E`, a finite group,
  and is open (`isOpen_fiberKernel`). By `exists_stabilizer_eq_comap`
  (`Langlands.Correspondence.Laumon.CoverStabilizer`) there are an object `Z` and a point `z` of
  its fibre whose stabilizer is that kernel. Let `Y` be the connected component of `Z` whose
  fibre contains `z` (Mathlib's `fiber_in_connected_component`), with point `y` over `z`; the
  stabilizer of `y` is the stabilizer of `z`, because `Y → Z` is a monomorphism. An automorphism
  acting trivially on `F.obj Y` fixes `y`. Conversely, `Aut F` acts transitively on `F.obj Y`,
  and an element of the normal subgroup `fiberKernel F E` fixes `g • y` because its conjugate by
  `g` fixes `y`.
- `fiberKernel_eq_of_iso`: the map `F.map i.hom` is surjective and commutes with the action.
- `exists_pow_mem_fiberKernel_of_forall`: choose an isomorphism `θ : F ≅ F'`
  (weil-conjectures's `nonempty_iso_of_fiberFunctor`). Conjugation by `θ` is an isomorphism of
  groups `Aut F ≃* Aut F'` (`Iso.conjAut`) that maps `fiberKernel F X` into `fiberKernel F' X`,
  because the conjugate of `a` acts on `F'.obj X` as `θ ∘ a ∘ θ⁻¹`.
- `mem_fiberKernel_pullback_iff`: the identification `pullbackFiberIso f y` of the fibre of
  `f^* P` at `y` with the fibre of `P` at `y ≫ f` is a bijection intertwining `a` and
  `pullbackPathHom f y a` (`pullbackPathHom_smul`,
  `Langlands.Correspondence.Laumon.ProPCoverEquivalence`).
- `pullbackPathHom_surjective_of_isOpenImmersion`: choose fundamental groups `G_U`, `G_Y` of the
  two fibre functors (weil-conjectures's `exists_isFundamentalGroup`); every automorphism of the
  fibre functor at `b ≫ j` is the action of an element of `G_Y`, which is the image of an element
  of `G_U` by weil-conjectures's `fundamentalGroupMap_surjective_of_isRegular`, and the action of
  the latter on the fibres at `b` is an automorphism mapped by `pullbackPathHom j b` to the given
  one (`fundamentalGroupMap_smul`).
- `hasPGroupMonodromy_iff`: by `isPGroup_range_toPermHom_iff`.
  `hasPGroupMonodromy_of_hasPGroupMonodromy` follows from it and
  `exists_pow_mem_fiberKernel_of_forall`.
- `ActRel.pow`: by induction from `ActRel.one` and `ActRel.mul`.
- `actRel_pullbackPathHom_gmLocalMonodromy`: let `z` be a point of the fibre of a cover `P` of
  `𝔾_m` at `y ≫ f` and `z'` the point `Spec ι ≫ z` of the fibre at `gmEndPoint k e₀`. The local
  monodromy of `τ` sends `z'` to `Spec τ̄ ≫ z'`, with `τ̄` the extension of `τ` to `Ω̄`
  (`gmLocalMonodromy_smul_left`), and `pullbackPathHom f y α` sends `z` to `Spec σ ≫ z`
  (`pullbackPathHom_smul_left` and the hypothesis on `α`). Since `τ̄ ∘ ι = ι ∘ σ`
  (`fieldGaloisLift_algebraMap`), `Spec τ̄ ≫ Spec ι = Spec ι ≫ Spec σ`.
- `gmEndPoint_opposite_eq`: by `gmEndPoint_eq_gmSpecHom`, `gmSpecHom_comp_kummerConstantMap`
  and `specMap_comp_gmSpecHom`, both sides are of the form `gmSpecHom _ _`; the constants agree
  by hypothesis, and the units agree because `(ι ϖ) ^ (-ε n) = (ι t) ^ (-ε)` is the image of the
  coordinate `t ^ (-ε)` of the end `e.opposite`.
- `exists_pullback_gmToSpecPolynomial_iso_of_valuation`: apply
  `exists_pullback_gmToSpecPolynomial_iso` to the ideal `valuationIdeal v c ϖ` of the elements of
  valuation less than `1` in the integral closure of the image of `φ`
  (`Langlands.Correspondence.Laumon.PolynomialValuationInertia`): it is maximal
  (`valuationIdeal_isMaximal`) and contains `ϖ`, and `φ` is injective
  (`eval₂RingHom_injective_of_valuation`).
- `exists_aut_mem_fiberKernel_of_inertia`: by
  `exists_mem_fixingSubgroup_endUnramifiedField_of_inertia`, `σ` is the underlying map of an
  element `τ` of the inertia group `(endUnramifiedField k).fixingSubgroup`. Since `σ` fixes the
  values of `c` and `ϖ`, `Spec σ ≫ y = y`, and `α = fiberAutOfRingEquiv y σ _` acts by
  precomposition with `Spec σ`. The subgroup `S` of the `τ'` whose local monodromy at
  `e.opposite` acts trivially on the fibre of `E` is open (`gmLocalMonodromy_continuous`,
  `isOpen_fiberKernel`) and contains the wild inertia, as `E` is tame at `e.opposite`; so there
  is `M` prime to `p` with `τ ^ M ∈ S` (`exists_tame_exponent_of_endWildInertia_le`). By
  `actRel_pullbackPathHom_gmLocalMonodromy` and `ActRel.pow`, `pullbackPathHom q y (α ^ M)` is
  related along `ι` to the local monodromy of `τ ^ M`; the point `gmEndPoint k e.opposite` is
  `Spec ι ≫ y ≫ q` (`gmEndPoint_opposite_eq`), so `ActRel.mem_fiberKernel_iff` and
  `mem_fiberKernel_pullback_iff` give `α ^ M ∈ fiberKernel (fiber y) (q^* E)`. By hypothesis
  `α ^ p ^ m` lies in the same subgroup for some `m`, and `p ^ m` and `M` are coprime.
- `isRegular_spec_polynomial`: `Spec k'[X] → Spec k'` is smooth, being the composite of
  weil-conjectures's isomorphism `affineLine.isoSpecPolynomial` with the structure morphism of
  the affine line (`affineLine.isoSpecPolynomial_inv_over`); a scheme smooth over a field is
  regular (weil-conjectures's `IsRegular.of_smooth`).
- `exists_hasPGroupMonodromy_fiberKernel_pullback_eq`: the field `k'` is finite, hence perfect.
  Choose `c : k' →+* Ω` extending the constants (`IsSepClosed.lift`, as `k'` is separable over
  `k`) and `ϖ` with `ϖ ^ n = t` (`IsSepClosed.exists_pow_nat_eq`, as `n` is not zero in `Ω`);
  `ϖ` is a unit, `endClosureValuation k` is `1` on the nonzero values of `c`
  (`valuation_eq_one_of_isAlgebraic`) and less than `1` at `ϖ` (`valuation_lt_one_of_pow_eq`),
  and the separability hypothesis holds (`exists_separable_map_eval₂RingHom`). Let
  `y = gmSpecHom c ϖ`. The cover `q^* E` has `p`-group monodromy at `y`
  (`hasPGroupMonodromy_of_hasPGroupMonodromy`). Let `C₀` be a connected cover of `𝔾_m,k'` with
  the same fibre kernel at `y` as `q^* E` (`exists_isConnected_fiberKernel_eq`). For `σ` as in
  `exists_pullback_gmToSpecPolynomial_iso_of_valuation`, the automorphism `α` of
  `exists_aut_mem_fiberKernel_of_inertia` acts trivially on the fibre of `C₀`, that is,
  `Spec σ ≫ t = t` for its points. Hence `C₀ ≅ jG^* Z` for a cover `Z` of `Spec k'[X]`, and
  `jG^* Z` has the same fibre kernel as `q^* E` at `y` (`fiberKernel_eq_of_iso`), hence at `y₀`
  (`fiberKernel_le_of_fiberKernel_le`, `Langlands.CategoryTheory.Galois.FiberKernels`, in both
  directions). Finally every automorphism of the fibre functor at `y₀ ≫ jG` is
  `pullbackPathHom jG y₀ h` for some `h` (`pullbackPathHom_surjective_of_isOpenImmersion`, as
  `Spec k'[X]` is connected, regular and locally noetherian); a power `h ^ p ^ m` acts trivially
  on the fibre of `q^* E`, hence of `jG^* Z`, so `pullbackPathHom jG y₀ h ^ p ^ m` acts trivially
  on the fibre of `Z` (`mem_fiberKernel_pullback_iff`).
