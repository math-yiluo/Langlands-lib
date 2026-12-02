# Finite-level Weil pairings of toric points with points of the identity component

`Langlands.AbelianScheme.StrictHenselianFiniteToricWeilOrthogonalityStatement` is a
finite-level form of the vanishing that proves the inclusion (2.4.6) of Grothendieck's
orthogonality theorem (SGA 7 I, Exposé IX, Théorème 2.4, part a) of the proof). Its pairing
is transported along the Mumford homomorphism `λ_M : A → A^∨` of a line bundle `M`, as in the
form 2.5 with a polarization. It is stated for torsion points of the Néron model over a strictly Henselian
discrete valuation ring at the generic point `Spec L`. The module states the proposition and
does not prove it. The module
`Langlands.AbelianScheme.StrictHenselianFiniteToricWeilOrthogonalityReduction` proves that it
implies `StrictHenselianToricWeilOrthogonalityStatement`.

## Statement

The universe is `u`. The data are:

- a discrete valuation ring `W` that is a `HenselianLocalRing` with separably closed residue
  field (`IsSepClosed (ResidueField W)`), and a fraction field `L` of `W`;
- an abelian scheme `A` over `Spec L` and a Néron model `N : NeronModel W L A`;
- a natural number `μ` and a homomorphism of commutative group schemes
  `t : GroupScheme.splitTorus.commGroupScheme (Spec k) (ULift (Fin μ)) ⟶ N.geometricSpecialFibre`
  whose underlying morphism of schemes `CommGroupScheme.hom t` is a monomorphism, where `k` is
  `AlgebraicClosure (ResidueField W)` and `N.geometricSpecialFibre` is the base change `N_k`
  of the group scheme of `N` to `Spec k`;
- a natural number `n` with `IsUnit (n : W)`;
- a proof `P : PolarizedFiniteLevel.Prerequisites` of the tensor, Picard and polarization
  propositions on which the dual abelian scheme, the Mumford homomorphism and the Weil
  pairing are built. It is a proposition, so the statement does not depend on the choice of
  the proof;
- a line bundle `M : LineBundle A.X.left` on `A`, with no further condition (in particular
  `M` need not be ample), and its Mumford homomorphism
  `λ_M = PolarizedFiniteLevel.lineBundleMumford P A Wd M : A ⟶ A^∨` (module
  `Langlands.AbelianScheme.PolarizedFiniteLevel.CubicPolarizationLocus.MumfordLaws`), where
  `Wd = PolarizedFiniteLevel.DualWitness.ofQuasiSeparated A` is the dual witness of `A` over
  the quasi-separated base `Spec L` (the Library's dual scheme of `A` with its geometry, the
  chosen inverse of the Poincaré bundle and its evaluation) and `A^∨ = Wd.dual P`;
- two `n`-torsion integral points
  `x y : GroupScheme.Tate.Level N.group.toGrp (Over.mk (𝟙 (Spec W))) n` of the Néron model,
  that is, sections of `N` over `Spec W` whose `n`-th power is the unit section, written
  additively.

The hypotheses are:

- *`x` reduces into the torus*: there is a `k`-point `z` of the torus
  `T = 𝔾_m^μ` with `z ≫ (CommGroupScheme.groupHom t).hom.hom = N.specialPointsHom x`, where
  `N.specialPointsHom` restricts an integral point to the geometric special point
  `Spec k → Spec W` and so gives a `k`-point of `N_k` (module
  `Langlands.AbelianScheme.NeronModelSpecialPoints`);
- *`y` reduces into the identity component*: `N.specialPointsHom y` lies in
  `GroupScheme.IdentityComponent.rationalIdentityKernel N.geometricSpecialFibre.toGrp`, the
  subgroup of `k`-points of `N_k` whose underlying point lies in the connected component of
  the unit (module `Langlands.GroupScheme.ComponentPointQuotient`).

Write `x_L = GroupScheme.Tate.pointLevelMap N.genericPointsHom n x` and `y_L` likewise for
the generic fibres, `n`-torsion `L`-points of `A`; `N.genericPointsHom` restricts an integral
point to the generic fibre and identifies `N_L` with `A` (module
`Langlands.AbelianScheme.NeronModelPoints`). Write
`λ_M(y_L) = GroupScheme.Tate.levelMap (Over.mk (𝟙 (Spec L))) (groupHom λ_M) n y_L` for its
image, an `n`-torsion `L`-point of `A^∨`. The conclusion is

`finiteWeilLevelBilinearMap P.preservation P.composition P.unitCoherence P.associativity
P.comparison P.symmetry P.stability Wd.hasDual Wd.inverseBundle Wd.evaluation n
(Over.mk (𝟙 (Spec L))) x_L λ_M(y_L) = 0`,

that is, the level-`n` Weil pairing `A[n] × A^∨[n] → μ_n` (the scheme pairing
`finiteWeilPairing`, evaluated on `L`-points; module
`Langlands.AbelianScheme.Tate.WeilIntegral`) takes the value `1` at `(x_L, λ_M(y_L))`, the
roots of unity being written additively.

## Relation to the source

Grothendieck, *Modèles de Néron et monodromie*, SGA 7 I, Exposé IX (Lecture Notes in
Mathematics 288, 1972), in the registered transcription
`grothendieck-1972-sga7-i-expose-ix-sections-2-4-transcription`, file
`SGA7-I-Expose-IX-section-2.html`. There `S` is a Henselian trait with fraction field `K`,
`A^o` and `A'^o` are the identity components of the Néron models of `A_K` and of its dual
`A'_K`, `A_o^o` and `A'^o_o` their special fibres, and `T_o` the torus of `A_o^o`.

Part a) of the proof of Théorème 2.4 proves that the toric part of `T_ℓ(A(K̄))` is
orthogonal to the fixed part of `T_ℓ(A'(K̄))`. It uses the biextension `W` of `(A^o, A'^o)` by
`G_m` that extends the Poincaré biextension of `(A_K, A'_K)` (1.4.4). By SGA 7 VIII 2.2 this
biextension gives the pairing (2.4.1) `T_ℓ(A^o) × T_ℓ(A'^o) → T_ℓ(G_m)`, from which the
Weil pairing `φ` (1.0.3) is deduced by passing to `K̄`-points. On special fibres the pairing
is the pairing (2.4.3) `T_ℓ(A_o^o) × T_ℓ(A'^o_o) → T_ℓ(G_m)` of the restriction `W_o` of `W`,
a biextension of `(A_o^o, A'^o_o)`. Its restriction to `T_ℓ(T_o) × T_ℓ(A'^o_o)` is zero
((2.4.5), by SGA 7 VIII 4.10). The display (2.4.5) is printed with second factor
`T_ℓ(A_o^o)`, without the prime of the dual; the pairings (2.4.3) and (2.4.4) of which it is
the restriction, and the inclusion (2.4.7), have the dual `A'^o_o` in the second factor.

The finite-level pairings `A^o[n] × A'^o[n] → μ_n` given by the same biextension, for `n`
invertible on `S`, give the statement here. Let `x` and `y` be as above. The torus `T` is
connected, so the reduction of `x` lies in the identity component, and both `x` and `y` are
`n`-torsion sections of `A^o`. By the Néron mapping property, `λ_M` extends to the Néron
models and maps `A^o` into `A'^o`, so `λ_M(y)` is an `n`-torsion section of `A'^o`. The
pairing of `x` and `λ_M(y)` over `S` is a section of `μ_n`. Its generic fibre is the value in
the statement.
Since `μ_n` is étale over `S`, the section is determined by its value on the special fibre:
the pairing of the reduction of `x`, a point of `T_o[n]`, with the reduction of `λ_M(y)`, a
point of `A'^o_o[n]`. That pairing is trivial by the vanishing (2.4.5) at finite level. For
`n = ℓ^ν` the two points lift to the Tate modules `T_ℓ(T_o)` and `T_ℓ(A'^o_o)`, because
multiplication by `ℓ` is surjective on the `k`-points of a smooth connected commutative group
over an algebraically closed field of characteristic prime to `ℓ`; a general `n` decomposes
into prime-power parts.

Two features of the Lean statement go beyond the source's formulation. The line bundle `M`
is arbitrary: in 2.5 the homomorphism is the isogeny `ψ_ξ` of a polarization, but the
argument above uses only that `λ_M` is a homomorphism defined over `L`. The statement is at
finite level `n` and for torsion points of the Néron model, not for the `ℓ`-adic Tate
module. The hypothesis on `y` cannot be dropped. Take for `A` a Tate curve `G_m/q^ℤ` over
`L`, for `M` the line bundle of the origin, whose Mumford homomorphism is an isomorphism, and
`n > 1` dividing the valuation of `q`. The `n`-th roots of unity reduce into the torus. Since
`W` is strictly Henselian and `n` is invertible, `q` has an `n`-th root `q^{1/n}` in `L`,
which gives an `n`-torsion point. Its Weil pairing with a primitive `n`-th root of unity is a
primitive `n`-th root of unity, and its reduction is not in the identity component.

The data `W`, `L`, `A`, `N`, `μ` and `t`, and the dual witness, are those of
`StrictHenselianToricWeilOrthogonalityStatement`.
