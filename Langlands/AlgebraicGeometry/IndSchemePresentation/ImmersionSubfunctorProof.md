# Presentations of locally closed subfunctors: proof

This module proves `Langlands.IndSchemePresentation.ImmersionSubfunctorStatement` as the
theorem `Langlands.IndSchemePresentation.immersionSubfunctorStatement`. The auxiliary
constructions live in the namespace `Langlands.IndSchemePresentation.ImmersionSubfunctor`.
They build on the module `Langlands.AlgebraicGeometry.IndSchemePresentation.ClosedSubfunctorProof`,
whose constructions for a scheme with points in `F` (`ClosedSubfunctor.SchemePoints`,
`ClosedSubfunctor.closedPart`) are reused here on an open subscheme.

## Statement proved

Let `k` be a Noetherian ring, let `α : F' ⟶ F` be an immersion on affine tests between
functors on commutative `k`-algebras (`IsImmersionOnAffines`), and let `P` be a sequential
presentation of `F` whose stages `X_n` are locally of finite type and quasi-compact over
`Spec k`. Then `F'` has a sequential presentation `P'` whose stages are locally of finite
type and quasi-compact over `Spec k`, with immersions `ι_n : P'.X n → X_n` over `Spec k`,
such that `α` applied to the point of `F'` given by a point `y` of `P'.X n` equals the point
of `F` given by `y ≫ ι_n`.

## Proof

Throughout, `S` is a scheme `Y` over `k` with a natural map from its points over `k` to `F`
(a `ClosedSubfunctor.SchemePoints F`); the stages of `P` with their points are of this kind
(`ClosedSubfunctor.ofStage`). Write `(I, s)` for the data that `IsImmersionOnAffines`
attaches to a point `x ∈ F(A)`: the image of `x` under `f : A → B` comes from `F'` exactly
when `f` kills `I` and the image of `s` generates the unit ideal of `B`.

**Algebra.** A subset of a ring generates the unit ideal exactly when no prime ideal
contains it (`span_eq_top_iff`). If the locally closed subset
`V(I) ∩ ⋃_{a ∈ s} D(a)` of `Spec C` is closed, then the condition on ring maps `f` out of
`C` "`f` kills `I` and the image of `s` generates the unit ideal" is the vanishing of a
single ideal `J` (`exists_ideal_of_isClosed`). The subset is open and closed in
`V(I) = Spec C/I`, so it is the basic open set of an idempotent `e` of `C/I`, and `J` is `I`
together with a lift of `1 - e`.

**Field points.** Whether a point of `F` over a field comes from `F'` does not change under
a map to a nonzero ring (`map_mem_range_iff_of_isField`): over a field `K`, the ideal `I` is
`0` or `K`, and the image of `s` generates either the unit ideal or zero, both before and
after the map.

**Points and residue fields.** A morphism `g : Spec R → Y` makes `R` a `k`-algebra through
the structure morphism of `Y` (`algOf`) and is then a point of `Y` (`pointOf`). A ring map
`φ : D → C` with `Spec φ ≫ t = y` for points `t`, `y` of `Y` is a map of `k`-algebras
(`homOfFactor`, `homOfFactor_spec`). The residue field `κ(z)` at a point `z` of `Y` is a
`k`-algebra (`residueAlg`), and `Spec κ(z) → Y` is the residue point (`residuePoint`). For a
`k`-algebra `C` and a prime `p`, the residue map `C → κ(p)` (with `κ(p)` the residue field
`Ideal.ResidueField` of `p`) is a map of `k`-algebras with kernel `p` (`residueHom`,
`ker_residueHom`).

**The locus.** The locus of `S` is the set of points `z` of `Y` whose residue point is sent
into `F'` (`locus`). A point of `Y` over a nonzero `k`-algebra that factors through
`Spec κ(z) → Y` comes from `F'` exactly when `z` lies in the locus
(`mem_locus_iff_of_eq`, by the invariance under field extension). Consequently:

- for `f : Y' → Y` and a point `z` of `Y'`, `f(z)` lies in the locus exactly when the
  residue point of `Y'` at `z`, followed by `f`, is sent into `F'` (`map_mem_locus_iff`);
- for a point `t : Spec C → Y`, a prime `p` is sent into the locus exactly when the image
  of `pts t` at `κ(p)` comes from `F'` (`mem_locus_iff_map`), that is, exactly when
  `p ∈ V(I) ∩ ⋃_{a ∈ s} D(a)` for the data `(I, s)` of `pts t` (`mem_locus_iff_of_spec`).

**The open subscheme in which the locus is closed.** On each affine open chart of `Y`, the
locus pulls back to `V(I) ∩ ⋃_{a ∈ s} D(a)`, which is locally closed. Since the coborder
(the complement of `closure Z \ Z`) commutes with preimages under open embeddings, the
coborder of the locus is open (`isOpen_coborder_locus`). This open set `W`
(`coborderOpens`), as an open subscheme of `Y` over `k` (`openPart`, with inclusion
`openPartι`), carries the points of `F` of `Y` (`restrict`). Along every point
`t : Spec C → W`, the set `V(I) ∩ ⋃_{a ∈ s} D(a)` is the preimage of the locus, which is
closed because the locus is closed in its coborder (`isClosed_preimage_of_mem_coborder`).
Hence the pullback of `F'` along every point of `W` is closed (`isClosed_restrict`), by
`exists_ideal_of_isClosed`.

**The locally closed subscheme.** The stage is the closed subscheme of `W` cut out by the
ideal sheaf of `ClosedSubfunctor.closedPart` (`part`), with the immersion
`partι : part → W → Y` and the points `partPoints` of `F'` given by
`ClosedSubfunctor.closedPoints`; `α` applied to them is computed through `partι`
(`app_partPoints`).

- A morphism `t : Y' → Y` all of whose points are sent into `F'` factors through
  `part` (`liftPart`, `liftPart_partι`): its image lies in the locus by
  `map_mem_locus_iff`, hence in `W` (`liftOpen`), and the ideal sheaf lies in the kernel
  of the factorization by `ClosedSubfunctor.le_ker_of_points`.
- A point of `Y` over `D` sent into `F'` stays so after composing with any morphism
  `Spec C → Spec D` over `k`, since `Spec` is fully faithful on `k`-algebras
  (`pts_comp_mem`).
- The underlying set of `part` is the locus (`range_partι`): residue points of points in
  the locus lift to `part`.

**The presentation.** The `n`-th stage is `part` for the `n`-th stage of `P` (`stage`,
`stageι`). The composite `stageι n ≫ P.step n` has all its points sent into `F'` by the
compatibility of `P`, so it lifts to the transition map `stageStep n`. A point `x` of `X_n`
lies in the locus exactly when its image in `X_{n+1}` does (`mem_locus_step`), so the image
of `stageStep n` is the preimage under `stageι (n+1)` of the closed image of `P.step n`. A
morphism whose composite with an immersion is an immersion is a preimmersion, so
`stageStep n` is a closed immersion (`isClosedImmersion_stageStep`). The points of `F'` are
injective because those of `P` are and `W → Y` is a monomorphism; they are natural because
`α` is injective, and compatible with the transitions because `P` is. Every point of `F'`
over `A` is reached: its image in `F` comes from a point `t` of some stage of `P`, which
lifts to `part` by `liftPart` (`exhaustive_partPoints`).

**Finite type** (`finiteType_stage`). The structure morphism of a stage is the composite of
a closed immersion, an open immersion and the structure morphism of a stage of `P`, so it
is locally of finite type. A stage of `P` is locally Noetherian, being locally of finite
type over the Noetherian ring `k`, and quasi-compact, so its underlying space is
Noetherian. The stage of `P'` embeds into it, so every subset of the stage is compact, and
its structure morphism is quasi-compact.
