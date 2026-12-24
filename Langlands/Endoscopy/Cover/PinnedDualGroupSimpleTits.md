# Existence of dual simple Tits elements for pinned dual groups

The module `Langlands.Endoscopy.Cover.PinnedDualGroupSimpleTits` proves
`Langlands.Endoscopy.Cover.PinnedDualGroup.SimpleTitsExistsStatement`, stated in
`Langlands.Endoscopy.Cover.PinnedDualGroup`:

> for every pinned dual group `D : PinnedDualGroup P b L` and every simple index
> `i ∈ b.support` there is a matrix `m` with
> `TransferFactor.IsDualSimpleTitsElement L.group P D.torusEmbedding D.rootEmbedding i m`.

Recall that `IsDualSimpleTitsElement grp P j x i m` asks for a homomorphism
`u : Multiplicative ℂ →* GL_n(ℂ)` that is a root homomorphism of the negative simple coroot
`-α_i^∨` for the torus `j` (`TransferFactor.IsDualRootHom grp j (-P.coroot i) u`), such that
`m = x_i(1) u(-1) x_i(1)` and `m j(t) m⁻¹ = j(t ∘ s_i^∨)` for every `t`, where `s_i^∨` is the
coreflection `P.coreflection i`.

The witness is the matrix of the pinned lift `n_a = p.titsNormalizerPoint a` of the simple
reflection of the dual group, where `a = D.simpleIndex hi` is the simple root of the pinning
`p = D.pinning` matched with `i` by `D.datum` (`PinnedDualGroup.titsPoint`). The lift is the
one defined in `Langlands.GroupScheme.SplitPinning.titsNormalizerPoint`, the field-point form of
the normalizer lifts of Tits, *Normalisateurs de tores I. Groupes de Coxeter étendus*,
J. Algebra 4 (1966), §4.2 (printed pp. 112–113). The proof below shows that it equals
`x_a(1) y(-1) x_a(1)`, where `y` is the negative root map matched with `x_a`. For `SL_2` with
the standard pinning this is `[[1,1],[0,1]] [[1,0],[-1,1]] [[1,1],[0,1]] = [[0,1],[-1,0]]`.

## Facts about the pinned lift in the dual group

Let `x = p.normalizedSimpleRootParametrizations a` be the normalized simple root map and
`y = x.negPoint` its negative partner, so that `x.unitPoint = x_a(1)`.

* `SplitPinning.NormalizedRootParametrization.negPoint_ne_one`: `y(c) ≠ 1` for `c ≠ 0`, because
  the negative root map is a monomorphism, `y(0) = 1`, and the coordinate is injective.
* `SplitPinning.titsNormalizerPoint_eq_negPoint`: `n_a = y(-1) x_a(1) y(-1)`. This is
  `NormalizedRootParametrization.reflectionRepresentative_point` together with the uniqueness
  of the ordered opposite factor pair of `x_a(1)` (`eq_oppositeFactorPair`).
* `SplitPinning.titsNormalizerPoint_inv_conj_unitPoint`: `n_a⁻¹ x_a(1) n_a = y(-1)`. Since `n_a`
  acts on characters by the simple reflection (`weylAction_titsNormalizerPoint`), it exchanges
  the root subgroups `U_a` and `U_{-a}` (`RelativeRoot.normalizer_conj_mem`). Hence
  `v = n_a⁻¹ y(-1) n_a` is a nontrivial point of `U_a`, so `v = x_a(c)` with `c ≠ 0`
  (`LinkedRootParametrization.exists_xpPoint_eq`), and `w = n_a⁻¹ x_a(1) n_a` lies in `U_{-a}`.
  The identity `y(-1) · v · w = n_a`, which follows from `n_a = y(-1) x_a(1) y(-1)` by group
  arithmetic, shows that `(y(-1), w)` is an opposite factor pair of `x_a(c)`. Such a pair is
  unique (`eq_negPoint_of_isOppositeFactorPair`) and has equal components, so `w = y(-1)`.
* `Cover.eq_mul_mul_of_inv_conj` is the group identity: if `m⁻¹ x m = y` and `m = y x y`, then
  `m = x y x`. Applied to the two previous facts it gives `n_a = x_a(1) y(-1) x_a(1)`.

## The matrix data

* `PinnedDualGroup.rootEmbedding_one`: `D.rootEmbedding i (ofAdd 1)` is the matrix of
  `x.unitPoint`.
* `PinnedDualGroup.titsPoint_conj_torusEmbedding`: writing `m` for the matrix of `n_a`,
  `m j(t) m⁻¹ = j(t ∘ s_i^∨)`. Conjugation by `n_a` restricts on the maximal torus `T̂` of the
  pinning to the automorphism `σ = normalizingAut` (`isNormalizingPoint_normalizingAut`,
  `comp_innerIso_hom`), and `σ` acts on characters by the simple reflection `s_a`
  (`weylAction_titsNormalizerPoint`). A point of `T̂` is determined by its character values
  (`IsSplitTorus.eq_of_characterValues_eq`). By `characterValues_torusPoint` and
  `RootPairing.Equiv.weightEquiv_reflection`, which says that `D.datum` carries `s_a` to the
  coreflection `s_i^∨` of `P`, the character values of `σ(D.torusPoint t)` are those of
  `D.torusPoint (t ∘ s_i^∨)`.
* `PinnedDualGroup.negRootEmbedding` is `u(c) = m⁻¹ x_i(c⁻¹) m` (with `c⁻¹` the additive
  negative of `c`), and `negRootEmbedding_apply` unfolds it.
* `PinnedDualGroup.isDualRootHom_negRootEmbedding`: `u` is a root homomorphism of `-α_i^∨`. Its
  values are matrices of points of the dual group, hence lie in `L.group`
  (`PinnedDualGroup.matrix_mem_group`). For the equivariance write `t' = t ∘ s_i^∨`; the
  previous item gives `j(t) = m⁻¹ j(t') m`, so
  `j(t) u(c) j(t)⁻¹ = m⁻¹ (j(t') x_i(-c) j(t')⁻¹) m = m⁻¹ x_i(-t'(α_i^∨) c) m` by
  `PinnedDualGroup.isDualRootHom`, and `t'(α_i^∨) = t(s_i^∨ α_i^∨) = t(-α_i^∨)`
  (`RootPairing.coreflection_apply_self`).
* `PinnedDualGroup.isDualSimpleTitsElement_titsPoint`: `m` is a dual simple Tits element with
  this `u`. Here `u(-1) = m⁻¹ x_i(1) m` is the matrix of `y(-1)` by
  `titsNormalizerPoint_inv_conj_unitPoint`, so `m = x_i(1) u(-1) x_i(1)` by
  `titsNormalizerPoint_eq_negPoint` and `eq_mul_mul_of_inv_conj`.

`PinnedDualGroup.simpleTitsExists` is the theorem
`PinnedDualGroup.SimpleTitsExistsStatement.{u, v, w}`, obtained from
`isDualSimpleTitsElement_titsPoint`.
