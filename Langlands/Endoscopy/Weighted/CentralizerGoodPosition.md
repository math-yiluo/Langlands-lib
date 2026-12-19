# Bounded points of the Levi tori of the centralizer descent

Source: Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math.
Ann. 343 (2009), §4.3, p. 142 (good position of the hyperspecial subgroups
\(K\subset G(F)\) and \(K_\eta=K\cap D(F)\) with respect to the Levi
subgroups). The maximal compactness used below is the final assertion of
Getz–Hahn, *An Introduction to Automorphic Representations* (2024),
Theorem 2.4.3: the integral points of a model with connected reductive
generic and special fibres form a maximal compact subgroup. The Library
states it as `Langlands.GroupScheme.IntegralModel.MaximalCompactStatement`
and proves it as `Langlands.GroupScheme.IntegralModel.maximalCompactStatement`.

The module proves that the split tori \(A_{\tilde M}\) of the twisted side and
\(A_R\) of the centralizer side are in good position: their bounded rational
points land in the hyperspecial subgroup of the ambient group. This is the
integrality input for the sign of the Iwasawa heights in the lemma of §4.3
(Arthur, Invent. Math. 32 (1976), Lemma 3.6).

## A compact subgroup commuting with a maximal compact subgroup

`le_of_isCompact_of_commute`: in a topological group with continuous
multiplication, let \(K\) be a compact subgroup that is maximal among compact
subgroups (`hmax`), and \(S\) a compact subgroup whose elements commute with
every element of \(K\). Then \(S\le K\).

Proof: \(S\) normalizes \(K\), so the carrier of \(K\sqcup S\) is the product
set \(KS\) (Mathlib's `Subgroup.coe_mul_of_right_le_normalizer_left`), which is
compact as the image of \(K\times S\) under multiplication. Maximality gives
\(K\sqcup S=K\).

## Integral points of a reductive model

`isConnectedReductive_of_integralModel`: the generic fibre \(M\) of a
`LocalFieldIntegralModel F M` whose integral group is reductive is connected
reductive, by `IsReductive.isConnectedReductive_algebraMap` and
`IsConnectedReductive.of_iso` along the model's `genericIso`.

`le_integralPoints_of_isCompact_of_commute`: for such a model \(\mathcal M\) of
\(M\), every subgroup \(S\) of \(M(F)\) that is compact in the canonical
rational-point topology (`rationalPointTopology F M.X`) and whose elements
commute with all of \(\mathcal M(\mathcal O)\) lies in
\(\mathcal M(\mathcal O)\). Its special fibre is connected reductive too, so
`maximalCompactStatement` makes \(\mathcal M(\mathcal O)\) a maximal compact
subgroup. The rational points form a topological group
(`rationalPoint_isTopologicalGroup`; a smooth morphism is locally of finite
type), and `le_of_isCompact_of_commute` applies.

## Levi tori are central in their Levi

`LeviTorus.commute_map_fM`: for a Levi torus `V : LeviTorus Rr m δ θ` (the
torus \(A\) with centralizer \(M\), field `centralizer`), the image
`rationalPoints.map V.fM a` of a rational point of \(A\) commutes with every
point of \(M(F)\). The image of a point of \(M\) lies in the centralizer of
\(A\) in \(G\), so it commutes with the image of \(a\) in \(G\), which is the
image of `rationalPoints.map V.fM a` by `V.inLevi`. Since `m` is a monomorphism,
`rationalPoints.map m` is injective, and the commutation holds already in
\(M(F)\).

## The twisted side

For `T : TwistedLeviModel B U m` and a Levi torus `V : LeviTorus Rr m δ θ` of
`m` (in the centralizer descent, `V'` with `δ = T.δ.hom` and
`θ = T.leviAction`):

- `TwistedLeviModel.map_le_integralPoints_of_isCompact`: for every compact
  subgroup \(S\) of \(A(F)\), `S.map (rationalPoints.map (V.fM ≫ m)) ≤
  T.ambient.integralPoints`. The image of \(S\) in \(M(F)\) is compact
  (`continuous_rationalPointMap`) and central (`LeviTorus.commute_map_fM`). By
  `le_integralPoints_of_isCompact_of_commute` for the model `T.levi` (with
  `T.redM`) it lies in \(K_M\). Then `T.levelM` (\(K_M=K\cap M(F)\)) and
  `T.level` (\(K=\mathcal G(\mathcal O)\)) put its image in `T.ambient.integralPoints`.
- `TwistedLeviModel.map_mem_integralPoints_of_mem_commonNormKernel`: every point
  of \(A(F)\) in `Plancherel.rationalCommonNormKernel` (all rational characters
  have normalized absolute value one) maps into `T.ambient.integralPoints`. The
  kernel is compact for a split torus
  (`Plancherel.SplitTorus.isCompact_commonNormKernel`, with `V.split`).
- `TwistedLeviModel.map_mem_integralPoints_of_mem_characterValuationKernel`: the
  same for `Geometry.Building.characterValuationKernel (ValuativeRel.valuation F)`,
  which equals the norm kernel by
  `Geometry.Building.characterValuationKernel_eq_rationalCommonNormKernel`.

## The centralizer side

For `C : CentralizerModel P`, `L : CentralizerLevi C` and a Levi torus
`V : LeviTorus Rr (L.l ≫ L.p) δ θ` of the Levi \(R\) of \(D\) (in the
centralizer descent, `δ = 𝟙 P.D` and `θ = MulEquiv.refl _`):

- `CentralizerLevi.range_le_torusCentralizer`: the subgroup functor of \(A\) in
  \(D\) is contained in the centralizer of the maximal torus
  \(T^*\) (`C.t`). Every point of \(T^*\) factors through \(R\) (`L.torus`), and
  \(R\) is the centralizer of \(A\) (`V.centralizer`), so the points of \(T^*\)
  and of \(A\) commute on every test scheme.
- `CentralizerLevi.map_le_integralPoints_of_isCompact`: for every compact
  subgroup \(S\) of \(A(F)\), `S.map (rationalPoints.map (V.fM ≫ L.l ≫ L.p)) ≤
  C.model.integralPoints`. Since \(D\) is connected reductive and \(T^*\) is a
  maximal torus (`C.maximal`), the centralizer of \(T^*\) is \(T^*\) itself
  (`Langlands.GroupScheme.maximalTorusCentralizer`), represented by the closed
  immersion `C.t`. So the map of \(A\) to \(D\) factors as \(\varphi\) followed
  by `C.t` (`SubgroupFunctor.IsRepresentedBy.liftOfLE`). The image of \(S\)
  under \(\varphi\) is a compact subgroup of the commutative group \(T^*(F)\),
  hence lies in the maximal compact subgroup \(\mathcal T^*(\mathcal O)\) of the
  model `C.torusModel` (with `C.torusReductive`). The model map `C.torusIntegral`
  carries \(\mathcal T^*(\mathcal O)\) into `C.model.integralPoints`.
- `CentralizerLevi.map_mem_integralPoints_of_mem_commonNormKernel` and
  `CentralizerLevi.map_mem_integralPoints_of_mem_characterValuationKernel`: the
  bounded-point forms, as on the twisted side.
