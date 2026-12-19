# Pointwise local criteria for central isogenies and simply connected fibres

Module `Langlands.GroupScheme.Reductive.CentralCoverLocalCriteria`.

## Mathematical content

Let `S` be a scheme. The module proves that two properties used for simply connected
central covers can be checked after base change along morphisms `c : T ⟶ S` whose images
together cover `S`. No flatness, quasi-compactness or covering condition on the maps `c`
is needed, because both properties are detected on fibres over points.

1. **Central isogenies.** Let `f : G ⟶ H` be a homomorphism of reductive group schemes over
   `S`. Suppose every point `s ∈ S` has the form `c t` for some `c : T ⟶ S` and `t ∈ T`
   such that the base change `f_T` is a central isogeny. Then `f` is a central isogeny.
2. **Simply connected geometric fibres.** Let `G` be a group scheme over `S`. Suppose every
   point `s ∈ S` has the form `c t` with `c : T ⟶ S` such that `G_T` has simply connected
   geometric fibres. Then `G` has simply connected geometric fibres.

For (1), the fibre criterion for central isogenies between reductive group schemes
(B. Conrad, *Reductive group schemes*, 2014, Proposition 3.3.10) reduces the claim to the
surjectivity of `f` and to the fibres `f_s` over residue fields. The fibre over `κ(c t)`
becomes, after the field extension `κ(c t) → κ(t)`, the fibre of `f_T` at `t`, which is a
central isogeny. A field extension is faithfully flat and quasi-compact, so fpqc reflection
shows that `f_s` is a central isogeny. For (2), the geometric fibre of `G` at `c t` and the
geometric fibre of `G_T` at `t` are both pullbacks of `G` to an algebraically closed field
at the same point. Simple connectedness at a field-valued point depends only on the image
point.

## Declarations

- `isCentralIsogeny_baseChange_comp_iff (a : T ⟶ S) (b : S'' ⟶ T) (f : G ⟶ H)`: the base
  change of `f` along `b ≫ a` is a central isogeny if and only if the iterated base change
  along `a` and then `b` is one.
- `IsCentralIsogeny.residueFiber_of_baseChange (c : T ⟶ S) (t : T)`: if
  `(baseChange c).map f` is a central isogeny, then so is the fibre
  `(baseChange (S.fromSpecResidueField (c t))).map f`.
- `isCentralIsogeny_of_forall_exists_baseChange (hG : IsReductive G) (hH : IsReductive H)
  (f : G ⟶ H)`: criterion (1). Its hypothesis is
  `∀ s, ∃ T (c : T ⟶ S) t, c t = s ∧ IsCentralIsogeny ((baseChange c).map f)`.
- `IsFibrewiseSimplyConnected.of_forall_exists_baseChange`: criterion (2). Its hypothesis
  is `∀ s, ∃ T (c : T ⟶ S) t, c t = s ∧ IsFibrewiseSimplyConnected ((baseChange c).obj G)`.

## Implemented proof

`isCentralIsogeny_baseChange_comp_iff` writes `(baseChange (b ≫ a)).map f` as the iterated
base change conjugated by the comparisons `baseChangeCompIso a b`. It then uses
`isCentralIsogeny_iso_comp_iff` and `IsCentralIsogeny.comp_iso`.

`IsCentralIsogeny.residueFiber_of_baseChange` sets `φ = Spec.map (c.residueFieldMap t)`.
By `fieldExtension_fpqc`, `φ` is surjective, flat and quasi-compact. By
`centralIsogenyFpqcReflection` it suffices that the base change of the fibre along `φ` is a
central isogeny. The square `Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField`
identifies this base change, through `isCentralIsogeny_baseChange_comp_iff`, with the
base change of `(baseChange c).map f` along `T.fromSpecResidueField t`. That map is a
central isogeny by `IsCentralIsogeny.baseChange`.

`isCentralIsogeny_of_forall_exists_baseChange` first proves that `f` is surjective on
underlying schemes. A point `y` of `H` over `s = c t` lifts by
`Scheme.Pullback.exists_preimage_pullback` to a point `z` of `H_T`. The base change `f_T`
is surjective, so `z = f_T(w)`, and then `y = f(w')`, where `w'` is the image of `w` in
`G`. The statement `reductiveFibrewiseCentralIsogeny` then reduces the claim to finite
central kernels of the residue fibres. These kernels come from
`IsCentralIsogeny.residueFiber_of_baseChange` through `IsCentralIsogeny.kernel_isFinite`
and `IsCentralIsogeny.isCentral_kernelι`.

`IsFibrewiseSimplyConnected.of_forall_exists_baseChange` applies
`fieldSimplyConnected_iff_geometricFiber` to the field-valued point
`geometricPoint T t ≫ c` of `S`, whose image is `c t`. It transports simple connectedness
of the geometric fibre of `G_T` at `t` along `baseChangeCompIso c (geometricPoint T t) G`.
This is the argument of `IsFibrewiseSimplyConnected.baseChange` run in the opposite
direction.
