# Transfer of a kernel homomorphism along a map of base groups

The module `Langlands.GroupTheory.CentralExtensionKernelTransfer` turns a homomorphism defined
on the kernel of one central extension into a homomorphism on the kernel of a universal central
extension, along a homomorphism between the base groups. All declarations are in the namespace
`Langlands.GroupTheory.CentralExtensionKernelTransfer`.

## Setting

All groups lie in one universe `Type u`.

- `π' : S' →* C` is a central extension (`IsCentralExtension π'`, hypothesis `hπ'`): it is
  surjective and its kernel is central.
- `φ' : π'.ker →* A` is a homomorphism to a commutative group `A`.
- `pr : G →* C` is any homomorphism.
- `π : S →* G` is a universal central extension among central extensions with middle group in
  `Type u` (`IsUniversalCentralExtension.{u} π`, hypothesis `hπ`).

## Construction

1. **Pushout.** `Pushout hπ' φ'` is the central pushout `CentralPushout` of the extension `π'`
   along `φ'`, viewed as a homomorphism to the center of `A` (`centerHom`). It is the quotient of
   `A × S'` identifying `φ'(z)` with `z` for `z` in the kernel of `π'`. It comes with
   `pushoutInl : A →* Pushout`, `pushoutFromOld : S' →* Pushout` and the projection
   `pushoutProj : Pushout →* C`. These satisfy:
   - `pushoutProj_fromOld`: the projection of the image of `s'` is `π' s'`.
   - `pushoutProj_inl`: the projection of the image of `a` is `1`.
   - `pushoutFromOld_ker`: on the kernel of `π'`, `pushoutFromOld` is `φ'` followed by
     `pushoutInl`.
   - `pushoutInl_injective` and `pushoutInl_mem_center`: `pushoutInl` is injective with central
     image.
   - `exists_eq_pushoutInl`: every element of the kernel of `pushoutProj` comes from `A`.
   - `isCentralExtension_pushoutProj`: the pushout is a central extension of `C`.
2. **Pullback.** `pullback hπ' φ' pr` is the subgroup of pairs `(g, e)` in `G × Pushout` with
   `pr g = pushoutProj e`. Its first projection `pullbackProj` is a central extension of `G`
   (`isCentralExtension_pullbackProj`). It is surjective because `pushoutProj` is, and an element
   of its kernel has the form `(1, e)` with `e` in the central image of `A`.
3. **Lift.** Universality of `π` gives a homomorphism from `S` to the pullback over `π`. Its
   second component is `lift hπ' φ' pr hπ : S →* Pushout`, with
   `pushoutProj (lift s) = pr (π s)` (`pushoutProj_lift`).
4. **Kernel homomorphism.** For `z` in the kernel of `π`, the projection of `lift z` is `1`, so
   `lift z` lies in the image of `A` (`lift_mem_range`). `kernelHom hπ' φ' pr hπ : π.ker →* A`
   is `lift`, restricted to the kernel, followed by the inverse of `pushoutInl` on its range.
   `pushoutInl_kernelHom` records that `pushoutInl (kernelHom z) = lift z`.

## Computing values

- `exists_lift_eq`: if `π' s' = pr (π s)`, then `lift s = pushoutFromOld s' * pushoutInl a`
  for some `a : A`. Both sides have the same projection to `C`, and the kernel of
  `pushoutProj` is the image of `A`.
- `lift_commutator`: if `π' s' = pr (π s)` and `π' t' = pr (π t)`, then the lift of the
  commutator `⁅s, t⁆` is the image of `⁅s', t'⁆`. The two correction factors from `A` are
  central and cancel in the commutator.
- `kernelHom_eq_of_lift_eq`: if `lift z = pushoutFromOld z'` for kernel elements `z` of `π`
  and `z'` of `π'`, then `kernelHom z = φ' z'`. This uses `pushoutFromOld_ker` and the
  injectivity of `pushoutInl`.
- `kernelHom_commutator`: combining the two previous results, if the commutator `⁅s, t⁆` lies in
  the kernel of `π` and `⁅s', t'⁆` lies in the kernel of `π'`, then `kernelHom` takes at `⁅s, t⁆`
  the value of `φ'` at `⁅s', t'⁆`.

## Use

The module `Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergFactorKernel` applies this
with `π` the projection from the full pinned Steinberg group to the rational points of a split
simply connected group, `π'` the Steinberg projection of one almost-simple factor, and `pr` the
projection onto that factor.

## Source

The pullback step is the argument for fact (ix) of Robert Steinberg, *Lectures on Chevalley
Groups*, AMS 2016 (registered as `steinberg-2016-lectures-chevalley-groups`), Chapter 7,
printed p. 49 (PDF p. 62). A universal central extension of `G` maps over any homomorphism
`ρ : G → G'` into any central extension of `G'`, through the subgroup
`{(x, e') : ρ x = π' e'}` of `G × E'`. The pushout along a homomorphism of the kernel is not part
of Steinberg's list. It is the module `Langlands.GroupTheory.ExtensionCentralPushout`, with
centrality from `Langlands.GroupTheory.ExtensionCentralPushoutKernel`.
