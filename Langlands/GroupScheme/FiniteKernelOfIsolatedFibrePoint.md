# Finite kernels from a point isolated in its fibre

The module `Langlands.GroupScheme.FiniteKernelOfIsolatedFibrePoint` proves that a homomorphism
of group schemes over an algebraically closed field, whose source is locally of finite type and
quasi-compact over the field, has finite kernel as soon as a single closed point of the source is
isolated in its fibre. All declarations are in the namespace `Langlands.GroupScheme`.

## Main result

```lean
theorem isFinite_kernel_of_isolatedInFibre {G H : Grp (Over (Spec (CommRingCat.of k)))}
    (f : G ⟶ H) [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
    (x₀ : G.X.left) (hx₀ : IsClosed ({x₀} : Set G.X.left))
    (hiso : ∀ y : G.X.left, y ⤳ x₀ → f.hom.hom.left y = f.hom.hom.left x₀ → y = x₀) :
    IsFinite (kernel f).X.hom
```

Here `k` is an algebraically closed field (`[Field k] [IsAlgClosed k]`), `G` and `H` are group
objects in schemes over `Spec k`, and `kernel f` is the scheme-theoretic kernel
`Langlands.GroupScheme.kernel` (the pullback of `f` along the unit of `H`). The hypothesis
`hiso` says that `x₀` is the only point of the fibre `f⁻¹(f x₀)` that specializes to `x₀`.
In the language of algebraic groups: if `f` is quasi-finite at one closed point, the kernel
is a finite group scheme. This is the standard translation argument for algebraic groups:
over an algebraically closed field the fibres of `f` through closed points are translates of
one another, so isolation at one closed point gives isolation at all of them, in particular
along the kernel.

## Proof

- `finite_of_noetherianSpace_of_t1Space`: a Noetherian, quasi-sober `T₁` space is finite.
  Its irreducible components are finitely many, each is the closure of a generic point, and
  closures of points are singletons in a `T₁` space.
- `isolatedInFibre_of_iso`: if automorphisms `α` of `X` and `β` of `Y` satisfy
  `α ≫ f = f ≫ β`, then isolation of `x` in its fibre gives isolation of `α x` in its fibre.
- `isolatedInFibre_of_closedPoint`: isolation of one closed point `x₀` gives isolation of
  every closed point `w`. Closed points are `k`-points (`pointEquivClosedPoint`, as `k` is
  algebraically closed and `G` is locally of finite type); with `x'`, `y'` the `k`-points at
  `x₀` and `w`, the right translation `α = (· x'⁻¹) ≫ (· y')` of `G` sends `x₀` to `w`
  (`ReducedSubgroup.point_comp_mulRight`) and the corresponding translation `β` of `H`
  satisfies `α ≫ f = f ≫ β` (`HomIsogeny.translation_naturality`).
- `isFinite_kernel_of_isolatedInFibre`: the inclusion of the kernel is a closed immersion
  (base change of the unit section of `H`, a closed immersion over a field). Every point `z` of
  the kernel specializes to a closed point `w` of `G` (as `G` is quasi-compact), and `w` lies
  in the kernel because the unit point of `H` is closed. Since `w` is isolated in its fibre,
  `z = w`, so every point of the kernel is closed. The kernel is quasi-compact and locally of
  finite type over `k`, hence a Noetherian `T₁` scheme and finite as a space; it is therefore
  locally quasi-finite over `k`, and `IsFinite.of_locallyQuasiFinite` concludes, the base
  `Spec k` being Artinian.
