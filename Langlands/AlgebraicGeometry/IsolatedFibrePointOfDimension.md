# A point isolated in its fibre from a lower bound on the dimension of the image

The module `Langlands.AlgebraicGeometry.IsolatedFibrePointOfDimension` shows the following.
Let the source be smooth of relative dimension `d` and quasi-compact over a field `k`, let the
target be locally of finite type over `k`, and let the closure of the image of a `k`-morphism
between them have dimension at least `d`. Then the morphism is quasi-finite at some closed point
of the source. All declarations are in the namespace
`Langlands.AlgebraicGeometry.IsolatedFibrePoint`.

## Main result

```lean
theorem exists_isolated_of_le_topologicalKrullDim {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (q : Y ⟶ Spec (CommRingCat.of k)) (a : X ⟶ Y)
    (ha : a ≫ q = p) (d : ℕ) [SmoothOfRelativeDimension d p] [QuasiCompact p]
    [LocallyOfFiniteType q]
    (hdim : (d : WithBot ℕ∞) ≤ topologicalKrullDim (closure (Set.range a))) :
    ∃ x : X, IsClosed ({x} : Set X) ∧ ∀ y : X, y ⤳ x → a y = a x → y = x
```

So `X` is smooth of relative dimension `d` and quasi-compact over `k`, `Y` is locally of finite
type over `k`, `a` is a `k`-morphism, and the closure of its image has topological Krull
dimension at least `d`. Then some closed point `x` of `X` is the only point of its fibre
`a⁻¹(a x)` specializing to `x`, that is, `a` is quasi-finite at `x`. This is a consequence of
the theorem on the dimension of fibres (Hartshorne, *Algebraic Geometry*, II Exercise 3.22);
the module proves it directly with transcendence degrees of residue fields.

## Proof

Write `trdeg(x)` for the transcendence degree over `k` of the residue field at `x`
(`Scheme.residueFieldTrdeg` from the WeilConjectures package).

- `quasiFiniteAt_of_isolated`: a morphism locally of finite type is quasi-finite at a point
  that no other point of its fibre specializes to or from. The fibre is locally Noetherian. In
  an affine neighbourhood of the fibre point, the singleton is closed and has no proper
  generalization, so it is open
  (`FiberGeneralization.isOpen_singleton_of_isClosed_of_forall_specializes`), and
  `Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber` applies.
- `isolated_of_quasiFiniteAt`: conversely, at a point of quasi-finiteness no other point of
  the fibre specializes to it, the point being open in its fibre.
- `residueFieldTrdeg_genericPoint_le`: on an integral scheme `U` smooth of relative dimension
  `d` over `k`, the generic point has `trdeg ≤ d`. On an affine chart, the transcendence
  degree of the function field equals the Krull dimension of the coordinate ring
  (`genericResidueTrdeg_affineChart`, `ringKrullDim_eq_finiteTypeDomainDimension`), which is
  at most `d` by `fieldSmoothTopologicalKrullDim`.
- `exists_isolated_of_residueFieldTrdeg_le`: on an integral `U` locally of finite type over
  `k`, if `b : U ⟶ Z` satisfies `trdeg(η) ≤ trdeg(b η)` at the generic point `η`, then `b` is
  quasi-finite at `η`: any other point `y` of the fibre has `trdeg(y) < trdeg(η)`
  (`residueFieldTrdeg_lt_of_ne_genericPoint`) and `trdeg(b y) ≤ trdeg(y)`
  (`residueFieldTrdeg_le_of_fieldHom`), contradicting `b y = b η`. The quasi-finite locus is
  open (`Scheme.Hom.isOpen_quasiFiniteAt`), and `U` is a Jacobson space, so the locus contains
  a closed point, which is isolated by `isolated_of_quasiFiniteAt`.
- `exists_genericPoint_component`: for an irreducible component `C` of `X`, the open
  complement of the other components is integral (`X` is reduced, being smooth over a field:
  `SmoothReducedProof.isReduced_of_smooth_over_field`). Its generic point `t` is the generic
  point of `C`, has `trdeg(t) ≤ d`, and if `trdeg(t) ≤ trdeg(a t)` the previous step gives a
  closed point of `X` isolated in its `a`-fibre.
- `exists_isolated_of_le_topologicalKrullDim`: suppose no closed point is isolated. Then for
  each of the finitely many irreducible components `C` (`X` is Noetherian), with generic point
  `t_C`, `trdeg(a t_C) < trdeg(t_C) ≤ d`. The closure of the image of `a` is the union of the
  closures of the points `a t_C`, and each of these has dimension at most
  `trdeg(a t_C) ≤ d - 1` (`Scheme.topologicalKrullDim_closure_singleton_le_of_residueFieldTrdeg_le`).
  Hence `topologicalKrullDim (closure (Set.range a)) ≤ d - 1`
  (`topologicalKrullDim_le_of_forall_exists_specializes`), contradicting `hdim` (if the image
  is empty its dimension is `⊥`, again a contradiction). The helper
  `cardinal_le_pred_of_lt` turns the strict cardinal inequality into `≤ d - 1` and `1 ≤ d`.
