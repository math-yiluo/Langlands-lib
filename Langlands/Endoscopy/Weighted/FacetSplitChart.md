# Split Lie coordinates for a reductive group over a field

This module defines `SplitChart R k`. It holds split Lie coordinates for a
connected reductive group `G` over a field `k`, for a root subsystem `R` of a
based root datum `D`, with the full character lattice `D.X` kept. The
geometric Lie algebra is taken over `kbar = AlgebraicClosure k`. The fields are
those of `Chart` (module `FacetChart`) with the local field `F` replaced by `k`,
its separable closure replaced by `kbar`, and the conjugator `g` omitted:

- `G : GroupScheme (Spec k)`. It is affine, of locally finite type and smooth,
  and `redG : IsConnectedReductive G`.
- `p : GaloisPinningData k kbar G`, a `k`-torus of `G` with a pinning of the
  base change `G_kbar`. The field `split` asks that the ordinary Galois action
  `p.galoisAction σ` on the root datum be trivial for every
  `σ ∈ Gal(kbar/k)`. So the torus is split over `k`, and `G` is split.
- `L : LeviCoordinates p.toSplitPinning D R`, which identifies the characters
  and roots of the pinned torus with `D.X` and `R`.
- `raw a` for `a ∈ R`: nonzero vectors in the root spaces of `G_kbar` for the
  weights `L.weight (root a)`.
- `expand : ToralPoint D kbar × (R → kbar) ≃ₗ[kbar] Lie(G)(kbar)`. On the first
  factor it is the toral tangent vector with coordinates `L.coordinates X`
  (`toral`). On the second factor it is `z ↦ ∑ a, z a • root a` (`roots`). Here
  `root a` is the image of `raw a` under `Lie.kernelBaseChangeLinearEquiv`.

`point h` is the geometric point of `G` given by a point `h` of the pinned
torus.

## Conditions

- `FromWords w`: every `raw a` is the image of the pinning root vector of
  `w.start a` under the product of Kostant lifts of the simple reflections
  listed by `w.word a`. This is the formula of `Chart.FromWords`.
- `Restricts C E h j`: `j : E.G ⟶ C.G` is a closed subgroup. Every torus
  point of `C` comes from a torus point of `E` with the same character values.
  On Lie algebras, `j` carries `E.expand (X, z)` to
  `C.expand (X, insertRoots h z)`. This is `Chart.Restricts`.
- `NormalizedBy w`: an ambient split chart on `W ⊇ R` whose root vectors come
  from the words `w` restricts to the given chart. This is `Chart.NormalizedBy`.
- `Rational`: the arithmetic Galois group acts on the geometric Lie algebra
  through its action on coordinates. That is,
  `σ • expand (X, 0) = expand (σ ∘ X, 0)` and `σ • root a = root a`. The
  toral and root coordinates are thus defined over `k`.

A Chevalley group over `k` with a pinning, its root vectors produced from the
pinning by the same words, satisfies these conditions. That is the geometric
group of the cyclic gradings in `FacetGeometricGrading`. In Fintzen, *On the
Moy–Prasad filtration*, proof of Theorem 4.1.1, it is the split reductive group
with the root datum of the given group, defined over `ℤ[1/e]` and reduced to
the residue field. This module states the definitions only. It proves no
existence or uniqueness result.
