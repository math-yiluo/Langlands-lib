# Vectors of admissible `(𝔤_ℂ, K)`-modules are `Z(𝔤_ℂ)`-finite

Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group, `K = R.maximalCompact`,
`𝔤_ℂ = R.complexLieAlgebra`, and `(ρ, π)` a `(𝔤_ℂ, K)`-module on `V` (`R.IsGKModule ρ π`).
The ambient algebra, the group and the representation space may lie in independent universes.
The main theorem is

```
isEnvelopingCenterFinite_of_admissible (hGK : R.IsGKModule ρ π)
    (hadm : IsAdmissibleGKModule ρ)
    (hZ : ∀ k : K, ∀ z ∈ R.envelopingCenter, R.envelopingAdjoint k z = z) (v : V) :
  IsEnvelopingCenterFinite R π v
```

where `IsEnvelopingCenterFinite R π v` (module
`Langlands.Representation.RealReductive.AnalyticMatrixCoefficientStatement`) says that the
vectors `z · v`, `z` in the centre `Z(𝔤_ℂ)` of the enveloping algebra acting through the lift
of `π`, span a finite-dimensional space.

The hypothesis `hZ` holds for groups of inner type (`RealReductiveGroup.IsInnerType`): there
the extension of `Ad(g)` to the enveloping algebra fixes `Z(𝔤_ℂ)` for every `g ∈ G`. This is
the second part of `Langlands.RealReductive.innerType` (module
`Langlands.Representation.RealReductive.InnerTypeProof`). The third part of `innerType` derives
inner type from the property `RealReductiveGroup.IsConnectedRealPoints`: `G` maps onto the hull
of `R`, and the hull lies in the Zariski closure of its identity component. This property does
not ask `G` itself to be connected. `GL_n(ℝ)`, for instance, is disconnected for `n ≥ 1`, since
the sign of the determinant separates the identity from `diag(−1, 1, …, 1)`. For `glReal n` and
`glComplex n` the property is `glRealConnectedRealPoints` and `glComplexConnectedRealPoints`
(modules `Langlands.Representation.RealReductive.Instances.GLRealConnectedRealPointsProof` and
`...GLComplexConnectedRealPointsProof`). So `hZ` holds for both groups.

## Declarations

- `pairAdjoint_eq_complexAdjoint`: the adjoint action of `k ∈ K` in the Harish-Chandra pair of
  `R` is the complexified adjoint action of `k` as an element of `G`.
- `repEquiv ρ k`: `ρ(k)` as a linear automorphism.
- `rep_lift_eq`: `ρ(k) π(u) = π(Ad(k) u) ρ(k)` for `u` in the enveloping algebra, where `π` also
  denotes its lift to the enveloping algebra. Both sides, as algebra maps of `u`
  (conjugation by `ρ(k)` after the lift, and the lift after `Ad(k)`), agree on `𝔤_ℂ` by the
  compatibility condition of a `(𝔤_ℂ, K)`-module, hence everywhere by
  `UniversalEnvelopingAlgebra.hom_ext`.
- `isEnvelopingCenterFinite_of_admissible`.

## Proof

Let `W` be the span of the orbit `ρ(K) v`, finite-dimensional because the module is `K`-finite,
with a basis `ℂ^d ≅ W` and the continuous matrix representation `τ` of `K` on `ℂ^d` given by
this basis (`KFiniteDual.subMatrix`). For `z ∈ Z(𝔤_ℂ)`, the map `ℂ^d ≅ W → V`, `w ↦ π(z) w`,
intertwines `τ` with `ρ`: by `rep_lift_eq` and `hZ`, `ρ(k) π(z) = π(Ad(k) z) ρ(k) = π(z) ρ(k)`.
So it lies in the space `H = gkIntertwiners ρ d τ`, which is finite-dimensional by admissibility.
Every value of a map in `H` lies in the range of the linear map `KFiniteDual.evalSum H` on the
finite-dimensional space `(Fin d → H)` (`KFiniteDual.apply_mem_range_evalSum`, module
`Langlands.Representation.KFiniteDual`). Hence all `π(z) v` lie in one finite-dimensional
subspace.

## Sources

The statement is the elementary direction of the relation between admissibility and
finiteness under the centre. N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988,
Corollary 3.4.7, printed p. 84, gives the converse for finitely generated modules. It is a
consequence of Harish-Chandra's Theorem 3.4.1 there, and it gives admissibility from
finiteness under the algebra `Z_G` of `Ad(G)`-invariant elements of `Z(𝔤_ℂ)`. By 3.4.1, `Z_G`
is all of `Z(𝔤_ℂ)` when `G` is of inner type. The analyticity theorem 3.4.9, printed p. 85,
assumes for a Hilbert representation that the Casimir operator acts finitely on every vector of
`H_K`. `Langlands.RealReductive.AnalyticMatrixCoefficientStatement` instead asks the vectors
under consideration to be finite under the whole centre `Z(𝔤_ℂ)` (`IsEnvelopingCenterFinite`).
This is a stronger premise than the Casimir condition, and it is the premise this module
supplies.
