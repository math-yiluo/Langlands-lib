# The upper ramification groups at a point of a finite cover, computed in the completion of the base

Module `Langlands.Correspondence.Laumon.CoverCompletionUpperRamification`, namespace
`Langlands.Henniart.Laumon`.

## Statement

`CoverCompletionUpperRamificationStatement` uses the universe `u` of the curves.

```lean
def Langlands.Henniart.Laumon.CoverCompletionUpperRamificationStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (X Y : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    [QuasiCompact X.hom] [IsIntegral X.left]
    [SmoothOfRelativeDimension 1 Y.hom] [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
    [QuasiCompact Y.hom] [IsIntegral Y.left]
    (f : Y ⟶ X) [IsFinite f.left] (hgen : f.left (genericPoint Y.left) = genericPoint X.left)
    (_ : letI := (f.left.functionFieldMap hgen).hom.toAlgebra
      Algebra.IsSeparable X.left.functionField Y.left.functionField),
    letI := (f.left.functionFieldMap hgen).hom.toAlgebra
    haveI : FiniteDimensional X.left.functionField Y.left.functionField :=
      f.left.finiteDimensional_functionField hgen
    ∀ (τ : SeparableClosure Y.left.functionField ≃+* SeparableClosure X.left.functionField)
      (hτ : ∀ a : X.left.functionField,
        τ (algebraMap Y.left.functionField (SeparableClosure Y.left.functionField)
            (algebraMap X.left.functionField Y.left.functionField a)) =
          algebraMap X.left.functionField (SeparableClosure X.left.functionField) a)
      (x : X.left.finitePoints) (cx : PointCompletionChoice X.left x.1)
      (s : Gal(SeparableClosure X.left.functionField/X.left.functionField))
      (y : Y.left.finitePoints), f.left y.1 = x.1 →
      ∀ c : PointCompletionChoice Y.left y.1,
        (∀ a : SeparableClosure Y.left.functionField,
          cx.datum.sepValuation (s (τ a)) ≤ 1 ↔ c.datum.sepValuation a ≤ 1) →
        haveI := finiteDimensional_pointCoverCompletionField cx τ hτ s
        letI S := Langlands.Ramification.Local.localTopologicalData
          (LaurentSeries cx.datum.κ) (pointCoverCompletionField cx τ s)
        letI := S.topology
        letI := S.valuativeRel
        letI := S.valuativeExtension
        letI := S.localField
        ∀ v : ℝ, 0 < v →
          (Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup
              (pointCoverCompletionField cx τ s) (SeparableClosure (LaurentSeries cx.datum.κ))
              v).map (pointCoverCompletionHom cx τ s) =
            (Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup
              (LaurentSeries c.datum.κ) (SeparableClosure (LaurentSeries c.datum.κ)) v).map
              ((AlgEquiv.restrictScalarsHom Y.left.functionField).comp
                c.datum.φ.toMulEquiv.toMonoidHom)
```

The statement is read with the Library's valuation on Laurent series,
`Langlands.LocalField.Laurent.valuativeRel`, installed as a local instance. In words:

* `f : Y ⟶ X` is a finite morphism of smooth separated quasi-compact integral curves of finite
  type over a finite field `k`, mapping the generic point of `Y` to that of `X` (`hgen`), with
  `K(Y) / K(X)` separable;
* `τ : K(Y)^sep ≃ K(X)^sep` is a ring isomorphism restricting to the identity of `K(X)` (`hτ`);
* `x` is a closed point of `X` with a completion choice `cx`, whose datum has residue field
  `κ = cx.datum.κ`, embedding `ι = cx.datum.ι : K(X)^sep → F^sep` for `F = κ((t))`, and
  isomorphism `φ` from `Gal(F^sep/F)` onto the decomposition group of its place
  (`PointCompletionChoice`, `PlaceCompletionDatum`);
* `s ∈ Gal(K(X)^sep/K(X))`, `y` is a closed point of `Y` with `f y = x`, and `c` is a completion
  choice at `y` such that `a ↦ v_x(s (τ a))` (with `v_x = cx.datum.sepValuation`) and
  `c.datum.sepValuation` have the same elements of value at most one in `K(Y)^sep`.

Let `E = pointCoverCompletionField cx τ s` (module
`Langlands.Correspondence.Laumon.CoverCompletionField`), the intermediate field `F(ι(s(τ(K(Y)))))`
of `F^sep / F`, finite over `F` (`finiteDimensional_pointCoverCompletionField`) and given the
local-field structure `Langlands.Ramification.Local.localTopologicalData F E` (the spectral norm
extending the norm of `F`). Let `κ_E = pointCoverCompletionHom cx τ s : Gal(F^sep/E) →* Gal(K(Y)^sep/K(Y))`
be `σ ↦ τ⁻¹ s⁻¹ φ(σ) s τ`. The statement asserts that for every `v > 0`, `κ_E` maps the upper
ramification group `G^v` of `E` (`localAbsoluteUpperRamificationGroup`, module
`Langlands.LocalFactor.Ramification.Herbrand.GeneralAbsolute`) onto the image of the upper
ramification group `G^v` of `κ_y((t))`, for `κ_y = c.datum.κ`, under the isomorphism `c.datum.φ`
followed by the inclusion of the decomposition group in `Gal(K(Y)^sep/K(Y))`.

## Mathematical content

The hypothesis says that `v_x ∘ s ∘ τ` and `c.datum.sepValuation` are equivalent valuations on
`K(Y)^sep`. Classically the field `E`, the composite of `F`
with the image of `K(Y)` under `ι ∘ s ∘ τ`, realizes the completion of `K(Y)` at `y`
(Serre, *Local Fields* (`serre-1979-local-fields`), II §3, Theorem 1 and Corollary 1,
printed pp. 30–31). The comparison can use the decomposition field of the place of `c`
as a common dense subfield of `E` and `κ_y((t))`. The two embeddings induce the same
valuation relation there, giving an isomorphism of valued fields `θ : E ≅ κ_y((t))`.
An extension of `θ` to the separable closures can be chosen to intertwine the embeddings
of `K(Y)^sep`, giving `Θ : F^sep ≅ κ_y((t))^sep`. Then
`c.datum.φ(Θ σ Θ⁻¹)` and `κ_E(σ)` act on `K(Y)^sep` in the same way for `σ ∈ Gal(F^sep/E)`:
both homomorphisms are isomorphisms onto the decomposition group of the place of `c`, and they
differ by conjugation with `Θ`.

The upper ramification groups of a local field are defined from its valuation alone: the lower
numbering of a finite Galois extension by the valuation of the extension, the upper numbering by
Herbrand's function, and the groups of the absolute Galois group by restriction to the finite
Galois subextensions (Serre, IV §1 and IV §3, printed pp. 61–62 and 73–76). In the Library,
`localAbsoluteUpperRamificationGroup K Ω v` consists of the automorphisms of `Ω` whose restriction
to every finite Galois subextension `L` lies in the upper ramification group of `L / K` for the
norm defined by the valuation of `K`. So conjugation by `Θ` carries the groups `G^v` of `E` onto
those of `κ_y((t))`. The statement uses the indices `v > 0` on which the Swan integrals depend,
as in `cardinalSwan` in `Langlands.Correspondence.Laumon.TorsionFiniteLowerStarSwanReduction` and
`torsionCompletionSwan` in `Langlands.Correspondence.Laumon.EulerPoincare`.
