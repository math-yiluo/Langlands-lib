/-
The proofs of `Langlands.AlgebraicGeometry.Scheme.Hom.ramificationIndex_eq_ramificationIdx` and
`Langlands.AlgebraicGeometry.Scheme.Hom.finsum_ramificationIndex_mul_degreeOver` are
adapted from the proof of `AlgebraicGeometry.Scheme.finsum_ord_eq_finrank` in weil-conjectures
(https://github.com/formal-arithmetic-geometry/weil-conjectures) at commit
a25955cde4f85f67bef3149a6efc3efe20c22132, file
`WeilConjectures/AlgebraicGeometry/Curve/SerreDuality.lean`,
Copyright (c) 2026 Claude, Apache License 2.0. See licenses/WeilConjectures/LICENSE.
Modified in Langlands-lib, 30 November 2026: drop the properness of the target and the algebraic
closedness of the base field; split off the comparison of the ramification index with the
ramification index of a prime on an affine chart
(`Scheme.Hom.ramificationIndex_eq_ramificationIdx`); weight each point by the degree of its
residue field over the base field, computing the inertia degree as a degree of residue fields of
`Spec` (`inertiaDeg_eq_finrank_residueFieldMap`) and degrees in a tower
(`Scheme.Hom.degreeOver_comp_eq`); state the result for the ramification index
`AlgebraicGeometry.Scheme.Hom.ramificationIndex` and the degree of the extension of function
fields.
-/
import Langlands.MathlibBase
import Langlands.AlgebraicGeometry.CurveFinitePullbackDegree
import WeilConjectures.AlgebraicGeometry.Curve.SerreDuality
import WeilConjectures.AlgebraicGeometry.Curve.DivisorPullback
import WeilConjectures.AlgebraicGeometry.Sites.EtaleTopologicalInvariance.PropertyC
import WeilConjectures.PointCount

/-!
# The fundamental identity `Σ e_y f_y = n` for finite morphisms of curves

Let `k` be a field, `X` and `Y` integral `k`-schemes smooth of relative dimension one, and
`f : Y ⟶ X` a finite morphism over `k` mapping the generic point of `Y` to that of `X`, with
`n = [κ(Y) : κ(X)]` the degree of the extension of function fields. This file proves that for every
closed point `x` of `X`
`Σ_{f(y) = x} e_y · [κ(y) : k] = n · [κ(x) : k]`,
where `e_y` is the ramification index (`AlgebraicGeometry.Scheme.Hom.ramificationIndex`) and
`[κ(z) : k]` the degree of the residue field (`AlgebraicGeometry.Scheme.Hom.degreeOver`). Since
`[κ(y) : k] = f_y · [κ(x) : k]` with `f_y = [κ(y) : κ(x)]` the residue degree, this is the
fundamental identity `Σ_y e_y f_y = n` (Serre, *Local Fields*, I §4, Prop. 10, pp. 14–15)
multiplied by `[κ(x) : k]`. When `κ(Y) / κ(X)` is separable, it also proves that `e_y = 1` for
the closed points `y` over a dense open of `X`.

## Main results

* `Langlands.AlgebraicGeometry.Scheme.Hom.degreeOver_comp_eq`: for `g : X ⟶ Y` and
  `f : Y ⟶ Spec k`, `[κ(x) : k] = [κ(g x) : k] · [κ(x) : κ(g x)]`.
* `Langlands.AlgebraicGeometry.inertiaDeg_eq_finrank_residueFieldMap`: for a ring map
  `φ : A ⟶ B` and a prime `q` of `B`, the inertia degree of `q` over `A` is the degree of the
  residue field map of `Spec φ` at `q`.
* `Langlands.AlgebraicGeometry.Scheme.Hom.ramificationIndex_eq_ramificationIdx`: on an affine
  chart `W ∋ f y`, `e_y` is the ramification index over `Γ(X, W)` of the prime of
  `Γ(Y, f⁻¹ W)` corresponding to a closed point `y`.
* `Langlands.AlgebraicGeometry.Scheme.Hom.finsum_ramificationIndex_mul_degreeOver`: the identity
  above.
* `Langlands.AlgebraicGeometry.Scheme.Hom.exists_opens_ramificationIndex_eq_one`: if moreover
  `κ(Y) / κ(X)` is separable, there is an open `V ∋ η_X` of `X` with `e_y = 1` for every closed
  point `y` with `f y ∈ V`.
* `Langlands.AlgebraicGeometry.CurveFundamentalIdentityStatement`: the identity as a proposition,
  proved by `Langlands.AlgebraicGeometry.curveFundamentalIdentity`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits IsLocalRing

namespace Langlands.AlgebraicGeometry

section Tower

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

/-- **Degrees of points in a tower.** For `g : X ⟶ Y` and `f : Y ⟶ Spec k`,
`[κ(x) : k] = [κ(g x) : k] · [κ(x) : κ(g x)]`, the last degree for the residue field map of
`g` (all degrees with the junk value `0` for infinite extensions). -/
theorem Scheme.Hom.degreeOver_comp_eq (g : X ⟶ Y) (f : Y.Hom (Spec (.of k))) (x : X) :
    letI := (g.residueFieldMap x).hom.toAlgebra
    (g ≫ f).degreeOver x =
      f.degreeOver (g x) * Module.finrank (Y.residueField (g x)) (X.residueField x) := by
  let := (f.residueFieldAlgebraMap (g x)).toAlgebra
  let := ((g ≫ f).residueFieldAlgebraMap x).toAlgebra
  let := (g.residueFieldMap x).hom.toAlgebra
  have : IsScalarTower k (Y.residueField (g x)) (X.residueField x) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by
      change (g ≫ f).residueFieldAlgebraMap x c = _
      rw [Scheme.Hom.residueFieldAlgebraMap_comp]
      rfl
  exact (Module.finrank_mul_finrank k (Y.residueField (g x)) (X.residueField x)).symm

end Tower

section Inertia

/-- **The inertia degree as a degree of residue fields of `Spec`.** For a ring map `φ : A ⟶ B`
and a prime `q` of `B`, the inertia degree of `q` over `A` is the degree of the residue field
map of `Spec φ` at `q`. -/
theorem inertiaDeg_eq_finrank_residueFieldMap {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (q : Spec B) :
    letI := φ.hom.toAlgebra
    letI := ((Spec.map φ).residueFieldMap q).hom.toAlgebra
    q.asIdeal.inertiaDeg A =
      Module.finrank ((Spec A).residueField (Spec.map φ q)) ((Spec B).residueField q) := by
  let _ := φ.hom.toAlgebra
  have : q.asIdeal.IsPrime := q.isPrime
  set p : Ideal A := q.asIdeal.under A
  have : p.IsPrime := Ideal.IsPrime.under A q.asIdeal
  have hp : p = q.asIdeal.comap φ.hom := rfl
  let _ : Algebra p.ResidueField q.asIdeal.ResidueField :=
    (Ideal.ResidueField.map p q.asIdeal φ.hom hp).toAlgebra
  have : IsScalarTower A p.ResidueField q.asIdeal.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      rw [RingHom.algebraMap_toAlgebra, Ideal.ResidueField.map_algebraMap,
        IsScalarTower.algebraMap_apply A B q.asIdeal.ResidueField]
      rfl
  rw [Ideal.inertiaDeg_eq_of_isFractionRing p q.asIdeal p.ResidueField q.asIdeal.ResidueField]
  let _ := ((Spec.map φ).residueFieldMap q).hom.toAlgebra
  let i : (Spec A).residueField (Spec.map φ q) ≃+* p.ResidueField :=
    (Scheme.Spec.residueFieldIso A (Spec.map φ q)).commRingCatIsoToRingEquiv
  let j : (Spec B).residueField q ≃+* q.asIdeal.ResidueField :=
    (Scheme.Spec.residueFieldIso B q).commRingCatIsoToRingEquiv
  refine (Algebra.finrank_eq_of_equiv_equiv i j ?_).symm
  ext a
  have h := congr($(Spec.residueFieldMap_residueFieldIso_hom φ q) a)
  exact h.symm

end Inertia

section Fundamental

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [IsIntegral X]
  [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of k))] [IsIntegral Y]

set_option maxHeartbeats 400000 in
/-- **The ramification index on an affine chart.** Let `f : Y ⟶ X` be a finite morphism over a
field `k` of integral schemes smooth of relative dimension one over `k`, mapping the generic point
to the generic point, `W` an affine open of `X`, and `y` a closed point of `Y` with `f y ∈ W`.
Then the ramification index `e_y` is the ramification index (`Ideal.ramificationIdx`) over
`Γ(X, W)` of the prime of `Γ(Y, f⁻¹ W)` corresponding to `y`. -/
theorem Scheme.Hom.ramificationIndex_eq_ramificationIdx (f : Y ⟶ X)
    [f.IsOver (Spec (.of k))] [IsFinite f] (hgen : f (genericPoint Y) = genericPoint X)
    {W : X.Opens} (hW : IsAffineOpen W) {y : Y} (hyW : f y ∈ W) (hy : IsClosed {y}) :
    haveI : IsLocallyNoetherian Y := by
      have := SmoothOfRelativeDimension.smooth 1 (Y ↘ Spec (.of k))
      exact LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
    letI := (f.appLE W (f ⁻¹ᵁ W) le_rfl).hom.toAlgebra
    f.ramificationIndex y =
      (((hW.preimage f).primeIdealOf ⟨y, hyW⟩).asIdeal.ramificationIdx Γ(X, W) : ℤ) := by
  classical
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have := SmoothOfRelativeDimension.smooth 1 (Y ↘ Spec (.of k))
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  have : Flat f := Scheme.Hom.flat_of_apply_genericPoint_eq_genericPoint (k := k) f hgen
  have hU : IsAffineOpen (f ⁻¹ᵁ W) := hW.preimage f
  let φ : Γ(X, W) ⟶ Γ(Y, f ⁻¹ᵁ W) := f.appLE W (f ⁻¹ᵁ W) le_rfl
  let : Algebra Γ(X, W) Γ(Y, f ⁻¹ᵁ W) := φ.hom.toAlgebra
  have hx : IsClosed {f y} := by
    rw [← Set.image_singleton]
    exact f.isClosedMap _ hy
  -- a uniformizer `t` at `f y`, as a section on an open `V ∋ f y`
  obtain ⟨_, hdvrX⟩ := Scheme.isDiscreteValuationRing_stalk_of_isClosed (X ↘ Spec (.of k)) hx
  have hε : maximalIdeal (X.presheaf.stalk (f y)) = Ideal.span
      {Classical.epsilon fun t ↦ maximalIdeal (X.presheaf.stalk (f y)) = Ideal.span {t}} := by
    refine Classical.epsilon_spec (p := fun t ↦ maximalIdeal (X.presheaf.stalk (f y)) =
      Ideal.span {t}) ?_
    obtain ⟨t, ht⟩ := (IsPrincipalIdealRing.principal (maximalIdeal (X.presheaf.stalk (f y)))).1
    exact ⟨t, ht⟩
  obtain ⟨V, hxV, t, hgerm⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf
    (Classical.epsilon fun t ↦ maximalIdeal (X.presheaf.stalk (f y)) = Ideal.span {t})
  have ht : maximalIdeal (X.presheaf.stalk (f y)) =
      Ideal.span {X.presheaf.germ V (f y) hxV t} := hgerm ▸ hε
  -- `𝒪_{Y,y}` is a discrete valuation ring and `𝒪_{X,f y} ⟶ 𝒪_{Y,y}` is injective
  obtain ⟨_, hdvr⟩ := Scheme.isDiscreteValuationRing_stalk_of_isClosed (Y ↘ Spec (.of k)) hy
  have hcoh : Order.coheight y = 1 := by
    have := Scheme.ringKrullDim_stalk_eq_one_of_isClosed (Y ↘ Spec (.of k)) hy
    rw [ringKrullDim_stalk_eq_coheight] at this
    exact_mod_cast this
  have hinjy : Function.Injective (f.stalkMap y) := by
    algebraize [(f.stalkMap y).hom]
    have : Module.Flat (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) := Flat.stalkMap f y
    have : IsLocalHom (algebraMap (X.presheaf.stalk (f y)) (Y.presheaf.stalk y)) :=
      inferInstanceAs (IsLocalHom (f.stalkMap y).hom)
    have := Module.FaithfullyFlat.of_flat_of_isLocalHom
      (A := X.presheaf.stalk (f y)) (B := Y.presheaf.stalk y)
    exact FaithfulSMul.algebraMap_injective _ _
  have hgt : X.presheaf.germ V _ hxV t ≠ 0 := by
    intro h
    rw [h, Ideal.span_singleton_eq_bot.mpr rfl] at ht
    exact IsDiscreteValuationRing.not_a_field _ ht
  have hs0 : Y.presheaf.germ (f ⁻¹ᵁ V) y hxV (f.app V t) ≠ 0 := by
    rw [← Scheme.Hom.germ_stalkMap_apply]
    exact (map_ne_zero_iff _ hinjy).mpr hgt
  rw [f.ramificationIndex_eq y hxV t hgerm, Scheme.ord_algebraMap_stalk hcoh hs0]
  -- the ramification index of the prime of `y` is the order of vanishing of `f^♯ t`
  let q := hU.primeIdealOf ⟨y, hyW⟩
  let p := (hW.primeIdealOf ⟨f y, hyW⟩).asIdeal
  have : q.asIdeal.LiesOver p := by
    refine ⟨?_⟩
    have := congrArg PrimeSpectrum.asIdeal
      (IsAffineOpen.comap_primeIdealOf_appLE W hW (f ⁻¹ᵁ W) hU le_rfl hyW)
    simp only [PrimeSpectrum.comap_asIdeal] at this
    exact this.symm
  let := TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨y, hyW⟩ : f ⁻¹ᵁ W)
  have hloc := hU.isLocalization_stalk ⟨y, hyW⟩
  let : Algebra Γ(X, W) (Y.presheaf.stalk y) :=
    ((algebraMap Γ(Y, f ⁻¹ᵁ W) (Y.presheaf.stalk y)).comp φ.hom).toAlgebra
  have : IsScalarTower Γ(X, W) Γ(Y, f ⁻¹ᵁ W) (Y.presheaf.stalk y) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨f y, hyW⟩
  have hlocX := hW.isLocalization_stalk ⟨f y, hyW⟩
  have hcomp : algebraMap Γ(X, W) (Y.presheaf.stalk y) =
      (f.stalkMap y).hom.comp (algebraMap Γ(X, W) (X.presheaf.stalk (f y))) := by
    ext a
    change Y.presheaf.germ (f ⁻¹ᵁ W) y hyW (f.appLE W (f ⁻¹ᵁ W) le_rfl a) =
      f.stalkMap y (X.presheaf.germ W (f y) hyW a)
    rw [Scheme.Hom.appLE_eq_app]
    exact (Scheme.Hom.germ_stalkMap_apply f W y hyW a).symm
  have hs : p.map (algebraMap Γ(X, W) (Y.presheaf.stalk y)) =
      Ideal.span {Y.presheaf.germ (f ⁻¹ᵁ V) y hxV (f.app V t)} := by
    rw [hcomp, ← Ideal.map_map, IsLocalization.AtPrime.map_eq_maximalIdeal, ht,
      Ideal.map_span, Set.image_singleton, Scheme.Hom.germ_stalkMap_apply]
  rw [Ideal.ramificationIdx_eq_ord p q.asIdeal _ hs]

set_option maxHeartbeats 800000 in
/-- **The fundamental identity `Σ_{y ↦ x} e_y f_y = n`** (Serre, *Local Fields*, I §4, Prop. 10,
pp. 14–15, for an affine neighbourhood of `x` and its preimage). Let `f : Y ⟶ X` be a finite morphism over a field
`k` of integral schemes smooth of relative dimension one over `k`, mapping the generic point to
the generic point, and `n = [κ(Y) : κ(X)]`. For every closed point `x` of `X`,
`Σ_{f(y) = x} e_y [κ(y) : k] = n [κ(x) : k]`, where `e_y` is the ramification index
`AlgebraicGeometry.Scheme.Hom.ramificationIndex`. -/
theorem Scheme.Hom.finsum_ramificationIndex_mul_degreeOver (f : Y ⟶ X)
    [f.IsOver (Spec (.of k))] [IsFinite f] (hgen : f (genericPoint Y) = genericPoint X) {x : X}
    (hx : IsClosed {x}) :
    haveI : IsLocallyNoetherian Y := by
      have := SmoothOfRelativeDimension.smooth 1 (Y ↘ Spec (.of k))
      exact LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
    letI := (f.functionFieldMap hgen).hom.toAlgebra
    ∑ᶠ (y : Y) (_ : f y = x), f.ramificationIndex y * ((Y ↘ Spec (.of k)).degreeOver y : ℤ) =
      Module.finrank X.functionField Y.functionField * ((X ↘ Spec (.of k)).degreeOver x : ℤ) := by
  classical
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have := SmoothOfRelativeDimension.smooth 1 (Y ↘ Spec (.of k))
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  have : Flat f := Scheme.Hom.flat_of_apply_genericPoint_eq_genericPoint (k := k) f hgen
  -- an affine open `W ∋ x`, and its affine preimage
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  replace hW : IsAffineOpen W := hW
  have hU : IsAffineOpen (f ⁻¹ᵁ W) := hW.preimage f
  have := hW.isOpenImmersion_fromSpec
  have := hU.isOpenImmersion_fromSpec
  let φ : Γ(X, W) ⟶ Γ(Y, f ⁻¹ᵁ W) := f.appLE W (f ⁻¹ᵁ W) le_rfl
  let : Algebra Γ(X, W) Γ(Y, f ⁻¹ᵁ W) := φ.hom.toAlgebra
  have : Module.Finite Γ(X, W) Γ(Y, f ⁻¹ᵁ W) := by
    have := f.finite_app W hW
    rwa [← Scheme.Hom.appLE_eq_app] at this
  have : Module.Flat Γ(X, W) Γ(Y, f ⁻¹ᵁ W) :=
    HasRingHomProperty.appLE @Flat f inferInstance ⟨W, hW⟩ ⟨_, hU⟩ le_rfl
  have : Nonempty W := ⟨⟨x, hxW⟩⟩
  let p := (hW.primeIdealOf ⟨x, hxW⟩).asIdeal
  have : Fintype (p.primesOver Γ(Y, f ⁻¹ᵁ W)) :=
    (Algebra.QuasiFinite.finite_primesOver p).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p Γ(Y, f ⁻¹ᵁ W)
  -- the rank of `Γ(Y, f⁻¹ W)` over `Γ(X, W)` is `n`
  have hpb : IsPullback hU.fromSpec (Spec.map φ) f hW.fromSpec :=
    (IsOpenImmersion.isPullback (Spec.map φ) hU.fromSpec hW.fromSpec f
      (IsAffineOpen.SpecMap_appLE_fromSpec f hW hU le_rfl).symm
      (by rw [hU.opensRange_fromSpec, hW.opensRange_fromSpec])).flip
  have hrank : f.finrank (genericPoint X) = Module.finrank Γ(X, W) Γ(Y, f ⁻¹ᵁ W) := by
    have hη : genericPoint X ∈ W :=
      (genericPoint_spec X).mem_open_set_iff W.2 |>.mpr ⟨x, trivial, hxW⟩
    have h₁ := Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb (hW.primeIdealOf ⟨_, hη⟩)
    rw [hW.fromSpec_primeIdealOf] at h₁
    rw [← h₁, show φ = CommRingCat.ofHom (algebraMap Γ(X, W) Γ(Y, f ⁻¹ᵁ W)) from rfl,
      Scheme.Hom.finrank_SpecMap_algebraMap, Module.rankAtStalk_eq,
      Ideal.finrank_fiber_eq_finrank]
  have hn := Scheme.Hom.finrank_eq_finrank_functionField_of_apply_genericPoint (k := k) f hgen
    (genericPoint X)
  rw [← hn, hrank, ← hsum]
  -- reindex the points over `x` by the primes over `p`
  let G : Y → ℤ := fun y ↦ f.ramificationIndex y * ((Y ↘ Spec (.of k)).degreeOver y : ℤ)
  change ∑ᶠ (y : Y) (_ : y ∈ {y | f y = x}), G y = _
  let e : p.primesOver Γ(Y, f ⁻¹ᵁ W) → Y := fun q ↦ hU.fromSpec ⟨q.1, q.2.1⟩
  have he : Function.Injective e := fun q q' h ↦
    Subtype.ext (congrArg PrimeSpectrum.asIdeal (hU.fromSpec.isOpenEmbedding.injective h))
  have hφq (q : p.primesOver Γ(Y, f ⁻¹ᵁ W)) :
      Spec.map φ ⟨q.1, q.2.1⟩ = hW.primeIdealOf ⟨x, hxW⟩ :=
    PrimeSpectrum.ext (Ideal.LiesOver.over (P := q.1) (p := p)).symm
  have hfe (q : p.primesOver Γ(Y, f ⁻¹ᵁ W)) : f (e q) = x := by
    calc f (e q) = hW.fromSpec (Spec.map φ ⟨q.1, q.2.1⟩) :=
          (congrArg (fun g ↦ g ⟨q.1, q.2.1⟩)
            (IsAffineOpen.SpecMap_appLE_fromSpec f hW hU le_rfl)).symm
      _ = x := by rw [hφq]; exact hW.fromSpec_primeIdealOf _
  have hrange : Set.range e = {y | f y = x} := by
    ext y
    refine ⟨fun ⟨q, hq⟩ ↦ hq ▸ hfe q, fun hy ↦ ?_⟩
    have hyU : y ∈ f ⁻¹ᵁ W := by
      change f y ∈ W
      rw [show f y = x from hy]; exact hxW
    have hc := IsAffineOpen.comap_primeIdealOf_appLE W hW (f ⁻¹ᵁ W) hU le_rfl hyU
    refine ⟨⟨(hU.primeIdealOf ⟨y, hyU⟩).asIdeal, inferInstance, ⟨?_⟩⟩, ?_⟩
    · change p = Ideal.comap φ.hom (hU.primeIdealOf ⟨y, hyU⟩).asIdeal
      have := congrArg PrimeSpectrum.asIdeal hc
      simp only [PrimeSpectrum.comap_asIdeal] at this
      rw [this]
      exact congrArg (fun z : W ↦ (hW.primeIdealOf z).asIdeal)
        (Subtype.ext (show f y = x from hy).symm)
    · exact hU.fromSpec_primeIdealOf ⟨y, hyU⟩
  rw [← hrange, finsum_mem_range he, finsum_eq_sum_of_fintype]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hpmax : p.IsMaximal := hW.primeIdealOf_isMaximal_of_isClosed ⟨x, hxW⟩ hx
  have : q.1.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := Γ(X, W)) _
    ((Ideal.LiesOver.over (P := q.1) (p := p)) ▸ hpmax)
  -- the degree of `e q` is the inertia degree times the degree of `x`
  have hdeg : ((Y ↘ Spec (.of k)).degreeOver (e q) : ℤ) =
      (q.1.inertiaDeg Γ(X, W) : ℤ) * ((X ↘ Spec (.of k)).degreeOver x : ℤ) := by
    let r : Spec Γ(Y, f ⁻¹ᵁ W) := ⟨q.1, q.2.1⟩
    have h₁ : (Y ↘ Spec (.of k)).degreeOver (e q) =
        (hU.fromSpec ≫ (Y ↘ Spec (.of k))).degreeOver r :=
      (Scheme.Hom.degreeOver_comp_of_isIso hU.fromSpec (Y ↘ Spec (.of k)) r).symm
    have h₂ : hU.fromSpec ≫ (Y ↘ Spec (.of k)) =
        Spec.map φ ≫ (hW.fromSpec ≫ (X ↘ Spec (.of k))) := by
      rw [← comp_over f (Spec (.of k)), ← Category.assoc,
        ← IsAffineOpen.SpecMap_appLE_fromSpec f hW hU le_rfl, Category.assoc]
    have h₃ : (hW.fromSpec ≫ (X ↘ Spec (.of k))).degreeOver (Spec.map φ r) =
        (X ↘ Spec (.of k)).degreeOver x := by
      rw [Scheme.Hom.degreeOver_comp_of_isIso, hφq, hW.fromSpec_primeIdealOf]
    have h₄ := Scheme.Hom.degreeOver_comp_eq (Spec.map φ) (hW.fromSpec ≫ (X ↘ Spec (.of k))) r
    have h₅ := inertiaDeg_eq_finrank_residueFieldMap φ r
    rw [h₂] at h₁
    rw [h₁, h₄, h₃, ← h₅, mul_comm]
    push_cast
    rfl
  -- the ramification index of `e q` is the ramification index of `q`
  have hxy : f (e q) = x := hfe q
  have hxU : e q ∈ f ⁻¹ᵁ W := show f (e q) ∈ W from hxy ▸ hxW
  have hpq : hU.primeIdealOf ⟨e q, hxU⟩ = ⟨q.1, q.2.1⟩ := by
    generalize hr : (⟨q.1, q.2.1⟩ : PrimeSpectrum Γ(Y, f ⁻¹ᵁ W)) = r
    have h : (⟨e q, hxU⟩ : (f ⁻¹ᵁ W : Y.Opens)) = hU.isoSpec.inv r := by
      apply Subtype.ext
      change hU.fromSpec ⟨q.1, q.2.1⟩ = (f ⁻¹ᵁ W).ι (hU.isoSpec.inv r)
      rw [hr]
      exact (congrArg (fun g ↦ g r) hU.isoSpec_inv_ι).symm
    rw [IsAffineOpen.primeIdealOf, h]
    exact congrArg (fun g ↦ g r) hU.isoSpec.inv_hom_id
  have hyc : IsClosed {e q} := f.isClosed_singleton_of_apply (hxy ▸ hx)
  change f.ramificationIndex (e q) * _ = _
  rw [Scheme.Hom.ramificationIndex_eq_ramificationIdx (k := k) f hgen hW hxU hyc, hpq, hdeg,
    ← mul_assoc]

set_option maxHeartbeats 800000 in
/-- **Generic unramifiedness.** Let `f : Y ⟶ X` be a finite morphism over a field `k` of integral
schemes smooth of relative dimension one over `k`, mapping the generic point to the generic
point, with `κ(Y) / κ(X)` separable. Then there is an open `V` of `X` containing the generic point
such that every closed point `y` of `Y` with `f y ∈ V` has ramification index `e_y = 1`. -/
theorem Scheme.Hom.exists_opens_ramificationIndex_eq_one (f : Y ⟶ X)
    [f.IsOver (Spec (.of k))] [IsFinite f] (hgen : f (genericPoint Y) = genericPoint X)
    (hsep : letI := (f.functionFieldMap hgen).hom.toAlgebra
      Algebra.IsSeparable X.functionField Y.functionField) :
    haveI : IsLocallyNoetherian Y := by
      have := SmoothOfRelativeDimension.smooth 1 (Y ↘ Spec (.of k))
      exact LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
    ∃ V : X.Opens, genericPoint X ∈ V ∧
      ∀ y : Y, f y ∈ V → IsClosed {y} → f.ramificationIndex y = 1 := by
  classical
  have := SmoothOfRelativeDimension.smooth 1 (Y ↘ Spec (.of k))
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  -- an affine open `W` containing the generic point, and its affine preimage
  obtain ⟨_, ⟨W, hW, rfl⟩, hηW, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
  replace hW : IsAffineOpen W := hW
  have hU : IsAffineOpen (f ⁻¹ᵁ W) := hW.preimage f
  have hηU : genericPoint Y ∈ f ⁻¹ᵁ W := show f (genericPoint Y) ∈ W from hgen ▸ hηW
  have : Nonempty W := ⟨⟨_, hηW⟩⟩
  have : Nonempty (f ⁻¹ᵁ W) := ⟨⟨_, hηU⟩⟩
  let φ : Γ(X, W) ⟶ Γ(Y, f ⁻¹ᵁ W) := f.appLE W (f ⁻¹ᵁ W) le_rfl
  let : Algebra Γ(X, W) Γ(Y, f ⁻¹ᵁ W) := φ.hom.toAlgebra
  have : Module.Finite Γ(X, W) Γ(Y, f ⁻¹ᵁ W) := by
    have := f.finite_app W hW
    rwa [← Scheme.Hom.appLE_eq_app] at this
  -- the generic point of `Spec Γ(Y, f⁻¹ W)` is unramified over `Γ(X, W)`
  have hbot : (⊥ : PrimeSpectrum Γ(Y, f ⁻¹ᵁ W)) ∈
      Algebra.unramifiedLocus Γ(X, W) Γ(Y, f ⁻¹ᵁ W) := by
    let := (f.functionFieldMap hgen).hom.toAlgebra
    let : Algebra Γ(X, W) Y.functionField :=
      ((algebraMap Γ(Y, f ⁻¹ᵁ W) Y.functionField).comp (algebraMap Γ(X, W) Γ(Y, f ⁻¹ᵁ W))).toAlgebra
    have : IsScalarTower Γ(X, W) Γ(Y, f ⁻¹ᵁ W) Y.functionField :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower Γ(X, W) X.functionField Y.functionField := by
      refine IsScalarTower.of_algebraMap_eq fun a ↦ ?_
      change Y.presheaf.germ (f ⁻¹ᵁ W) (genericPoint Y) hηU (f.appLE W (f ⁻¹ᵁ W) le_rfl a) =
        f.functionFieldMap hgen (X.presheaf.germ W (genericPoint X) hηW a)
      rw [Scheme.Hom.appLE_eq_app, Scheme.Hom.functionFieldMap, CommRingCat.comp_apply,
        ← CommRingCat.comp_apply (X.presheaf.germ W _ hηW), TopCat.Presheaf.germ_stalkSpecializes,
        Scheme.Hom.germ_stalkMap_apply]
    have := functionField_isFractionRing_of_isAffineOpen X W hW
    have := functionField_isFractionRing_of_isAffineOpen Y (f ⁻¹ᵁ W) hU
    have : Algebra.FormallyUnramified Γ(X, W) X.functionField :=
      .of_isLocalization (nonZeroDivisors Γ(X, W))
    have : Algebra.FormallyUnramified X.functionField Y.functionField := .of_isSeparable _ _
    have : Algebra.FormallyUnramified Γ(X, W) Y.functionField :=
      .comp Γ(X, W) X.functionField Y.functionField
    let L := Localization.AtPrime (⊥ : Ideal Γ(Y, f ⁻¹ᵁ W))
    have hcompl : (⊥ : Ideal Γ(Y, f ⁻¹ᵁ W)).primeCompl = nonZeroDivisors Γ(Y, f ⁻¹ᵁ W) := by
      ext a
      simp [Ideal.primeCompl, mem_nonZeroDivisors_iff_ne_zero]
    have : IsFractionRing Γ(Y, f ⁻¹ᵁ W) L := by
      rw [IsFractionRing, ← hcompl]
      infer_instance
    let e : Y.functionField ≃ₐ[Γ(Y, f ⁻¹ᵁ W)] L :=
      IsLocalization.algEquiv (nonZeroDivisors Γ(Y, f ⁻¹ᵁ W)) Y.functionField L
    exact Algebra.FormallyUnramified.of_equiv (e.restrictScalars Γ(X, W))
  -- the image of the ramified locus misses the generic point of `Spec Γ(X, W)`
  set Z : Set (PrimeSpectrum Γ(Y, f ⁻¹ᵁ W)) := (Algebra.unramifiedLocus Γ(X, W) Γ(Y, f ⁻¹ᵁ W))ᶜ
  have hZ : IsClosed Z := Algebra.isOpen_unramifiedLocus.isClosed_compl
  have hint : φ.hom.IsIntegral := (RingHom.finite_algebraMap.mpr inferInstance).to_isIntegral
  have hZ' : IsClosed (PrimeSpectrum.comap φ.hom '' Z) :=
    PrimeSpectrum.isClosedMap_comap_of_isIntegral φ.hom hint Z hZ
  have hbotA : (⊥ : PrimeSpectrum Γ(X, W)) ∉ PrimeSpectrum.comap φ.hom '' Z := by
    rintro ⟨q, hqZ, hq⟩
    have : q.asIdeal = ⊥ := Ideal.eq_bot_of_under_eq_bot (R := Γ(X, W))
      (congrArg PrimeSpectrum.asIdeal hq)
    exact hqZ (show q ∈ Algebra.unramifiedLocus _ _ from
      (PrimeSpectrum.ext this : q = ⊥) ▸ hbot)
  -- the open `V` of `X`
  have hηA : hW.primeIdealOf ⟨genericPoint X, hηW⟩ = ⊥ := by
    rw [hW.primeIdealOf_genericPoint, genericPoint_eq_bot_of_affine]
  refine ⟨⟨hW.fromSpec '' (PrimeSpectrum.comap φ.hom '' Z)ᶜ,
    hW.fromSpec.isOpenEmbedding.isOpenMap _ hZ'.isOpen_compl⟩,
    ⟨(⊥ : PrimeSpectrum Γ(X, W)), hbotA, by rw [← hηA]; exact hW.fromSpec_primeIdealOf _⟩, ?_⟩
  rintro y ⟨a, ha, hay⟩ hy
  have hyW : f y ∈ W := by
    rw [← hay]
    exact hW.range_fromSpec.subset (Set.mem_range_self a)
  have haeq : a = hW.primeIdealOf ⟨f y, hyW⟩ :=
    hW.fromSpec.isOpenEmbedding.injective
      (hay.trans (hW.fromSpec_primeIdealOf ⟨f y, hyW⟩).symm)
  set q := hU.primeIdealOf ⟨y, hyW⟩
  have hq : q ∈ Algebra.unramifiedLocus Γ(X, W) Γ(Y, f ⁻¹ᵁ W) := by
    by_contra hqZ
    exact ha ⟨q, hqZ, (IsAffineOpen.comap_primeIdealOf_appLE W hW (f ⁻¹ᵁ W) hU le_rfl hyW).trans
      haeq.symm⟩
  have : Algebra.IsUnramifiedAt Γ(X, W) q.asIdeal := hq
  rw [Scheme.Hom.ramificationIndex_eq_ramificationIdx (k := k) f hgen hW hyW hy,
    Ideal.ramificationIdx_eq_one q.asIdeal Γ(X, W), Nat.cast_one]

end Fundamental

/-- **The fundamental identity for finite morphisms of curves** (Serre, *Local Fields*, I §4,
Prop. 10, pp. 14–15, multiplied by the degree of the residue field of `x`). Let `k` be a field,
`X` and `Y` integral `k`-schemes smooth of relative dimension one over `k`, `f : Y ⟶ X` a finite
morphism over `k` mapping the generic point of `Y` to the generic point of `X`, and
`n = [κ(Y) : κ(X)]`. For every closed point `x` of `X`,
`Σ_{f(y) = x} e_y [κ(y) : k] = n [κ(x) : k]`, where `e_y` is the ramification index
`AlgebraicGeometry.Scheme.Hom.ramificationIndex` and `[κ(z) : k]` is
`AlgebraicGeometry.Scheme.Hom.degreeOver` of the structure morphism. -/
def CurveFundamentalIdentityStatement : Prop :=
  ∀ (k : Type u) [Field k] (X Y : Scheme.{u}) [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [IsIntegral X]
    [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of k))] [IsIntegral Y]
    (f : Y ⟶ X) [f.IsOver (Spec (.of k))] [IsFinite f]
    (hgen : f (genericPoint Y) = genericPoint X) (x : X), IsClosed {x} →
    haveI : IsLocallyNoetherian Y := by
      have := SmoothOfRelativeDimension.smooth 1 (Y ↘ Spec (.of k))
      exact LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
    letI := (f.functionFieldMap hgen).hom.toAlgebra
    ∑ᶠ (y : Y) (_ : f y = x), f.ramificationIndex y * ((Y ↘ Spec (.of k)).degreeOver y : ℤ) =
      Module.finrank X.functionField Y.functionField * ((X ↘ Spec (.of k)).degreeOver x : ℤ)

/-- Proof of `CurveFundamentalIdentityStatement`. -/
theorem curveFundamentalIdentity : CurveFundamentalIdentityStatement.{u} := by
  intro k _ X Y _ _ _ _ _ _ f _ _ hgen x hx
  exact Scheme.Hom.finsum_ramificationIndex_mul_degreeOver f hgen hx

end Langlands.AlgebraicGeometry
