import Langlands.Geometry.Building.TameDescent.CoprimeTorusNorm
import Langlands.Geometry.Building.TameDescent.RamifiedTorusFiltration
import Langlands.Geometry.Building.Kottwitz.ValuationAutomorphismInvariance

/-! # Torus depth reflection along a ramified extension of coprime degree

Let `L/F` be a finite extension of non-archimedean local fields, `K → K'` the induced map of
maximal unramified extensions (inside separable closures identified by `j`), and `T` a torus
over `K`. If `K'/K` is finite Galois of degree prime to the degree of a finite Galois splitting
field `E` of `T`, then a point of `T(K)` lies in the depth-zero subgroup of `T` exactly when its
image in `T(K')` lies in the depth-zero subgroup of `T_{K'}`
(`MaximalUnramified.comap_localTorusFiltration_zero_of_coprime`). For weakly induced `T` and
`T_{K'}` and ramification index `e`, the same holds for the minimal congruent subgroups at
depths `r > 0` and `e·r` (`MaximalUnramified.comap_minimalCongruentPoints_mulDepth_of_coprime`).
Both are collected in `RamifiedTorusPointReflectionStatement`, proved by
`ramifiedTorusPointReflection`.

The depth-zero subgroups are the norm-bounded subgroups `torusNormIwahori` of the splitting
fields `E` and `M`, where `M ⊆ L^sep` is the field generated over `K'` by the image of `E`
under `j` (`transportedCompositum`). Restriction `Gal(M/K') → Gal(E/K)` is bijective by the
coprimality of degrees (`transportedCompositum_restrictNormal_bijective`), and the comparison
is then `coprimeTorusNormComparison`. The positive depths reduce to depth zero by
`MaximalUnramified.comap_localTorusFiltration_mulDepth`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped NNReal CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalField Langlands.LocalGalois.Separable

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace Langlands.Geometry.Building

section TransportedCompositum

variable {k K Ω₁ Ω₂ : Type u} [Field k] [Field K] [Field Ω₁] [Field Ω₂]
  [Algebra k K] [Algebra k Ω₁] [Algebra K Ω₂]
  (j : Ω₁ ≃+* Ω₂) (hj : ∀ a : k, j (algebraMap k Ω₁ a) = algebraMap K Ω₂ (algebraMap k K a))

/-- The embedding `K → Ω₁` obtained by composing `K → Ω₂` with `j⁻¹`; it is `k`-linear. -/
def transportedBaseEmbedding : K →ₐ[k] Ω₁ where
  toRingHom := (j.symm : Ω₂ →+* Ω₁).comp (algebraMap K Ω₂)
  commutes' a := by
    change j.symm (algebraMap K Ω₂ (algebraMap k K a)) = algebraMap k Ω₁ a
    rw [← hj, RingEquiv.symm_apply_apply]

/-- The image of `K` in `Ω₁` under `j⁻¹`, a field between `k` and `Ω₁`. -/
abbrev transportedBase : IntermediateField k Ω₁ := (transportedBaseEmbedding j hj).fieldRange

/-- `K` is isomorphic over `k` to its image `transportedBase j hj`. -/
def transportedBaseEquiv : K ≃ₐ[k] transportedBase j hj :=
  AlgEquiv.ofBijective
    { toFun := fun c => ⟨transportedBaseEmbedding j hj c, AlgHom.mem_fieldRange.2 ⟨c, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b)
      commutes' := fun a => Subtype.ext ((transportedBaseEmbedding j hj).commutes a) }
    ⟨fun a b h => (transportedBaseEmbedding j hj).toRingHom.injective (congrArg Subtype.val h),
      fun x => by
        obtain ⟨c, hc⟩ := AlgHom.mem_fieldRange.1 x.2
        exact ⟨c, Subtype.ext hc⟩⟩

theorem coe_transportedBaseEquiv (c : K) :
    ((transportedBaseEquiv j hj c : transportedBase j hj) : Ω₁) = j.symm (algebraMap K Ω₂ c) :=
  rfl

variable (E : IntermediateField k Ω₁)

/-- The image under `j` of the compositum of `E` with the image of `K`: a field between `K`
and `Ω₂`, the compositum of `K` with the image `j(E)`. -/
def transportedCompositum : IntermediateField K Ω₂ :=
  ((transportedBase j hj ⊔ E).toSubfield.map (j : Ω₁ →+* Ω₂)).toIntermediateField
    (fun c => Subfield.mem_map.2 ⟨transportedBaseEmbedding j hj c,
      (le_sup_left : transportedBase j hj ≤ transportedBase j hj ⊔ E)
        (AlgHom.mem_fieldRange.2 ⟨c, rfl⟩),
      j.apply_symm_apply _⟩)

theorem mem_transportedCompositum (y : Ω₂) :
    y ∈ transportedCompositum j hj E ↔ ∃ x ∈ transportedBase j hj ⊔ E, j x = y :=
  Subfield.mem_map

/-- The `k`-algebra structure of `transportedCompositum j hj E` through `K`. -/
instance transportedCompositum.instAlgebraBase : Algebra k (transportedCompositum j hj E) :=
  ((algebraMap K (transportedCompositum j hj E)).comp (algebraMap k K)).toAlgebra

instance transportedCompositum.instIsScalarTowerBase :
    IsScalarTower k K (transportedCompositum j hj E) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- `j` restricts to an isomorphism over `k` from the compositum of `E` with the image of `K`
onto `transportedCompositum j hj E`. -/
def transportedCompositumEquiv :
    ↥(transportedBase j hj ⊔ E) ≃ₐ[k] transportedCompositum j hj E :=
  AlgEquiv.ofBijective
    { toFun := fun x => ⟨j x, (mem_transportedCompositum j hj E _).2 ⟨x, x.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one j)
      map_mul' := fun x y => Subtype.ext (map_mul j (x : Ω₁) (y : Ω₁))
      map_zero' := Subtype.ext (map_zero j)
      map_add' := fun x y => Subtype.ext (map_add j (x : Ω₁) (y : Ω₁))
      commutes' := fun a => Subtype.ext (hj a) }
    ⟨fun x y h => Subtype.ext (j.injective (congrArg Subtype.val h)),
      fun y => by
        obtain ⟨x, hx, hxy⟩ := (mem_transportedCompositum j hj E _).1 y.2
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

theorem coe_transportedCompositumEquiv (x : ↥(transportedBase j hj ⊔ E)) :
    ((transportedCompositumEquiv j hj E x : transportedCompositum j hj E) : Ω₂) = j x :=
  rfl

/-- The `E`-algebra structure of `transportedCompositum j hj E` given by `j`. -/
instance transportedCompositum.instAlgebraTop : Algebra E (transportedCompositum j hj E) :=
  ((transportedCompositumEquiv j hj E).toAlgHom.comp
    (IntermediateField.inclusion le_sup_right)).toRingHom.toAlgebra

theorem transportedCompositum_algebraMap_top (x : E) :
    ((algebraMap E (transportedCompositum j hj E) x : transportedCompositum j hj E) : Ω₂) = j x :=
  rfl

instance transportedCompositum.instIsScalarTowerTop :
    IsScalarTower k E (transportedCompositum j hj E) :=
  IsScalarTower.of_algebraMap_eq fun a =>
    (((transportedCompositumEquiv j hj E).toAlgHom.comp
      (IntermediateField.inclusion le_sup_right)).commutes a).symm

section Galois

variable [FiniteDimensional k K] [IsGalois k K] [FiniteDimensional k E] [IsGalois k E]

instance transportedBase.instFiniteDimensional : FiniteDimensional k (transportedBase j hj) :=
  (transportedBaseEquiv j hj).toLinearEquiv.finiteDimensional

instance transportedBase.instIsGalois : IsGalois k (transportedBase j hj) :=
  IsGalois.of_algEquiv (transportedBaseEquiv j hj)

instance transportedCompositum.instFiniteDimensionalBase :
    FiniteDimensional k (transportedCompositum j hj E) :=
  (transportedCompositumEquiv j hj E).toLinearEquiv.finiteDimensional

instance transportedCompositum.instIsGaloisBase : IsGalois k (transportedCompositum j hj E) :=
  IsGalois.of_algEquiv (transportedCompositumEquiv j hj E)

instance transportedCompositum.instFiniteDimensional :
    FiniteDimensional K (transportedCompositum j hj E) :=
  FiniteDimensional.right k K _

instance transportedCompositum.instIsGalois : IsGalois K (transportedCompositum j hj E) :=
  IsGalois.tower_top_of_isGalois k K _

instance transportedCompositum.instFiniteDimensionalTop :
    FiniteDimensional E (transportedCompositum j hj E) :=
  FiniteDimensional.right k E _

instance transportedCompositum.instIsGaloisTop : IsGalois E (transportedCompositum j hj E) :=
  IsGalois.tower_top_of_isGalois k E _

/-- If `[K : k]` and `[E : k]` are coprime, restriction from `Gal(M/K)` to `Gal(E/k)` is
bijective, for `M = transportedCompositum j hj E`. -/
theorem transportedCompositum_restrictNormal_bijective
    (hc : (Module.finrank k K).Coprime (Module.finrank k E)) :
    Function.Bijective (fun σ : transportedCompositum j hj E ≃ₐ[K] transportedCompositum j hj E =>
      (σ.restrictScalars k).restrictNormal E) := by
  let : Algebra (transportedBase j hj) ↥(transportedBase j hj ⊔ E) :=
    (IntermediateField.inclusion le_sup_left).toAlgebra
  let : Algebra E ↥(transportedBase j hj ⊔ E) :=
    (IntermediateField.inclusion le_sup_right).toAlgebra
  let : IsScalarTower k (transportedBase j hj) ↥(transportedBase j hj ⊔ E) :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower k E ↥(transportedBase j hj ⊔ E) := IsScalarTower.of_algebraMap_eq' rfl
  have hc₁ : (Module.finrank k (transportedBase j hj)).Coprime (Module.finrank k E) := by
    rwa [← (transportedBaseEquiv j hj).toLinearEquiv.finrank_eq]
  have hR : Function.Bijective
      (fun τ : ↥(transportedBase j hj ⊔ E) ≃ₐ[transportedBase j hj] ↥(transportedBase j hj ⊔ E) =>
        (τ.restrictScalars k).restrictNormal E) :=
    restrictNormal_bijective_of_coprime (transportedBase j hj) E hc₁
  let eM := transportedCompositumEquiv j hj E
  have hfix (c : K) : eM (algebraMap (transportedBase j hj) _ (transportedBaseEquiv j hj c)) =
      algebraMap K (transportedCompositum j hj E) c :=
    Subtype.ext (j.apply_symm_apply _)
  let Φ : (transportedCompositum j hj E ≃ₐ[K] transportedCompositum j hj E) ≃
      (↥(transportedBase j hj ⊔ E) ≃ₐ[transportedBase j hj] ↥(transportedBase j hj ⊔ E)) :=
    { toFun := fun σ => AlgEquiv.ofRingEquiv
        (f := (eM.toRingEquiv.trans σ.toRingEquiv).trans eM.symm.toRingEquiv) (fun x => by
          obtain ⟨c, rfl⟩ := (transportedBaseEquiv j hj).surjective x
          change eM.symm (σ (eM (algebraMap _ _ (transportedBaseEquiv j hj c)))) = _
          rw [hfix, σ.commutes, ← hfix, AlgEquiv.symm_apply_apply])
      invFun := fun τ => AlgEquiv.ofRingEquiv
        (f := (eM.symm.toRingEquiv.trans τ.toRingEquiv).trans eM.toRingEquiv) (fun c => by
          change eM (τ (eM.symm (algebraMap K _ c))) = _
          rw [← hfix, AlgEquiv.symm_apply_apply, τ.commutes, hfix])
      left_inv := fun σ => by
        refine AlgEquiv.ext fun x => ?_
        change eM (eM.symm (σ (eM (eM.symm x)))) = σ x
        rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
      right_inv := fun τ => by
        refine AlgEquiv.ext fun x => ?_
        change eM.symm (eM (τ (eM.symm (eM x)))) = τ x
        rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] }
  have hcomp : (fun σ : transportedCompositum j hj E ≃ₐ[K] transportedCompositum j hj E =>
      (σ.restrictScalars k).restrictNormal E) =
      (fun τ : ↥(transportedBase j hj ⊔ E) ≃ₐ[transportedBase j hj] ↥(transportedBase j hj ⊔ E) =>
        (τ.restrictScalars k).restrictNormal E) ∘ Φ := by
    funext σ
    apply AlgEquiv.ext
    intro x
    apply (algebraMap E (transportedCompositum j hj E)).injective
    rw [AlgEquiv.restrictNormal_commutes]
    change _ = eM (algebraMap E ↥(transportedBase j hj ⊔ E)
      (((Φ σ).restrictScalars k).restrictNormal E x))
    rw [AlgEquiv.restrictNormal_commutes]
    change σ (eM (algebraMap E _ x)) = eM (eM.symm (σ (eM (algebraMap E _ x))))
    rw [AlgEquiv.apply_symm_apply]
  rw [hcomp]
  exact hR.comp Φ.bijective

end Galois

end TransportedCompositum

/-- A torus over `k` split by `E` is split, after base change to `K`, by any field `M`
containing both `K` and `E` compatibly over `k`. -/
theorem isSplitTorus_baseChange_of_square (k K E M : Type u) [Field k] [Field K] [Field E]
    [Field M] [Algebra k K] [Algebra k E] [Algebra k M] [Algebra K M] [Algebra E M]
    [IsScalarTower k K M] [IsScalarTower k E M]
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (hE : IsSplitTorus (baseChanged k E T.toGrp)) :
    IsSplitTorus (baseChanged K M
      ((CommGroupScheme.baseChange (baseMap k K)).obj T).toGrp) :=
  (IsSplitTorus.baseChange_fieldTower_iff k K M T.toGrp).mp (hE.baseChange_fieldTower k E M T.toGrp)

/-- The coprime norm comparison `coprimeTorusNormComparison`, with the two invariance
hypotheses on `vM` deduced from invariance under `Gal(M/k)`. -/
theorem coprimeTorusNormComparison_of_invariant (k K L M : Type u) [Field k] [Field K] [Field L]
    [Field M] [Algebra k K] [Algebra k L] [Algebra k M] [Algebra K M] [Algebra L M]
    [IsScalarTower k K M] [IsScalarTower k L M]
    (T : CommGroupScheme (Spec (CommRingCat.of k))) [IsAffine T.X.left]
    [IsAffine ((CommGroupScheme.baseChange (baseMap k K)).obj T).X.left]
    [FiniteDimensional k K] [IsGalois k K] [FiniteDimensional k L] [IsGalois k L]
    [FiniteDimensional k M] [IsGalois k M] [FiniteDimensional K M] [IsGalois K M]
    [FiniteDimensional L M] [IsGalois L M]
    (vL : Valuation L ℝ≥0) (vM : Valuation M ℝ≥0) [vL.HasExtension vM]
    (hc : (Module.finrank k K).Coprime (Module.finrank k L))
    (hAut : Function.Bijective (fun σ : M ≃ₐ[K] M => (σ.restrictScalars k).restrictNormal L))
    (hInv₁ : ∀ (σ : L ≃ₐ[k] L) (z : L), vL (σ z) = vL z)
    (hInv : ∀ (σ : M ≃ₐ[k] M) (z : M), vM (σ z) = vM z) :
    (torusNormIwahori K M vM ((CommGroupScheme.baseChange (baseMap k K)).obj T)).comap
        (rationalExtend k K T.toGrp) =
      torusNormIwahori k L vL T :=
  coprimeTorusNormComparison k K L M T vL vM hc hAut hInv₁
    (fun σ z => hInv (σ.restrictScalars k) z) (fun σ z => hInv (σ.restrictScalars k) z)

/-- A Galois-invariance criterion: if the restriction of `w` to `K` is equivalent to a
nontrivial Henselian real valuation, then `w` is invariant under `Gal(M/K)`. -/
theorem valuation_invariant_of_isEquiv {K M : Type u} [Field K] [Field M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M] (v : Valuation K ℝ≥0) (hv : v.IsNontrivial)
    [HenselianLocalRing v.valuationSubring] (w : Valuation M ℝ≥0)
    (hw : (w.comap (algebraMap K M)).IsEquiv v) (σ : M ≃ₐ[K] M) (z : M) : w (σ z) = w z := by
  have : HenselianLocalRing (w.comap (algebraMap K M)).valuationSubring := by
    rw [(Valuation.isEquiv_iff_valuationSubring _ _).mp hw]
    infer_instance
  exact Langlands.FieldTheory.realValuation_invariant_of_finiteGalois _
    (Valuation.isNontrivial_of_isEquiv hw.symm hv) w rfl σ z

namespace MaximalUnramified

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (L : IntermediateField F (SeparableClosure F)) [FiniteDimensional F L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension F L]
  (j : SeparableClosure F ≃ₐ[L] SeparableClosure L)
  [Algebra (inertiaFixedField F) (inertiaFixedField L)]

local notation "K" => inertiaFixedField F
local notation "K'" => inertiaFixedField L
local notation "Ω" => SeparableClosure F
local notation "Ω'" => SeparableClosure L

local notation "T'" T => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (baseMap K K')) T

/-- The identification `j` of separable closures carries the inclusion of the lower maximal
unramified field to the composite of `K → K'` with the inclusion of the upper one. -/
theorem sepClosureEquiv_algebraMap (hj : algebraMap K K' = inertiaFixedFieldMap F L j) (a : K) :
    j.toRingEquiv (algebraMap K Ω a) = algebraMap K' Ω' (algebraMap K K' a) := by
  rw [hj]
  rfl

set_option maxHeartbeats 400000 in
/-- The field `M ⊆ Ω'` generated over `K'` by the image under `j` of `E` splits `T_{K'}` when
`E` splits `T`. -/
theorem transportedCompositum_isSplitTorus
    (hj : algebraMap K K' = inertiaFixedFieldMap F L j) (E : IntermediateField K Ω)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (hE : IsSplitTorus (baseChanged K E T.toGrp)) :
    IsSplitTorus (baseChanged K'
      (transportedCompositum j.toRingEquiv (sepClosureEquiv_algebraMap F L j hj) E)
      (T' T).toGrp) :=
  @isSplitTorus_baseChange_of_square K K' E
    (transportedCompositum j.toRingEquiv (sepClosureEquiv_algebraMap F L j hj) E)
    _ _ _ _ _ _ _ _ _
    (transportedCompositum.instIsScalarTowerBase j.toRingEquiv
      (sepClosureEquiv_algebraMap F L j hj) E)
    (transportedCompositum.instIsScalarTowerTop j.toRingEquiv
      (sepClosureEquiv_algebraMap F L j hj) E)
    T hE

set_option maxHeartbeats 400000 in
/-- The valuation of the field `M ⊆ Ω'` of `transportedCompositum_isSplitTorus` (restricted
from `Ω'`) extends the valuation of `E` along the embedding `E → M` given by `j`. -/
theorem transportedCompositum_hasExtension
    (hj : algebraMap K K' = inertiaFixedFieldMap F L j) (E : IntermediateField K Ω) :
    (intermediateValuation F E).HasExtension (intermediateValuation L
      (transportedCompositum j.toRingEquiv (sepClosureEquiv_algebraMap F L j hj) E)) :=
  ⟨fun a b => (sepClosureValuation_le_iff F L j a b).symm⟩

set_option maxHeartbeats 400000 in
/-- The valuation of the field `M ⊆ Ω'` of `transportedCompositum_isSplitTorus` restricts on `K`
to a valuation equivalent to the valuation of `K`. -/
theorem transportedCompositum_valuation_isEquiv
    (hj : algebraMap K K' = inertiaFixedFieldMap F L j) (E : IntermediateField K Ω) :
    ((intermediateValuation L
        (transportedCompositum j.toRingEquiv (sepClosureEquiv_algebraMap F L j hj) E)).comap
      (algebraMap K
        (transportedCompositum j.toRingEquiv (sepClosureEquiv_algebraMap F L j hj) E))).IsEquiv
      (fixedFieldValuation F) := by
  intro a b
  change sepClosureValuation L (algebraMap K' Ω' (algebraMap K K' a)) ≤
      sepClosureValuation L (algebraMap K' Ω' (algebraMap K K' b)) ↔
    sepClosureValuation F (algebraMap K Ω a) ≤ sepClosureValuation F (algebraMap K Ω b)
  rw [← sepClosureEquiv_algebraMap F L j hj a, ← sepClosureEquiv_algebraMap F L j hj b]
  exact sepClosureValuation_le_iff F L j _ _

set_option maxHeartbeats 2000000 in
/-- The valuation of the field `M ⊆ Ω'` of `transportedCompositum_isSplitTorus` is invariant
under `Gal(M/K)`, since the valuation of `K` is nontrivial and Henselian. -/
theorem transportedCompositum_valuation_invariant [FiniteDimensional K K'] [IsGalois K K']
    (hj : algebraMap K K' = inertiaFixedFieldMap F L j) (E : IntermediateField K Ω)
    [FiniteDimensional K E] [IsGalois K E]
    (σ : (transportedCompositum j.toRingEquiv (sepClosureEquiv_algebraMap F L j hj) E) ≃ₐ[K]
      (transportedCompositum j.toRingEquiv (sepClosureEquiv_algebraMap F L j hj) E))
    (z : transportedCompositum j.toRingEquiv (sepClosureEquiv_algebraMap F L j hj) E) :
    intermediateValuation L
        (transportedCompositum j.toRingEquiv (sepClosureEquiv_algebraMap F L j hj) E) (σ z) =
      intermediateValuation L
        (transportedCompositum j.toRingEquiv (sepClosureEquiv_algebraMap F L j hj) E) z := by
  have := Kottwitz.fixedFieldValuation_valuationSubring_isHenselian F
  exact @valuation_invariant_of_isEquiv K
    (transportedCompositum j.toRingEquiv (sepClosureEquiv_algebraMap F L j hj) E) _ _
    (transportedCompositum.instAlgebraBase j.toRingEquiv
      (sepClosureEquiv_algebraMap F L j hj) E)
    (transportedCompositum.instFiniteDimensionalBase j.toRingEquiv
      (sepClosureEquiv_algebraMap F L j hj) E)
    (transportedCompositum.instIsGaloisBase j.toRingEquiv
      (sepClosureEquiv_algebraMap F L j hj) E)
    (fixedFieldValuation F) (Kottwitz.fixedFieldValuation_isNontrivial F) this
    (intermediateValuation L
      (transportedCompositum j.toRingEquiv (sepClosureEquiv_algebraMap F L j hj) E))
    (transportedCompositum_valuation_isEquiv F L j hj E) σ z

set_option maxHeartbeats 1000000 in
/-- **Depth-zero torus reflection under coprime degrees.** If `K'/K` is finite Galois of
degree prime to the degree of a finite Galois splitting field `E ⊆ F^sep` of the torus `T`
over `K`, then a point of `T(K)` lies in the depth-zero subgroup of `T` exactly when its image
in `T(K')` lies in the depth-zero subgroup of `T_{K'}`. -/
theorem comap_localTorusFiltration_zero_of_coprime [FiniteDimensional K K'] [IsGalois K K']
    (hj : algebraMap K K' = inertiaFixedFieldMap F L j) (E : IntermediateField K Ω)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffine T.X.left] [IsAffine (T' T).X.left]
    (hT : IsTorus T.toGrp) (hT' : IsTorus (T' T).toGrp)
    [FiniteDimensional K E] [IsGalois K E] (hE : IsSplitTorus (baseChanged K E T.toGrp))
    (hc : (Module.finrank K K').Coprime (Module.finrank K E)) :
    (localTorusFiltration L (T' T) hT' 0).comap (rationalExtend K K' T.toGrp) =
      localTorusFiltration F T hT 0 := by
  rw [localTorusFiltration_zero L
      (transportedCompositum j.toRingEquiv (sepClosureEquiv_algebraMap F L j hj) E) (T' T) hT'
      (transportedCompositum_isSplitTorus F L j hj E T hE),
    localTorusFiltration_zero F E T hT hE]
  exact @coprimeTorusNormComparison_of_invariant K K' E
    (transportedCompositum j.toRingEquiv (sepClosureEquiv_algebraMap F L j hj) E)
    _ _ _ _ _ _ _ _ _
    (transportedCompositum.instIsScalarTowerBase j.toRingEquiv
      (sepClosureEquiv_algebraMap F L j hj) E)
    (transportedCompositum.instIsScalarTowerTop j.toRingEquiv
      (sepClosureEquiv_algebraMap F L j hj) E)
    T _ _ _ _ _ _
    (transportedCompositum.instFiniteDimensionalBase j.toRingEquiv
      (sepClosureEquiv_algebraMap F L j hj) E)
    (transportedCompositum.instIsGaloisBase j.toRingEquiv
      (sepClosureEquiv_algebraMap F L j hj) E)
    (transportedCompositum.instFiniteDimensional j.toRingEquiv
      (sepClosureEquiv_algebraMap F L j hj) E)
    (transportedCompositum.instIsGalois j.toRingEquiv
      (sepClosureEquiv_algebraMap F L j hj) E)
    (transportedCompositum.instFiniteDimensionalTop j.toRingEquiv
      (sepClosureEquiv_algebraMap F L j hj) E)
    (transportedCompositum.instIsGaloisTop j.toRingEquiv
      (sepClosureEquiv_algebraMap F L j hj) E)
    (intermediateValuation F E)
    (intermediateValuation L
      (transportedCompositum j.toRingEquiv (sepClosureEquiv_algebraMap F L j hj) E))
    (transportedCompositum_hasExtension F L j hj E) hc
    (transportedCompositum_restrictNormal_bijective j.toRingEquiv
      (sepClosureEquiv_algebraMap F L j hj) E hc)
    (intermediateValuation_conjugate F E)
    (transportedCompositum_valuation_invariant F L j hj E)

set_option maxHeartbeats 1000000 in
/-- **Positive-depth torus reflection under coprime degrees.** Under the hypotheses of
`comap_localTorusFiltration_zero_of_coprime`, for weakly induced `T` and `T_{K'}`, ramification
index `e` of `L/F` and `r > 0`, a point of `T(K)` lies in the depth-`r` minimal congruent
subgroup of `T` exactly when its image in `T(K')` lies in the depth-`e r` minimal congruent
subgroup of `T_{K'}`. -/
theorem comap_minimalCongruentPoints_mulDepth_of_coprime
    (hj : algebraMap K K' = inertiaFixedFieldMap F L j) {e : ℕ}
    (he : IsRamificationIndex F L e) (he₀ : 0 < e)
    [FiniteDimensional K K'] [IsGalois K K']
    (T : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffine T.X.left] [IsAffine (T' T).X.left]
    (hT : IsTorus T.toGrp) (hT' : IsTorus (T' T).toGrp)
    (hWeak : IsWeaklyInducedTorus F T) (hWeak' : IsWeaklyInducedTorus L (T' T))
    (E : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E]
    (hE : IsSplitTorus (baseChanged K E T.toGrp))
    (hc : (Module.finrank K K').Coprime (Module.finrank K E)) {r : ℝ≥0} (hr : 0 < r) :
    (minimalCongruentPoints L (T' T) hT' ((e : ℝ≥0) * r)).comap (rationalExtend K K' T.toGrp) =
      minimalCongruentPoints F T hT r := by
  have hrs : 0 < (e : ℝ≥0) * r := mul_pos (by exact_mod_cast he₀) hr
  rw [minimalCongruentPoints_eq_localTorusFiltration_of_factorization F T hT
      (nonemptyWeaklyInducedFactorization F T hT hWeak).some hr,
    minimalCongruentPoints_eq_localTorusFiltration_of_factorization L (T' T) hT'
      (nonemptyWeaklyInducedFactorization L (T' T) hT' hWeak').some hrs]
  exact comap_localTorusFiltration_mulDepth F L j hj he he₀ T hT hT'
    (comap_localTorusFiltration_zero_of_coprime F L j hj E T hT hT' hE hc) hr

end MaximalUnramified

set_option maxHeartbeats 1000000 in
/-- Reflection of torus depth subgroups along the maximal unramified extensions `K → K'` of a
finite extension `L/F` of non-archimedean local fields, when `K'/K` is finite Galois of degree
prime to the degree of a finite Galois splitting field `E ⊆ F^sep` of the torus `T` over `K`:
a point of `T(K)` lies in the depth-zero subgroup of `T` exactly when its image in `T(K')` lies
in the depth-zero subgroup of `T_{K'}`; and if `T` and `T_{K'}` are weakly induced and `e` is the
ramification index of `L/F`, then for `r > 0` a point of `T(K)` lies in the depth-`r` minimal
congruent subgroup of `T` exactly when its image lies in the depth-`e·r` minimal congruent
subgroup of `T_{K'}`. -/
def RamifiedTorusPointReflectionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (L : IntermediateField F (SeparableClosure F))
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra (inertiaFixedField F) (inertiaFixedField L)]
    [FiniteDimensional F L] [ValuativeExtension F L]
    (j : SeparableClosure F ≃ₐ[L] SeparableClosure L),
    algebraMap (inertiaFixedField F) (inertiaFixedField L) = inertiaFixedFieldMap F L j →
    ∀ [FiniteDimensional (inertiaFixedField F) (inertiaFixedField L)]
      [IsGalois (inertiaFixedField F) (inertiaFixedField L)]
      (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffine T.X.left]
      [IsAffine (CategoryTheory.Functor.obj (CommGroupScheme.baseChange
          (baseMap (inertiaFixedField F) (inertiaFixedField L))) T).X.left]
      (hT : IsTorus T.toGrp)
      (hT' : IsTorus (CategoryTheory.Functor.obj (CommGroupScheme.baseChange
          (baseMap (inertiaFixedField F) (inertiaFixedField L))) T).toGrp)
      (E : IntermediateField (inertiaFixedField F) (SeparableClosure F))
      [FiniteDimensional (inertiaFixedField F) E] [IsGalois (inertiaFixedField F) E],
      IsSplitTorus (baseChanged (inertiaFixedField F) E T.toGrp) →
      (Module.finrank (inertiaFixedField F) (inertiaFixedField L)).Coprime
        (Module.finrank (inertiaFixedField F) E) →
      (localTorusFiltration L (CategoryTheory.Functor.obj (CommGroupScheme.baseChange
          (baseMap (inertiaFixedField F) (inertiaFixedField L))) T) hT' 0).comap
          (rationalExtend (inertiaFixedField F) (inertiaFixedField L) T.toGrp) =
        localTorusFiltration F T hT 0 ∧
      (IsWeaklyInducedTorus F T →
        IsWeaklyInducedTorus L (CategoryTheory.Functor.obj (CommGroupScheme.baseChange
          (baseMap (inertiaFixedField F) (inertiaFixedField L))) T) →
        ∀ {e : ℕ}, IsRamificationIndex F L e → 0 < e → ∀ {r : ℝ≥0}, 0 < r →
          (minimalCongruentPoints L (CategoryTheory.Functor.obj (CommGroupScheme.baseChange
              (baseMap (inertiaFixedField F) (inertiaFixedField L))) T) hT'
              ((e : ℝ≥0) * r)).comap
              (rationalExtend (inertiaFixedField F) (inertiaFixedField L) T.toGrp) =
            minimalCongruentPoints F T hT r)

set_option maxHeartbeats 4000000 in
/-- Proof of `RamifiedTorusPointReflectionStatement` from
`MaximalUnramified.comap_localTorusFiltration_zero_of_coprime` and
`MaximalUnramified.comap_minimalCongruentPoints_mulDepth_of_coprime`. -/
theorem ramifiedTorusPointReflection : RamifiedTorusPointReflectionStatement.{u} :=
  fun F _ _ _ _ L _ _ _ _ _ _ j hj _ _ T _ _ hT hT' E _ _ hE hc =>
    ⟨MaximalUnramified.comap_localTorusFiltration_zero_of_coprime F L j hj E T hT hT' hE hc,
      fun hWeak hWeak' _ he he₀ _ hr =>
        MaximalUnramified.comap_minimalCongruentPoints_mulDepth_of_coprime F L j hj he he₀ T
          hT hT' hWeak hWeak' E hE hc hr⟩

end Langlands.Geometry.Building
