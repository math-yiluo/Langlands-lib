import Langlands.Endoscopy.Weighted.CompletedLaurentLoops
import Langlands.GroupScheme.IntegralModel.BaseChangePoints
import Langlands.GroupScheme.IntegralModel.ValuativeIntegralPoints

/-! # Detecting integral loops by an ambient model -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Counting
open ValuativeRel
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Endoscopy.Weighted.CompletedLoops
section
variable (A : Type u) [CommRing A] {E : Type u} [Field E] [Algebra A E]
  {X Y : Scheme.{u}}

/-- The underlying scheme point extends over the given integral algebra. -/
def Extends (x : Spec (CommRingCat.of E) ⟶ X) : Prop :=
  ∃ y : Spec (CommRingCat.of A) ⟶ X, Spec.algebraMap A E ≫ y = x

theorem extends_iso {B : Type u} [CommRing B] [Algebra B E]
    (b : Spec (CommRingCat.of A) ≅ Spec (CommRingCat.of B))
    (hb : Spec.algebraMap A E ≫ b.hom = Spec.algebraMap B E)
    (x : Spec (CommRingCat.of E) ⟶ X) : Extends A x ↔ Extends B x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨b.inv ≫ y, by rw [← hb, Category.assoc, b.hom_inv_id_assoc]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨b.hom ≫ y, by rw [← Category.assoc, hb]⟩

variable [IsDomain A] [IsFractionRing A E]

theorem extends_comp [ValuationRing A] (j : X ⟶ Y) [UniversallyClosed j]
    (x : Spec (CommRingCat.of E) ⟶ X) : Extends A (x ≫ j) ↔ Extends A x := by
  constructor
  · rintro ⟨y, hy⟩
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) j := by
      rw [← UniversallyClosed.eq_valuativeCriterion]
      infer_instance
    let sq : ValuativeCommSq j :=
      { R := A, K := E, i₁ := x, i₂ := y, commSq := ⟨hy.symm⟩ }
    obtain ⟨⟨l, hl, _⟩⟩ := (h.1 sq).exists_lift
    exact ⟨l, hl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y ≫ j, (Category.assoc _ _ _).symm⟩

omit [IsDomain A] in
private theorem cancel_generic (E : Type u) [Field E] [Algebra A E] [IsFractionRing A E]
    {R : Type u} [CommRing R] {f g : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of R)}
    (h : Spec.algebraMap A E ≫ f = Spec.algebraMap A E ≫ g) : f = g := by
  rw [← Spec.map_preimage f, ← Spec.map_preimage g, Spec.algebraMap, ← Spec.map_comp,
    ← Spec.map_comp] at h
  have he := Spec.map_injective h
  have e : Spec.preimage f = Spec.preimage g := by
    ext r
    exact IsFractionRing.injective A E (ConcreteCategory.congr_hom he r)
  rw [← Spec.map_preimage f, e, Spec.map_preimage]

variable {R : Type u} [CommRing R] [Algebra R A] [Algebra R E] [IsScalarTower R A E]

omit [IsDomain A] in
theorem extends_iff {Z : Over (Spec (CommRingCat.of R))} (x : RingPoint R Z E) :
    Extends A x.left ↔ x ∈ Set.range
      (RingPoint.changeRing (X := Z) (IsScalarTower.toAlgHom R A E)) := by
  constructor
  · rintro ⟨y, hy⟩
    have h : y ≫ Z.hom = Spec.algebraMap R A := by
      apply cancel_generic A E
      rw [← Category.assoc, hy, Over.w]
      change Spec.algebraMap R E = _
      rw [Spec.algebraMap, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext (IsScalarTower.algebraMap_eq R A E)
    exact ⟨Over.homMk y h, Over.OverMorphism.ext hy⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y.left, rfl⟩

end

section
variable {R F : Type u} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
  {H : GroupScheme (Spec (CommRingCat.of F))} (M : IntegralModel R F H)
  (A E : Type u) [CommRing A] [IsDomain A] [Field E]
  [Algebra R A] [Algebra A E] [IsFractionRing A E]
  [Algebra F E] [Algebra R E] [IsScalarTower R A E] [IsScalarTower R F E]

/-- The generic point of a group in the scheme underlying its model. -/
def intoModel {J : GroupScheme (Spec (CommRingCat.of F))}
    {G : GroupScheme (Spec (CommRingCat.of R))}
    (i : J ≅ (baseChange (Spec.algebraMap R F)).obj G) : J.X.left ⟶ G.X.left :=
  i.hom.hom.hom.left ≫ pullback.fst G.X.hom (Spec.algebraMap R F)

theorem integral_iff_extends (x : rationalPoints (baseChanged F E H)) :
    x ∈ (M.baseChange A E).integralPoints ↔
      Extends A ((baseChangeCoeffEquiv F E H x).left ≫ intoModel M.genericIso.symm) := by
  have h := M.mem_baseChange_coefficientIntegralPoints_iff A E (baseChangeCoeffEquiv F E H x)
  rw [(M.baseChange A E).mem_coefficientIntegralPoints_iff, MulEquiv.symm_apply_apply,
    ← extends_iff, M.genericModelPointEquiv_left, Category.assoc] at h
  exact h
end

section
variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω]
  (G : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))

theorem loop_iff_extends (x : (Loop.loop G).obj (CommAlgCat.of K Ω)) :
    x ∈ Loop.integral G (CommAlgCat.of K Ω) ↔
      Extends (PowerSeries Ω) (E := LaurentSeries Ω) x.left := by
  let : IsScalarTower (PowerSeries K) (PowerSeries Ω) (LaurentSeries Ω) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (extends_iff (PowerSeries Ω) (R := PowerSeries K) (E := LaurentSeries Ω)
    (Z := G.X) x).symm
end

section
variable {F L E : Type u} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E]
  {J H : GroupScheme (Spec (CommRingCat.of F))}

theorem transport_map (e : L ≃ₐ[F] E) (f : J ⟶ H) (x : rationalPoints (baseChanged F L J)) :
    rationalTransport H e (rationalPoints.map ((baseChange (baseMap F L)).map f) x) =
      rationalPoints.map ((baseChange (baseMap F E)).map f) (rationalTransport J e x) := by
  apply (baseChangeCoeffEquiv F E H).injective
  rw [rationalTransport_coeff, baseChangeCoeffEquiv_map, baseChangeCoeffEquiv_map,
    rationalTransport_coeff]
  exact DFunLike.congr_fun (J.affinePointsTarget_naturality f (CommAlgCat.ofHom e.toAlgHom)) _

variable [ValuativeRel F] [ValuativeRel L] [ValuativeRel E]
  [ValuativeExtension F L] [ValuativeExtension F E]
  (M : IntegralModel ↥𝒪[F] F H)

theorem valued_integral_iff (x : rationalPoints (baseChanged F E H)) :
    x ∈ (M.baseChangeValued E).integralPoints ↔
      Extends ↥𝒪[E] ((baseChangeCoeffEquiv F E H x).left ≫ intoModel M.genericIso.symm) := by
  let : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E) := by
    constructor
    intro a b
    change ValuativeRel.valuation F a ≤ ValuativeRel.valuation F b ↔
      ValuativeRel.valuation E (algebraMap F E a) ≤ ValuativeRel.valuation E (algebraMap F E b)
    simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]
  exact integral_iff_extends M ↥𝒪[E] E x

variable {R : Type u} [CommRing R] [Algebra R F] [Algebra R E] [IsScalarTower R F E]
  {G : GroupScheme (Spec (CommRingCat.of R))}
  (i : J ≅ (baseChange (Spec.algebraMap R F)).obj G)

/-- An ambient integral model detects extension after transporting coefficients.
Only the square on the generic schemes and universal closedness are needed. -/
theorem ambient_iff (f : J ⟶ H) (j : G.X.left ⟶ M.group.X.left) [UniversallyClosed j]
    (hc : intoModel i ≫ j = f.hom.hom.left ≫ intoModel M.genericIso.symm)
    (e : L ≃ₐ[F] E)
    (he : ∀ z, e z ∈ Set.range (algebraMap ↥𝒪[E] E) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L))
    (x : rationalPoints (baseChanged F L J)) :
    rationalPoints.map ((baseChange (baseMap F L)).map f) x ∈ (M.baseChangeValued L).integralPoints ↔
      Extends ↥𝒪[E] (E := E) (genericPoints i E (rationalTransport J e x)).left := by
  rw [← rationalTransport_integral H e M he, transport_map, valued_integral_iff,
    ← extends_comp _ j, baseChangeCoeffEquiv_map, affinePointsTarget_apply, Over.comp_left,
    Category.assoc, ← hc, ← Category.assoc]
  rfl
end

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel
attribute [local instance] Langlands.Henniart.Laumon.laurentSeriesAlgebra
attribute [local instance] Langlands.Henniart.Laumon.laurentSeries_valuativeExtension
attribute [local instance] seriesTower

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω]
  {L : Type u} [Field L] [Algebra (LaurentSeries K) L] [ValuativeRel L]
  [ValuativeExtension (LaurentSeries K) L]
  {G : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K))))}
  {J H : GroupScheme (Spec (CommRingCat.of (LaurentSeries K)))}
local notation "F" => LaurentSeries K
local notation "E" => LaurentSeries Ω

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- Under a universally closed extension into the ambient model, membership
in the completed ambient integral subgroup detects positive loops. -/
theorem branchPoints_integral [Finite K] [IsAlgClosure K Ω]
    (M : IntegralModel ↥𝒪[F] F H)
    (i : J ≅ (baseChange (Spec.algebraMap (PowerSeries K) F)).obj G)
    (f : J ⟶ H) (j : G.X.left ⟶ M.group.X.left) [UniversallyClosed j]
    (hc : intoModel i ≫ j = f.hom.hom.left ≫ intoModel M.genericIso.symm)
    (e : L ≃ₐ[F] E)
    (he : ∀ z, e z ∈ Set.range (algebraMap ↥𝒪[E] E) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L))
    (x : rationalPoints (baseChanged F L J)) :
    rationalPoints.map ((baseChange (baseMap F L)).map f) x ∈ (M.baseChangeValued L).integralPoints ↔
      branchPoints K Ω i e x ∈ Loop.integral G (CommAlgCat.of K Ω) := by
  refine (ambient_iff M i f j hc e he x).trans ?_
  exact ((extends_iso _ (laurentDiscIso Ω) (laurentPicard K Ω).1
    (X := G.X.left) (genericPoints i E (rationalTransport J e x)).left).symm).trans
      (loop_iff_extends K Ω G (branchPoints K Ω i e x)).symm

end Langlands.Endoscopy.Weighted.CompletedLoops
