import Langlands.Endoscopy.Weighted.LeadingOrbitCharts
import Langlands.Endoscopy.Weighted.FacetNestedChart
import Langlands.Endoscopy.Weighted.FacetChartDirection

/-! # Restriction and heights for the Levi of the leading centralizer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Submodule
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RealInnerProductSpace GeometricLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 160000

variable {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {t : Transport R k}
  {v₀ : ToralPoint D ℚ} {d : ℚ} {Z : ToralPoint D (AlgebraicClosure k)}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {Y : Inherited t S W v₀ e P} {o : Y.LeadingInput d Z}

/-- Cancelling the inclusion into the ambient chart gives the Levi restriction
in the centralizer. -/
theorem Inherited.OrbitCharts.levi (Q : Inherited.OrbitCharts o) :
    Q.H.E.Restricts Q.L.E Set.inter_subset_right Q.i :=
  Q.H.restricts.of_comp ((Y.levi.rechart o.g).trans Q.L.restricts) Set.inter_subset_right Q.square

local notation "Ω" => SeparableClosure F

/-- The transport on the geometric torus fixes the labels of rational characters. -/
theorem Chart.Realizes.weight_character (ht : C.Realizes t) (τ : TameOperator k)
    (χ : rationalCharacters C.G) :
    t.weight τ (LeviHeight.restrict C.p C.L χ) = LeviHeight.restrict C.p C.L χ := by
  obtain ⟨σ, hσ⟩ := WeightImage.exists_realizer B τ
  obtain ⟨τ', hτ'⟩ := WeightImage.exists_realizedBy B σ⁻¹
  apply WeightImage.character_ext C
  intro b
  obtain ⟨a, ha, _⟩ := ht.torus τ' σ⁻¹ hτ' b
  obtain ⟨b', hb, hv⟩ := ht.torus τ σ hσ a
  rw [← ha, smul_inv_smul] at hb
  have hbb := WeightImage.point_injective C hb
  rw [← hbb] at hv
  rw [← hv, C.character_point, C.character_point]
  let GmF := Gm (Spec (CommRingCat.of F))
  let u := C.point a ≫ χ.toMul.hom.hom
  have hu : GaloisPoint.conjugate F Ω GmF.toGrp σ u = C.point b ≫ χ.toMul.hom.hom := by
    have hnat : (σ • C.point a) ≫ χ.toMul.hom.hom = GaloisPoint.conjugate F Ω GmF.toGrp σ u :=
      (DFunLike.congr_fun (GroupScheme.affinePointsTarget_naturality _ χ.toMul
        (CommAlgCat.ofHom σ.toAlgHom)) (C.point a)).symm
    rw [← hnat, ← ha, smul_inv_smul]
  rw [← hu]
  exact (congrArg Units.val (CoordinateWeights.characterValue_affineMap σ.toAlgHom (𝟙 GmF) u)).symm

/-- Riesz representatives of rational characters are fixed by transport. -/
private theorem dual_fixed (ht : C.Realizes t) (he : t.Invariant e) (χ : rationalCharacters C.G)
    {z : V} (hz : ∀ v, ⟪z, v⟫ = e v (ratMap D.X (LeviHeight.restrict C.p C.L χ))) :
    z ∈ t.flat e ∅ := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, ha, _⟩
    exact False.elim ha
  intro τ x
  let b := (t.weight τ).baseChange ℤ ℚ _ _
  let u : V ≃ₗᵢ[ℝ] V := ⟨e.trans ((LinearEquiv.congrLeft ℝ ℝ b).trans e.symm), he.descent τ⟩
  have hu (v : V) (w : D.XQ) : e (u v) (b w) = e v w := by
    simp [u, LinearEquiv.congrLeft_apply]
  have hfix : u z = z := by
    apply ext_inner_right ℝ
    intro v
    obtain ⟨w, rfl⟩ := u.surjective v
    rw [u.inner_map_map, hz, hz]
    have h : e (u w) (ratMap D.X (t.weight τ (LeviHeight.restrict C.p C.L χ))) =
        e w (ratMap D.X (LeviHeight.restrict C.p C.L χ)) :=
      hu w (ratMap D.X (LeviHeight.restrict C.p C.L χ))
    rw [ht.weight_character τ χ] at h
    exact h.symm
  have h := hu z x
  rw [hfix] at h
  exact h

variable [FiniteDimensional ℝ V]

/-- Height evaluation is bijective for any realized chart with invariant metric. -/
theorem Chart.Realizes.bijective_eval (ht : C.Realizes t) (he : t.Invariant e) :
    Function.Bijective (C.eval t e) := by
  refine ⟨ChartHeight.eval_injective C ht, ?_⟩
  intro y
  obtain ⟨y', hy'⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom
    (LeviHeight.restrict C.p C.L) (ChartHeight.restrict_injective C) y
  let φ : D.XQ →ₗ[ℚ] ℝ := LinearMap.liftBaseChange ℚ y'.toIntLinearMap
  let v := e.symm φ
  let w := (t.flat e ∅).orthogonalProjectionOnto v
  refine ⟨(t.flat e R).orthogonalProjectionOnto w.val, AddMonoidHom.ext fun χ => ?_⟩
  rw [Chart.eval_projection C he (ChartHeight.restricts_refl t) w χ]
  let f := LeviHeight.characterForm C.p C.L e χ
  let z := (InnerProductSpace.toDual ℝ V).symm f.toContinuousLinearMap
  have hz (a : V) : ⟪z, a⟫ = e a (ratMap D.X (LeviHeight.restrict C.p C.L χ)) :=
    InnerProductSpace.toDual_symm_apply
  have hzero := sub_starProjection_mem_orthogonal (K := t.flat e ∅) v z (dual_fixed ht he χ hz)
  rw [inner_sub_right, hz, hz, sub_eq_zero] at hzero
  refine hzero.symm.trans ?_
  rw [← DFunLike.congr_fun hy' χ, AddMonoidHom.comp_apply]
  simp only [v, LinearEquiv.apply_symm_apply, φ, ratMap, TensorProduct.mk_apply,
    LinearMap.liftBaseChange_tmul, one_smul]
  rfl

/-- In a realized ambient chart every restriction has bijective height evaluation. -/
theorem Chart.Restricts.bijective_eval (htrans : SubsystemTransportStatement.{i,x,y,r,u})
    (ht : C.Realizes t) (he : t.Invariant e) {M : Chart S P} {l : S ⊆ R} {i : M.G ⟶ C.G}
    (hm : C.Restricts M l i) : Function.Bijective (M.eval t e) := by
  obtain ⟨s, hs, hs'⟩ := htrans ht hm
  have h := hs'.bijective_eval (hs.invariant he)
  have hw := funext hs.weight
  cases t
  cases s
  dsimp at hw
  subst_vars
  exact h

/-- Inherited data on a restricted pair of charts, with the height
identification supplied by the fixed central directions. -/
def Chart.Restricts.inherited (htrans : SubsystemTransportStatement.{i,x,y,r,u})
    (ht : C.Realizes t) (he : t.Invariant e) {M : Chart S P} {l : S ⊆ R} {j : M.G ⟶ C.G}
    (hm : C.Restricts M l j) (hw : C.NormalizedBy W) (b : C.Base v₀)
    (p : LocalParabolics b.model j) : Inherited t S W v₀ e P where
  C := C
  M := M
  i := j
  f := (coordinatesStatement ht).some
  realizes := ht
  words := hw
  sub := l
  levi := hm
  base := b
  parabolics := p
  height := hm.bijective_eval htrans ht he

end Langlands.Endoscopy.Weighted.Facet
