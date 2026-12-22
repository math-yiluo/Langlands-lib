import Langlands.Stabilization.Conventions.LocalLeviHeight
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.GroupScheme.Rational.CharacterLine
import Langlands.Representation.Plancherel.RationalValuationDetection
import Langlands.Endoscopy.Weighted.LocalHeightWeightProof
import Langlands.Endoscopy.Weighted.WeightHullProof

/-! # The projected local heights for matching parabolic charts -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.Conventions

open GroupScheme Endoscopy Endoscopy.Weighted GMFamily Plancherel

universe u v w

attribute [local instance] heightPointTopology

namespace LocalLeviHeight

theorem dilation {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : Submodule ℝ E) {I : Type u} [Finite I] {J : Type v} [Finite J]
    (e : I ≃ J) (X : I → E) (Y : J → E) (c : ℝ) (hc : 0 < c)
    (h : ∀ i, X i = c • Y (e i)) :
    projectedWeight V X = c ^ Module.finrank ℝ V * projectedWeight V Y := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let y := fun j => V.orthogonalProjectionOnto (Y j)
  let z := fun j => c • y j
  have he : Set.range (fun i => V.orthogonalProjectionOnto (X i)) = Set.range z := by
    refine Eq.trans ?_ (e.surjective.range_comp z)
    exact congrArg Set.range (funext fun i => by simp only [h, map_smul]; rfl)
  have hvol : (volume : Measure V) = (1 : ℝ≥0) • volume.map (LinearEquiv.refl ℝ V) := by
    rw [one_smul, show ⇑(LinearEquiv.refl ℝ V) = id from rfl, Measure.map_id]
  have ht := weightTransport volume volume (LinearEquiv.refl ℝ V) 1 one_pos hvol c hc 0 y
  change arthurWeight volume (fun i => V.orthogonalProjectionOnto (X i)) =
    c ^ Module.finrank ℝ V * arthurWeight volume y
  have hz : arthurWeight volume (fun i => V.orthogonalProjectionOnto (X i)) =
      arthurWeight volume z := by unfold arthurWeight; rw [he]
  rw [hz]
  simpa only [zero_add, LinearEquiv.refl_apply, NNReal.coe_one, one_mul] using ht

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine M.X.left]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E} (D : TwistedHeightData B U M R a)
  {i : M ⟶ G}

omit [IsAffine M.X.left] in
/-- Retraction of the product gives the original Levi valuations, since the
    first factor is in the image of a unipotent group. -/
theorem ordinary (hG : IsConnectedReductive G) (hi : D.embedM = rationalPoints.map i)
    {C : Finset E} (P : LocalParabolic D.ambient i) (hN : matchesUnipotent P (D.N C))
    {x : rationalPoints G} (hx : x ∈ D.N C) (m : rationalPoints M)
    {k : rationalPoints G} (hk : k ∈ U.K) :
    P.height (x * D.embedM m * k) = valuationHeight M m := by
  let := hG.isAffineHom
  obtain ⟨V, hV, j, h⟩ := hN
  obtain ⟨y, rfl⟩ := h hx
  have hl : rationalPoints.map P.p (rationalPoints.map P.l m) = D.embedM m := by
    conv => rhs; rw [hi, ← P.inclusion]
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  have hr : rationalPoints.map P.retract (rationalPoints.map P.l m) = m := by
    calc
      _ = rationalPoints.map (P.l ≫ P.retract) m := by
        simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
      _ = m := by rw [P.retract_spec]; simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
  have hcomp (f : P.P ⟶ G) : rationalPoints.map f (rationalPoints.map j y) =
      rationalPoints.map (j ≫ f) y := by
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  have hj : rationalPoints.map P.retract (rationalPoints.map j y) =
      rationalPoints.map (j ≫ P.retract) y := by
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  rw [P.height_eq _ (rationalPoints.map j y * rationalPoints.map P.l m) (by
    rw [map_mul, hl, hcomp, inv_mul_cancel_left]
    rw [D.level] at hk
    exact hk), map_mul, hr, hj]
  have hu : (rationalCharacterValuation M (rationalPoints.map (j ≫ P.retract) y)).toAdd = 0 := by
    apply AddMonoidHom.ext
    intro χ
    rw [← rationalCharacterValuation_characterRestrict,
      hV.rationalCharacter_eq_zero (characterRestrict (j ≫ P.retract) χ), map_zero]
    rfl
  unfold valuationHeight
  rw [map_mul, toAdd_mul, hu, zero_add]

theorem compare (hG : IsConnectedReductive G) (hi : D.embedM = rationalPoints.map i)
    {C : Finset E} (hC : C ∈ parabolics R a) (P : LocalParabolic D.ambient i)
    (hN : matchesUnipotent P (D.N C)) (g : rationalPoints G) :
    D.height g C = Real.log (LocalField.residueCardinality F : ℝ) • D.project (P.height g) := by
  obtain ⟨m, x, hx, k, hk, rfl⟩ := D.factor C hC g
  have he : (localHeight M m).toAdd =
      Real.log (LocalField.residueCardinality F : ℝ) • valuationHeight M m := by
    ext χ
    exact ((localHeightWeight.{0,0,0,u} M).1 m χ).2
  rw [ordinary D hG hi P hN hx m hk, D.height_eq hC hx m hk, TwistedHeightData.leviHeight,
    he, map_smul]

end LocalLeviHeight

theorem localLeviHeight : LocalLeviHeightStatement.{u,v,w} := by
  intro F _ _ _ _ G M _ _ hG hM X B U E _ _ _ R a D δ i hθ hi c
  have hfixed (χ : rationalCharacters M) : characterRestrict δ.hom χ = χ ↔
      ∀ m, rationalCharacterEval χ (D.θ m) = rationalCharacterEval χ m := by
    constructor
    · intro he m
      rw [hθ, ← GroupScheme.rationalCharacterEval_characterRestrict, he]
    · intro h
      by_contra hne
      obtain ⟨m, hm⟩ :=
        RationalValuationDetection.exists_rationalCharacterValuation_ne_zero_of_centralSplitTorusCharacter
          centralSplitTorusCharacter hM (sub_ne_zero.mpr hne)
      apply hm
      rw [map_sub, rationalCharacterValuation_characterRestrict, ← hθ,
        rationalCharacterValuation_apply, rationalCharacterValuation_apply, h, sub_self]
  refine ⟨hfixed, ?_, ?_⟩
  · intro C hC P hN g
    have hh := LocalLeviHeight.compare D hG hi hC P hN g
    have hp (χ : fixedCharacters M D.θ) : D.pair χ (D.height g C) = c * P.height g χ.val := by
      rw [hh, map_smul, D.evaluate]
      rfl
    refine ⟨hh, hp, fun hδ χ => ?_⟩
    have h := (hfixed χ).mp (by rw [hδ]; rfl)
    exact ⟨h, hp ⟨χ, h⟩⟩
  · intro hR ha L e hN g hpos
    rw [weightHull R a hR ha _ hpos]
    congr 1
    have hc : 0 < c := Real.log_pos (by exact_mod_cast LocalField.residueCardinality_gt_one F)
    apply LocalLeviHeight.dilation _ e _ _ c hc
    intro C
    dsimp only [LocalParabolics.vertex]
    rw [LocalLeviHeight.compare D hG hi C.property _ (hN C) g, map_neg, ← smul_neg]
    rfl

end Langlands.Stabilization.Conventions
