import Langlands.Endoscopy.Weighted.FacetExtension
import Langlands.Endoscopy.Weighted.FacetModelPieces
import Langlands.Endoscopy.Weighted.FacetChartHeightProof
import Langlands.Endoscopy.Weighted.FacetCharacter
import Langlands.Endoscopy.Weighted.FacetGaloisBound
import Langlands.Endoscopy.Weighted.LeadingHeight
import Langlands.GroupScheme.SplitExistence.LieMatrix
import Langlands.Endoscopy.Weighted.FacetLeviInclusion

/-! # Motion in a subsystem from the ambient bounds and the subgroup heights -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open Langlands.Ngo.Nonstandard
open scoped CategoryTheory.MonObj TensorProduct

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- A rational point of a full-rank subsystem that moves one solution of the
ambient position equations to another in the chart of the subsystem, with
its character heights, moves every ambient split bound accordingly. -/
def SubsystemBoundsStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R S U : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {M : Chart S P} (W : Words U) (t : Transport R k),
    C.NormalizedBy W → C.Realizes t →
  ∀ (h : S ⊆ R) (i : M.G ⟶ C.G), C.Restricts M h i →
  ∀ (v w : ToralPoint D ℚ), t.Position v → t.Position w →
  ∀ m : rationalPoints M.G, M.Carries v w m →
  ∀ (d : ℚ) (X : Additive (lieKernel C.G (SeparableClosure F))),
    C.splitBound w d (C.geometricAdjoint (rationalPoints.map i m) X) ↔ C.splitBound v d X

/-- For a chart realizing a transport and a restricted chart with the same
torus, every rational-valued height on the rational characters of the
subgroup is the evaluation of a transport-fixed rational direction on which
the roots of the subsystem vanish. -/
def RestrictedHeightStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {M : Chart S P} (t : Transport R k), C.Realizes t →
  ∀ (h : S ⊆ R) (i : M.G ⟶ C.G), C.Restricts M h i →
  ∀ δ : rationalCharacters M.G →+ ℚ, ∃ c : ToralPoint D ℚ,
    (∀ a : S, c (D.datum.root a) = 0) ∧ (∀ τ χ, c (t.weight τ χ) = c χ) ∧
    ∀ χ, c (LeviHeight.restrict M.p M.L χ) = δ χ

namespace SubsystemMotion

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {M : Chart S P} {h : S ⊆ R} {i : M.G ⟶ C.G}

local notation "K" => SeparableClosure F

/-- The ambient bounds of the image of a rational point give its bounds in the
chart of the subgroup. -/
theorem bounds_of_map (hi : C.Restricts M h i) {v w : ToralPoint D ℚ}
    {m : rationalPoints M.G}
    (hc : ∀ d X, C.splitBound w d (C.geometricAdjoint (rationalPoints.map i m) X) ↔
      C.splitBound v d X)
    (d : ℚ) (X : Additive (lieKernel M.G K)) :
    M.splitBound w d (M.geometricAdjoint m X) ↔ M.splitBound v d X := by
  rw [← hi.splitBound_map_iff, ← hi.splitBound_map_iff, Chart.targetMapLinear_geometricAdjoint]
  exact hc d _

/-- Subgroup heights on the restrictions of ambient rational characters are the
ambient heights of the image. -/
theorem height_map (hi : C.Restricts M h i) {v w : ToralPoint D ℚ} {m : rationalPoints M.G}
    (hm : ∀ χ, valuationHeight M.G m χ = ((w - v) (LeviHeight.restrict M.p M.L χ) : ℚ))
    (χ : rationalCharacters C.G) :
    valuationHeight C.G (rationalPoints.map i m) χ =
      ((w - v) (LeviHeight.restrict C.p C.L χ) : ℚ) := by
  rw [valuationHeight_map, AddMonoidHom.comp_apply, hm, Chart.Restricts.character hi]

omit [Finite k] in
/-- A transport-fixed displacement keeps the solutions of the position equations. -/
theorem position_add {t : Transport R k} {w c : ToralPoint D ℚ} (hw : t.Position w)
    (hc : ∀ τ χ, c (t.weight τ χ) = c χ) : t.Position (w + c) := by
  intro τ a
  have e := hw τ a
  have e' : c (D.datum.root (t.index τ a)) = c (D.datum.root a) := by
    rw [← t.root τ a, hc]
  simp only [LinearMap.add_apply]
  linarith

/-- A displacement on which the roots of the chart vanish does not change the
split bounds. -/
theorem splitBound_add_iff (M : Chart S P) {w c : ToralPoint D ℚ}
    (hc : ∀ a : S, c (D.datum.root a) = 0) (d : ℚ) (X : Additive (lieKernel M.G K)) :
    M.splitBound (w + c) d X ↔ M.splitBound w d X := by
  unfold Chart.splitBound rootDepth
  simp only [LinearMap.add_apply, hc, add_zero]

/-- For a chart realizing a transport, a transport-fixed rational direction on
which every root and every restricted rational character vanishes is zero. -/
theorem eq_zero_of_invariant (C : Chart R P) {t : Transport R k} (ht : C.Realizes t)
    (c : ToralPoint D ℚ) (hroot : ∀ a : R, c (D.datum.root a) = 0)
    (hfix : ∀ τ χ, c (t.weight τ χ) = c χ)
    (hchar : ∀ χ, c (LeviHeight.restrict C.p C.L χ) = 0) : c = 0 := by
  have hT : IsTorus C.p.torus.toGrp := LeviHeightProof.isTorus_torus C.p
  have : IsAffine C.p.torus.X.left := SplittingAssembly.isAffine_of_isTorus _ hT
  have : Flat (algebraBaseMap F K) := (fieldExtension_fpqc F K).2.1
  have : Surjective (algebraBaseMap F K) := (fieldExtension_fpqc F K).1
  have hinc : IsClosedSubgroup C.p.inclusion :=
    IsClosedSubgroup.of_baseChange_of_isAffine (algebraBaseMap F K) C.p.isMaximalTorus.2.1
  have : LocallyOfFiniteType C.p.torus.toGrp.X.hom := by
    have : IsClosedImmersion C.p.inclusion.hom.hom.left := hinc
    rw [← Over.w C.p.inclusion.hom.hom]
    infer_instance
  obtain ⟨S₀, j, hj⟩ := exists_largestSplitSubtorus C.p.torus
  let c' : D.X →ₗ[ℤ] ℝ := (Rat.castHom ℝ).toAddMonoidHom.toIntLinearMap.comp c
  let φ : D.XQ →ₗ[ℚ] ℝ := c'.liftBaseChange ℚ
  have hφ : ∀ z, φ (ratMap D.X z) = (c z : ℝ) := fun z => by
    simp [φ, c', ratMap, LinearMap.liftBaseChange_tmul]
  have hroot' : ∀ a ∈ R, φ (ratMap D.X (D.datum.root a)) = 0 := fun a ha => by
    rw [hφ, hroot ⟨a, ha⟩, Rat.cast_zero]
  have hchar' : ∀ χ, φ (ratMap D.X (LeviHeight.restrict C.p C.L χ)) = 0 := fun χ => by
    rw [hφ, hchar, Rat.cast_zero]
  have hfix' : ∀ τ z, φ ((t.weight τ).baseChange ℤ ℚ _ _ z) = φ z := by
    intro τ z
    induction z using TensorProduct.inductionOn with
    | tmul q z => simp [φ, c', LinearMap.liftBaseChange_tmul, hfix]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  have hinv := ChartHeight.pinned_invariant C ht φ hroot' hfix'
  have h0 : φ = 0 := ChartHeight.functional_eq_zero C (Additive.ofMul j) hj φ hroot' hchar'
    (fun z hz => ChartHeight.eq_zero_of_pinnedInvariant C (Additive.ofMul j) hj φ hinv z hz)
  refine LinearMap.ext fun z => ?_
  have e := hφ z
  rw [h0, LinearMap.zero_apply] at e
  rw [LinearMap.zero_apply]
  exact_mod_cast e.symm

end SubsystemMotion

/-- The motion between ambient positions in a full-rank subsystem follows
from the comparison of ambient bounds and from the restricted heights. -/
theorem facetExtension_of_pieces (hB : SubsystemBoundsStatement.{i,x,y,r,u})
    (hH : RestrictedHeightStatement.{i,x,y,r,u}) : FacetExtensionStatement.{i,x,y,r,u} := by
  intro D R S U k _ _ N hp hr F _ _ _ _ A B P C M W t hW hC h i hi v w hv hw m
  constructor
  · intro hc
    have hb : ∀ d X, M.splitBound w d (M.geometricAdjoint m X) ↔ M.splitBound v d X :=
      SubsystemMotion.bounds_of_map hi hc.bounds
    let δ : rationalCharacters M.G →+ ℚ :=
      -((Int.castAddHom ℚ).comp (rationalCharacterValuation M.G m).toAdd) -
        (w - v).toAddMonoidHom.comp (LeviHeight.restrict M.p M.L)
    have hval : ∀ χ, valuationHeight M.G m χ =
        (((-((rationalCharacterValuation M.G m).toAdd χ : ℤ) : ℚ)) : ℝ) := fun χ => by
      simp [valuationHeight]
    have hδ : ∀ χ, δ χ = -(((rationalCharacterValuation M.G m).toAdd χ : ℤ) : ℚ) -
        (w - v) (LeviHeight.restrict M.p M.L χ) := fun χ => by
      simp [δ]
    obtain ⟨c, hcS, hcfix, hcδ⟩ := hH t hC h i hi δ
    have hw' : t.Position (w + c) := SubsystemMotion.position_add hw hcfix
    have hm' : M.Carries v (w + c) m := by
      refine ⟨fun χ => ?_, fun d X => ?_⟩
      · rw [hval, LinearMap.sub_apply, LinearMap.add_apply, hcδ, hδ, LinearMap.sub_apply]
        congr 1
        ring
      · exact (SubsystemMotion.splitBound_add_iff M hcS d _).trans (hb d X)
    have hb' := hB hp hr W t hW hC h i hi v (w + c) hv hw' m hm'
    have hR : ∀ a : R, c (D.datum.root a) = 0 := by
      have heq : ∀ d X, C.splitBound (w + c) d X ↔ C.splitBound w d X := by
        intro d X
        have hX : C.geometricAdjoint (rationalPoints.map i m)
            (C.geometricAdjoint (rationalPoints.map i m)⁻¹ X) = X := by
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
        rw [← hX]
        exact (hb' d _).trans (hc.bounds d _).symm
      intro a
      have e := (C.splitBound_eq_iff).mp heq a
      simpa using e
    have hchar : ∀ χ, c (LeviHeight.restrict C.p C.L χ) = 0 := by
      intro χ
      have e := (SubsystemMotion.height_map hi hm'.height χ).symm.trans (hc.height χ)
      have e' : ((w + c - v) (LeviHeight.restrict C.p C.L χ) : ℚ) =
          (w - v) (LeviHeight.restrict C.p C.L χ) := by exact_mod_cast e
      simp only [LinearMap.sub_apply, LinearMap.add_apply] at e'
      linarith
    have hc0 := SubsystemMotion.eq_zero_of_invariant C hC c hR hcfix hchar
    refine ⟨fun χ => ?_, hb⟩
    have e := hcδ χ
    rw [hc0, LinearMap.zero_apply, hδ] at e
    rw [hval]
    have e' : (-(((rationalCharacterValuation M.G m).toAdd χ : ℤ) : ℚ)) =
        (w - v) (LeviHeight.restrict M.p M.L χ) := by linarith
    rw [e']
  · intro hm
    exact ⟨SubsystemMotion.height_map hi hm.height, hB hp hr W t hW hC h i hi v w hv hw m hm⟩

end Langlands.Endoscopy.Weighted.Facet
