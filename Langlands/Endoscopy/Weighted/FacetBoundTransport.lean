import Langlands.Endoscopy.Weighted.FacetBoundSeparation
import Langlands.Endoscopy.Weighted.FacetBoundCoordinates
import Langlands.Endoscopy.Weighted.FacetCrossExtension
import Langlands.Endoscopy.Weighted.FacetSubsystemMotion

/-! # Transport of ambient bounds up to a central displacement -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.SubsystemMotion

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard Plancherel
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {U R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {M : Chart S P} {W : Words U} {N : ℕ} {t s : Transport R k}
  {h : S ⊆ R} {i : M.G ⟶ C.G} {v w : ToralPoint D ℚ}

local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F K
attribute [local instance] rootsFinite

private theorem map_single_root (hi : C.Restricts M h i) (a : S) :
    Lie.targetMapLinear i K (M.root a) = C.root (Set.inclusion h a) := by
  classical
  rw [← M.expand_single_one, hi.expand, ← C.expand_single_one]
  congr 2
  funext b
  unfold insertRoots
  split_ifs with hb
  · by_cases e : b = Set.inclusion h a
    · subst b
      simp [Set.inclusion]
    · have hne : (⟨b.val, hb⟩ : S) ≠ a := fun e' => e (by subst a; rfl)
      rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne e]
  · have hne : b ≠ Set.inclusion h a := fun e => hb (by rw [e]; exact a.property)
    rw [Pi.single_eq_of_ne hne]

private theorem smul_geometric (C : Chart R P) (n : rationalPoints C.G) (σ : Gal(K/F))
    (X : Additive (lieKernel C.G K)) :
    σ • C.geometricAdjoint n X = C.geometricAdjoint n (σ • X) := by
  simp only [Chart.geometricAdjoint, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [PositionDescent.smul_adjoint, PositionDescent.smul_rational]

variable {m : rationalPoints M.G}

private theorem inverse_subgroup {g : GeometricLie.Points K M.G}
    (hi : C.Restricts M h i) (hm : M.CarriesTo g v w m)
    (d : ℚ) (Y : Additive (lieKernel M.G K)) :
    C.splitBound v d (C.geometricAdjoint (rationalPoints.map i m)⁻¹ (Lie.targetMapLinear i K Y)) ↔
      (M.rechart g).splitBound w d Y := by
  rw [← map_inv, ← Chart.targetMapLinear_geometricAdjoint (C := C) (L := M),
    hi.splitBound_map_iff]
  have he : (M.rechart g).splitBound w d
      (M.geometricAdjoint m (M.geometricAdjoint m⁻¹ Y)) ↔
      M.splitBound v d (M.geometricAdjoint m⁻¹ Y) := hm.bounds _ _
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at he
  exact he.symm

private theorem compatible_inverse {g : GeometricLie.Points K M.G}
    (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hC : C.NormalizedBy W)
    (hi : C.Restricts M h i) (hm : M.CarriesTo g v w m) :
    Compatible (C.rechart (g ≫ i.hom.hom))
      (fun d X => C.splitBound v d (C.geometricAdjoint (rationalPoints.map i m)⁻¹ X)) where
  add hx hy := by
    rw [map_add]
    exact FixesRational.splitBound_add C v hx hy
  scale z hz hx := by
    rw [map_smul]
    exact FixesRational.splitBound_smul C v z (by simpa using hz) hx
  bracket hx hy := by
    simp only [Chart.geometricAdjoint, MonoidHom.comp_apply, Lie.adjoint_lie]
    exact splitBound_lie hp hr hC v hx hy
  toral d T := by
    rw [← (hi.rechart g).map_toral]
    refine (inverse_subgroup hi hm d ((M.rechart g).expand (T, 0))).trans ?_
    rw [Chart.splitBound, LinearEquiv.symm_apply_apply]
    simp

private theorem root_depths (ht : C.Realizes t) {u : GeometricLie.Points K C.G}
    (hs : (C.rechart u).Realizes s) (n : rationalPoints C.G) (v : ToralPoint D ℚ) :
    ∃ q : R → ℚ, ∀ (a : R) (d : ℚ) (z : K),
      C.splitBound v d (C.geometricAdjoint n⁻¹ (z • (C.rechart u).root a)) ↔
        (((d - q a : ℚ) : ℝ) : WithTop ℝ) ≤ ν z := by
  have aux (a : R) : ∃ q : ℚ, ∀ (d : ℚ) (z : K),
      C.splitBound v d (C.geometricAdjoint n⁻¹ (z • (C.rechart u).root a)) ↔
        (((d - q : ℚ) : ℝ) : WithTop ℝ) ≤ ν z := by
    have hne : C.geometricAdjoint n⁻¹ ((C.rechart u).root a) ≠ 0 := by
      intro he
      have he' := congrArg (C.geometricAdjoint n) he
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
        map_zero] at he'
      exact (C.rechart u).root_ne_zero a he'
    obtain ⟨q, hq⟩ := exists_depth ht v hne (by
      intro σ hσ
      have hσ' : ∀ x : B.tameField, σ x.val = x.val :=
        fun x => (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ x.val x.property
      rw [smul_geometric, hs.tame σ hσ' a])
    exact ⟨q, fun d z => by rw [map_smul]; exact hq d z⟩
  exact Classical.axiomOfChoice aux

private theorem rechart_rootBound (C : Chart R P) (u : GeometricLie.Points K C.G)
    (q : R → ℚ) (d : ℚ) (X : Additive (lieKernel C.G K)) :
    rootBound (C.rechart u) q d X ↔ rootBound C q d (adjoint C.G K u⁻¹ X) := Iff.rfl

private theorem total_depth {u : GeometricLie.Points K C.G}
    (n : rationalPoints C.G) (v : ToralPoint D ℚ) (q : R → ℚ)
    (hb : ∀ d X, rootBound (C.rechart u) q d X ↔ C.splitBound v d (C.geometricAdjoint n⁻¹ X)) :
    0 ≤ ∑ a, q a := by
  let x := Lie.affineMap C.G (Algebra.ofId F K) (AffineWeil.sectionsCoeffEquiv F C.G n)
  refine nonneg_sum C (u⁻¹ * x) v q ?_
  intro d X hX
  rw [map_mul, Module.End.mul_apply, ← rechart_rootBound, hb]
  have he : C.geometricAdjoint n X = adjoint C.G K x X := rfl
  rwa [← he, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

/-- The transported ambient filtration is split in the new chart. Its point
can differ from the prescribed one only by an invariant direction central
on the subgroup. -/
theorem transported_displacement {g : GeometricLie.Points K M.G}
    (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hC : C.NormalizedBy W) (ht : C.Realizes t)
    (hi : C.Restricts M h i) (hs : (C.rechart (g ≫ i.hom.hom)).Realizes s)
    (hv : t.Position v) (hw : s.Position w) (hm : M.CarriesTo g v w m) :
    ∃ c : ToralPoint D ℚ, (∀ τ χ, c (s.weight τ χ) = c χ) ∧
      (∀ a : S, c (D.datum.root a) = 0) ∧ s.Position (w + c) ∧
      ∀ d X, (C.rechart (g ≫ i.hom.hom)).splitBound (w + c) d
        (C.geometricAdjoint (rationalPoints.map i m) X) ↔ C.splitBound v d X := by
  let n := rationalPoints.map i m
  let E := C.rechart (g ≫ i.hom.hom)
  let H (d : ℚ) (X : Additive (lieKernel C.G K)) :=
    C.splitBound v d (C.geometricAdjoint n⁻¹ X)
  have hc : Compatible E H := compatible_inverse hp hr hC hi hm
  obtain ⟨q, hq⟩ := root_depths ht hs n v
  have h1 (a : R) (d : ℚ) : H d (E.root a) ↔ d ≤ q a := by
    have e := hq a d 1
    rw [one_smul, AddValuation.map_one, ← WithTop.coe_zero, WithTop.coe_le_coe,
      Rat.cast_nonpos, sub_nonpos] at e
    exact e
  have hb (d : ℚ) (X : Additive (lieKernel C.G K)) : rootBound E q d X ↔ H d X :=
    hc.rootBound_iff hp hr q hq
  have hgal (σ : Gal(K/F)) (d : ℚ) (X : Additive (lieKernel C.G K)) :
      rootBound E q d (σ • X) ↔ rootBound E q d X := by
    rw [hb, hb]
    have he := ht.position_iff.mp hv σ d (C.geometricAdjoint n⁻¹ X)
    rw [smul_geometric] at he
    exact he
  have hsub (a : S) : q (Set.inclusion h a) = w (D.datum.root a) := by
    have he (d : ℚ) : d ≤ q (Set.inclusion h a) ↔ d ≤ w (D.datum.root a) := by
      rw [← h1]
      change H d ((C.rechart (g ≫ i.hom.hom)).root (Set.inclusion h a)) ↔ _
      rw [← map_single_root (hi.rechart g) a]
      exact (inverse_subgroup hi hm d _).trans ((M.rechart g).splitBound_root_iff w d a)
    exact le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)
  have hn : E.NormalizedBy W := hC.rechart _
  obtain ⟨c, hfix, hS, hpos, -, he⟩ := exists_displacement hs hw h q
    (hc.depth_opposite h1 hp hr hn) (hc.depth_sum h1 hp hr hn)
    (total_depth (C := C) (u := g ≫ i.hom.hom) n v q hb) hgal hsub
  refine ⟨c, hfix, hS, hpos, fun d X => ?_⟩
  change E.splitBound (w + c) d (C.geometricAdjoint n X) ↔ _
  refine (he d _).trans ((hb d _).trans ?_)
  unfold H
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

end Langlands.Endoscopy.Weighted.Facet.SubsystemMotion
