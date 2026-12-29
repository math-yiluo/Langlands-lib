import Langlands.Endoscopy.Weighted.FacetCarryingLattices
import Langlands.Endoscopy.Weighted.FacetFixedGradeProof
import Langlands.Endoscopy.Weighted.FacetWeightImageProof
import Langlands.GroupScheme.Lie.GaloisFixedDescent

/-! # Translating a comparison of leading terms along apartment directions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie GeometricLie

universe i x y r u u' l
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 13000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I}

/-- Projection to the coordinates whose weights evaluate to `q` on `x`.
The toral summand has weight zero. -/
def weightSlice {L : Type l} [Field L] (x : ToralPoint D ℚ) (q : ℚ)
    (z : ToralPoint D L × (R → L)) : ToralPoint D L × (R → L) :=
  (if q = 0 then z.1 else 0, fun a => if x (D.datum.root a) = q then z.2 a else 0)

theorem weightSlice_ext {L : Type l} [Field L] (x : ToralPoint D ℚ)
    {z z' : ToralPoint D L × (R → L)}
    (h : ∀ q, weightSlice x q z = weightSlice x q z') : z = z' := by
  refine Prod.ext ?_ (funext fun a => ?_)
  · simpa [weightSlice] using congrArg Prod.fst (h 0)
  · simpa [weightSlice] using congrFun (congrArg Prod.snd (h (x (D.datum.root a)))) a

variable {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {t : Transport R k} {v w x y : ToralPoint D ℚ} {g : rationalPoints C.G}

local notation "K" => SeparableClosure F

namespace Chart

/-- Projection to the `q`-part of the geometric Lie algebra for the direction `x`. -/
def directionProjection (C : Chart R P) (x : ToralPoint D ℚ) (q : ℚ)
    (X : Additive (lieKernel C.G K)) : Additive (lieKernel C.G K) :=
  C.expand (weightSlice x q (C.expand.symm X))

/-- Action on directions, tested on rational characters and the weight projections
of the entire geometric Lie algebra. -/
structure MovesDirection (C : Chart R P) (g : rationalPoints C.G) (x y : ToralPoint D ℚ) : Prop where
  height (χ : rationalCharacters C.G) : y (LeviHeight.restrict C.p C.L χ) =
    x (LeviHeight.restrict C.p C.L χ)
  project (q : ℚ) (X : Additive (lieKernel C.G K)) :
    C.geometricAdjoint g (C.directionProjection x q X) =
      C.directionProjection y q (C.geometricAdjoint g X)

/-- The filtration after translation can be read off one weight at a time. -/
theorem splitBound_add_direction (C : Chart R P) (v x : ToralPoint D ℚ) (d : ℚ)
    (X : Additive (lieKernel C.G K)) : C.splitBound (v + x) d X ↔
      ∀ q : ℚ, C.splitBound v (d - q) (C.directionProjection x q X) := by
  simp only [splitBound, directionProjection, LinearEquiv.symm_apply_apply, weightSlice]
  constructor
  · rintro ⟨hT, hR⟩ q
    constructor
    · intro χ
      by_cases hq : q = 0
      · simpa [hq] using hT χ
      · simp [hq]
    · intro a
      split_ifs with ha
      · rw [← ha, show rootDepth v (d - x (D.datum.root a)) a = rootDepth (v + x) d a by
          simp only [rootDepth, LinearMap.add_apply]; ring]
        exact hR a
      · simp
  · intro h
    refine ⟨fun χ => ?_, fun a => ?_⟩
    · simpa using (h 0).1 χ
    · rw [show rootDepth (v + x) d a = rootDepth v (d - x (D.datum.root a)) a by
        simp only [rootDepth, LinearMap.add_apply]; ring]
      simpa using (h (x (D.datum.root a))).2 a

theorem Carries.translate (hg : C.Carries v w g) (h : C.MovesDirection g x y) :
    C.Carries (v + x) (w + y) g where
  height χ := by
    rw [hg.height, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.add_apply, h.height, add_sub_add_right_eq_sub]
  bounds d X := by
    change C.splitBound (w + y) d (C.geometricAdjoint g X) ↔ _
    rw [splitBound_add_direction, splitBound_add_direction]
    exact forall_congr' fun q => (congrArg (C.splitBound w (d - q)) (h.project q X).symm).to_iff.trans
      (hg.bounds (d - q) _)

/-- A weight projection is rational if its partition of the roots is stable
under the transport. -/
theorem exists_directionProjection (ht : C.Realizes t)
    (hx : ∀ τ (a : R), x (D.datum.root (t.index τ a)) = x (D.datum.root a))
    (q : ℚ) (X : RationalLie.Space C.G) : ∃ Y : RationalLie.Space C.G,
      (GeometricLie.extend K C.G Y).val =
        C.directionProjection x q (GeometricLie.extend K C.G X).val := by
  let Z := (GeometricLie.extend K C.G X).val
  let H := (C.expand.symm Z).1
  let z := (C.expand.symm Z).2
  have hfix (σ : Gal(K/F)) : σ • C.directionProjection x q Z = C.directionProjection x q Z := by
    obtain ⟨τ, hσ⟩ := WeightImage.exists_realizedBy B σ
    choose c _ hc using ht.multiplier τ σ hσ
    have he := C.smul_expand ht hσ (fun a => (c a).val.val) hc H z
    have h0 : σ • C.expand (H,z) = C.expand (H,z) := by
      change σ • C.expand (C.expand.symm Z) = C.expand (C.expand.symm Z)
      rw [LinearEquiv.apply_symm_apply]
      exact (GeometricLie.extend K C.G X).property σ
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp (C.expand.injective (he.symm.trans h0))
    change σ • C.expand (weightSlice x q (H,z)) = C.expand (weightSlice x q (H,z))
    rw [weightSlice, C.smul_expand ht hσ (fun a => (c a).val.val) hc]
    apply congrArg C.expand
    refine Prod.ext ?_ (funext fun b => ?_)
    · split_ifs
      · exact h₁
      · ext χ
        simp [changePoint, weylPoint, galoisValues]
    · obtain ⟨a, rfl⟩ := (t.index τ).surjective b
      by_cases ha : x (D.datum.root a) = q
      · simpa [hx, ha] using congrFun h₂ (t.index τ a)
      · simp [hx, ha]
  obtain ⟨Y, hY⟩ := Lie.exists_lieKernelMapLinear_eq_of_fixed F K C.G
    ⟨C.directionProjection x q Z, hfix⟩
  exact ⟨Y, hY⟩

namespace Coordinates

variable (f : C.Coordinates)
  {d q : ℚ} {X Y : RationalLie.Space C.G}

theorem mem_directionProjection
    (hX : X ∈ f.lattice (v + x) d)
    (h : (GeometricLie.extend K C.G Y).val =
      C.directionProjection x q (GeometricLie.extend K C.G X).val) :
    Y ∈ f.lattice v (d - q) := by
  rw [← f.splitBound_iff, h]
  exact (C.splitBound_add_direction v x d _).mp ((f.splitBound_iff _ _ _).mpr hX) q

theorem coords_directionProjection
    (h : (GeometricLie.extend K C.G Y).val =
      C.directionProjection x q (GeometricLie.extend K C.G X).val) :
    f.coords Y = weightSlice x q (f.coords X) := by
  rw [← f.spec, ← f.spec, directionProjection, LinearEquiv.symm_apply_apply] at h
  obtain ⟨hT, hR⟩ := Prod.ext_iff.mp (C.expand.injective h)
  refine Prod.ext (LinearMap.ext fun χ => ?_) (funext fun a => ?_)
  · apply Subtype.ext
    by_cases hq : q = 0 <;>
      simpa [weightSlice, hq, TameFrame.geometricPoint] using LinearMap.congr_fun hT χ
  · apply Subtype.ext
    by_cases ha : x (D.datum.root a) = q <;>
      simpa [weightSlice, ha] using congrFun hR a

/-- Projecting at the translated position and shifting the depth gives
the corresponding projection of the leading term. -/
theorem leading_directionProjection
    (hX : X ∈ f.lattice (v + x) d) (hY : Y ∈ f.lattice v (d - q))
    (h : (GeometricLie.extend K C.G Y).val =
      C.directionProjection x q (GeometricLie.extend K C.G X).val) :
    f.leading v (d - q) ⟨Y, hY⟩ = weightSlice x q (f.leading (v + x) d ⟨X, hX⟩) := by
  have he := f.coords_directionProjection h
  refine Prod.ext (LinearMap.ext fun χ => ?_) (funext fun a => ?_)
  · change P.graded.reduce (d - q) ⟨(f.coords Y).1 χ, hY.1 χ⟩ =
      (if q = 0 then (f.leading (v + x) d ⟨X, hX⟩).1 else 0) χ
    by_cases hq : q = 0
    · rw [ite_eq_left hq]
      exact P.graded.reduce_congr (by simp [hq] : d - q = d) (hY.1 χ) (hX.1 χ)
        (by simp [he, weightSlice, hq])
    · rw [ite_eq_right hq]
      exact (congrArg (P.graded.reduce (d - q))
        (show (⟨(f.coords Y).1 χ, hY.1 χ⟩ : P.graded.piece (d - q)) = 0 from
          Subtype.ext (by simp [he, weightSlice, hq]))).trans (map_zero _)
  · change P.graded.reduce (rootDepth v (d - q) a) ⟨(f.coords Y).2 a, hY.2 a⟩ =
      if x (D.datum.root a) = q then (f.leading (v + x) d ⟨X, hX⟩).2 a else 0
    by_cases ha : x (D.datum.root a) = q
    · rw [ite_eq_left ha]
      have hd : rootDepth v (d - q) a = rootDepth (v + x) d a := by
        simp only [rootDepth, LinearMap.add_apply, ha]
        ring
      exact P.graded.reduce_congr hd (hY.2 a) (hX.2 a) (by simp [he, weightSlice, ha])
    · rw [ite_eq_right ha]
      exact (congrArg (P.graded.reduce (rootDepth v (d - q) a))
        (show (⟨(f.coords Y).2 a, hY.2 a⟩ : P.graded.piece (rootDepth v (d - q) a)) = 0
          from Subtype.ext (by simp [he, weightSlice, ha]))).trans (map_zero _)

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F']
  {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
  {E : Chart R P'} {g' : rationalPoints E.G}

/-- Compatibility of the two adjoint actions on leading terms at one pair of
positions, at all depths. -/
def MatchesMotion (f : C.Coordinates) (b : E.Coordinates) (v w : ToralPoint D ℚ)
    (g : rationalPoints C.G) (g' : rationalPoints E.G) : Prop :=
  ∀ (d : ℚ) (X : RationalLie.Space C.G) (Y : RationalLie.Space E.G)
    (hX : X ∈ f.lattice v d) (hY : Y ∈ b.lattice v d)
    (hX' : g • X ∈ f.lattice w d) (hY' : g' • Y ∈ b.lattice w d),
    f.leading v d ⟨X, hX⟩ = b.leading v d ⟨Y, hY⟩ →
    f.leading w d ⟨g • X, hX'⟩ = b.leading w d ⟨g' • Y, hY'⟩

variable {f} {b : E.Coordinates}

/-- A comparison at one pair of positions extends along any direction
transported in the same way in both charts. -/
theorem MatchesMotion.translate (h : f.MatchesMotion b v w g g')
    (ht : C.Realizes t) (ht' : E.Realizes t)
    (hg : C.Carries v w g) (hg' : E.Carries v w g')
    (hx : ∀ τ (a : R), x (D.datum.root (t.index τ a)) = x (D.datum.root a))
    (hm : C.MovesDirection g x y) (hm' : E.MovesDirection g' x y) :
    f.MatchesMotion b (v + x) (w + y) g g' := by
  intro d X Y hX hY hX' hY' he
  apply weightSlice_ext y
  intro q
  obtain ⟨U, hu⟩ := exists_directionProjection ht hx q X
  obtain ⟨V, hv⟩ := exists_directionProjection ht' hx q Y
  have hU := f.mem_directionProjection hX hu
  have hV := b.mem_directionProjection hY hv
  have hU' := (hg.smul_mem_lattice_iff f _ _).mpr hU
  have hV' := (hg'.smul_mem_lattice_iff b _ _).mpr hV
  have hUV := h (d - q) U V hU hV hU' hV' (by
    rw [f.leading_directionProjection hX hU hu, b.leading_directionProjection hY hV hv, he])
  have hu' : (GeometricLie.extend K C.G (g • U)).val =
      C.directionProjection y q (GeometricLie.extend K C.G (g • X)).val := by
    rw [C.extend_smul, C.extend_smul, hu, hm.project]
  have hv' : (GeometricLie.extend (SeparableClosure F') E.G (g' • V)).val =
      E.directionProjection y q (GeometricLie.extend (SeparableClosure F') E.G (g' • Y)).val := by
    rw [E.extend_smul, E.extend_smul, hv, hm'.project]
  rw [← f.leading_directionProjection hX' hU' hu', ← b.leading_directionProjection hY' hV' hv']
  exact hUV

end Coordinates
end Chart
end Langlands.Endoscopy.Weighted.Facet
