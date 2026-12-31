import Langlands.Endoscopy.Weighted.FacetSlopeAction
import Langlands.Endoscopy.Weighted.FacetFixesRationalProof
import Langlands.Endoscopy.Weighted.FacetFixerSteps

/-! # Slope decomposition on the geometric Lie quotients -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Iwahori

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj GeometricLie RationalLie
open FixesRational

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {v p : ToralPoint D ℚ} {d s : ℚ}

local notation "Ω" => SeparableClosure F
local notation "𝔤" => Additive (lieKernel C.G Ω)

lemma weaken {X : 𝔤} (hs : s ≤ d) (hX : C.splitBound v d X) : C.splitBound v s X := by
  refine ⟨fun χ => le_trans ?_ (hX.1 χ),fun a => le_trans ?_ (hX.2 a)⟩
  · exact WithTop.coe_le_coe.mpr (Rat.cast_le.mpr hs)
  · exact WithTop.coe_le_coe.mpr (Rat.cast_le.mpr (sub_le_sub_right hs _))

lemma bound_neg {X : 𝔤} (hX : C.splitBound v d X) : C.splitBound v d (-X) := by
  refine ⟨fun χ => ?_,fun a => ?_⟩
  · simpa only [map_neg,Prod.fst_neg,LinearMap.neg_apply,AddValuation.map_neg] using hX.1 χ
  · simpa only [map_neg,Prod.snd_neg,Pi.neg_apply,AddValuation.map_neg] using hX.2 a

/-- The lattice in the Lie algebra over the separable closure. -/
def bounded (C : Chart R P) (v : ToralPoint D ℚ) (d : ℚ) :
    AddSubgroup (Additive (lieKernel C.G (SeparableClosure F))) where
  carrier := {X | C.splitBound v d X}
  zero_mem' := splitBound_zero C v d
  add_mem' := splitBound_add C v
  neg_mem' := bound_neg

/-- Vectors of strictly greater depth. -/
def deeper (C : Chart R P) (v : ToralPoint D ℚ) (d : ℚ) : AddSubgroup (bounded C v d) where
  carrier := {X | ∃ e, d < e ∧ C.splitBound v e X.val}
  zero_mem' := ⟨d+1,by linarith,splitBound_zero _ _ _⟩
  add_mem' := by
    rintro X Y ⟨e,he,hX⟩ ⟨f,hf,hY⟩
    exact ⟨min e f,lt_min he hf,splitBound_add _ _ (weaken (min_le_left _ _) hX)
      (weaken (min_le_right _ _) hY)⟩
  neg_mem' := by
    rintro X ⟨e,he,hX⟩
    exact ⟨e,he,bound_neg hX⟩

/-- A geometric depth quotient, without taking Galois invariants. -/
def Layer (C : Chart R P) (v : ToralPoint D ℚ) (d : ℚ) :=
  (bounded C v d) ⧸ deeper C v d

instance layerAddCommGroup (C : Chart R P) (v : ToralPoint D ℚ) (d : ℚ) :
    AddCommGroup (Layer C v d) := inferInstanceAs (AddCommGroup ((bounded C v d) ⧸ deeper C v d))

def reduce (C : Chart R P) (v : ToralPoint D ℚ) (d : ℚ) : bounded C v d →+ Layer C v d :=
  QuotientAddGroup.mk' (deeper C v d)

lemma reduce_surjective (C : Chart R P) (v : ToralPoint D ℚ) (d : ℚ) :
    Function.Surjective (reduce C v d) := QuotientAddGroup.mk'_surjective (deeper C v d)

lemma reduce_zero_iff (X : bounded C v d) :
    reduce C v d X = 0 ↔ ∃ e, d < e ∧ C.splitBound v e X.val := QuotientAddGroup.eq_zero_iff (N := deeper C v d) X

/-- The endomorphism induced by a filtered additive map. -/
def induced (f : 𝔤 →+ 𝔤) (hf : ∀ {e X}, C.splitBound v e X → C.splitBound v e (f X))
    (d : ℚ) : Layer C v d →+ Layer C v d :=
  QuotientAddGroup.map (deeper C v d) (deeper C v d)
    (AddMonoidHom.mk' (fun X : bounded C v d => (⟨f X.val,hf X.property⟩ : bounded C v d))
      (fun X Y => Subtype.ext (map_add f X.val Y.val)))
    (by
      rintro X ⟨e,he,hX⟩
      exact ⟨e,he,hf hX⟩)

lemma induced_reduce (f : 𝔤 →+ 𝔤) (hf : ∀ {e X}, C.splitBound v e X → C.splitBound v e (f X))
    (X : bounded C v d) : induced f hf d (reduce C v d X) =
      reduce C v d ⟨f X.val,hf X.property⟩ := rfl

open Classical in
/-- Retain only the indicated absolute root lines and, if requested, the torus. -/
def mask (C : Chart R P) (S : Set (Option R)) :
    AddMonoid.End (Additive (lieKernel C.G (SeparableClosure F))) :=
  AddMonoidHom.mk' (fun X => C.expand
    (if none ∈ S then (C.expand.symm X).1 else 0,
      fun a => if some a ∈ S then (C.expand.symm X).2 a else 0)) (by
        intro X Y
        rw [← map_add,map_add C.expand.symm]
        apply congrArg C.expand
        apply Prod.ext
        · by_cases h : none ∈ S <;> simp [h]
        · funext a
          by_cases h : some a ∈ S <;> simp [h])

lemma mask_apply (C : Chart R P) (S : Set (Option R)) (X : Additive (lieKernel C.G Ω)) :
    C.expand.symm (mask C S X) =
      (Set.indicator S (fun _ => (C.expand.symm X).1) none,
       fun a => Set.indicator S (fun _ => (C.expand.symm X).2 a) (some a)) := by
  classical
  exact C.expand.symm_apply_apply _

lemma bound_mask (S : Set (Option R)) {X : 𝔤} (hX : C.splitBound v d X) :
    C.splitBound v d (mask C S X) := by
  classical
  refine ⟨fun χ => ?_,fun a => ?_⟩
  · by_cases h : none ∈ S
    · simpa [mask_apply,Set.indicator,h] using hX.1 χ
    · simp [mask_apply,Set.indicator,h]
  · by_cases h : some a ∈ S
    · simpa [mask_apply,Set.indicator,h] using hX.2 a
    · simp [mask_apply,Set.indicator,h]

lemma mask_inter (S T : Set (Option R)) (X : 𝔤) : mask C S (mask C T X) = mask C (S ∩ T) X := by
  classical
  apply C.expand.symm.injective
  rw [mask_apply,mask_apply,mask_apply]
  apply Prod.ext
  · by_cases h : none ∈ S <;> simp [Set.indicator,h]
  · funext a
    by_cases h : some a ∈ S <;> simp [Set.indicator,h]

lemma mask_empty (X : 𝔤) : mask C ∅ X = 0 := by
  apply C.expand.symm.injective
  simp [mask_apply]
  rfl

/-- A coordinate projection on the geometric quotient. -/
def project (C : Chart R P) (v : ToralPoint D ℚ) (d : ℚ) (S : Set (Option R)) :
    Layer C v d →+ Layer C v d := induced (mask C S) (bound_mask S) d

lemma project_reduce (S : Set (Option R)) (X : bounded C v d) :
    project C v d S (reduce C v d X) = reduce C v d ⟨mask C S X.val,bound_mask S X.property⟩ := rfl

lemma project_inter (S T : Set (Option R)) (x : Layer C v d) :
    project C v d S (project C v d T x) = project C v d (S ∩ T) x := by
  obtain ⟨X,rfl⟩ := reduce_surjective C v d x
  rw [project_reduce,project_reduce,project_reduce]
  exact congrArg (reduce C v d) (Subtype.ext (mask_inter S T X.val))

lemma project_empty (x : Layer C v d) : project C v d ∅ x = 0 := by
  obtain ⟨X,rfl⟩ := reduce_surjective C v d x
  rw [project_reduce]
  exact (congrArg (reduce C v d) (show (⟨mask C ∅ X.val,bound_mask ∅ X.property⟩ : bounded C v d) = 0
    from Subtype.ext (mask_empty X.val))).trans (map_zero _)

lemma mask_sum {Idx : Type*} (l : Option R → Idx) (J : Finset Idx)
    (hJ : ∀ i, l i ∈ J) (X : 𝔤) : (∑ j ∈ J, mask C {a | l a = j} X) = X := by
  classical
  apply C.expand.symm.injective
  rw [map_sum]
  simp only [mask_apply,Set.indicator,Set.mem_ofPred_eq]
  apply Prod.ext
  · simp [Prod.fst_sum,hJ]
  · funext a
    simp [Prod.snd_sum,Finset.sum_apply,hJ]

lemma project_sum {Idx : Type*} (l : Option R → Idx) (J : Finset Idx)
    (hJ : ∀ i, l i ∈ J) (x : Layer C v d) :
    (∑ j ∈ J, project C v d {a | l a = j} x) = x := by
  classical
  obtain ⟨X,rfl⟩ := reduce_surjective C v d x
  simp only [project_reduce]
  rw [← map_sum]
  apply congrArg (reduce C v d)
  apply Subtype.ext
  change (bounded C v d).subtype _ = X.val
  rw [map_sum]
  exact mask_sum l J hJ X.val

/-- Slope of a root line or of the torus, measured towards `p`. -/
def slope (v p : ToralPoint D ℚ) (a : Option R) := coordShift p a - coordShift v a

lemma project_orth (i j : ℚ) (x : Layer C v d) (p : ToralPoint D ℚ) (h : i ≠ j) :
    project C v d {a | slope v p a = i} (project C v d {a | slope v p a = j} x) = 0 := by
  have he : {a : Option R | slope v p a = i} ∩ {a | slope v p a = j} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro a ha
    exact h (Eq.trans (Eq.symm ha.1) ha.2)
  rw [project_inter,he,project_empty]

/-- Group coordinates by slope. -/
def slices (C : Chart R P) (v p : ToralPoint D ℚ) (d : ℚ) : Slices (Layer C v d) where
  index := (Set.finite_range (slope (R := R) v p)).toFinset
  proj s := project C v d {a | slope v p a = s}
  sum := project_sum (slope v p) (Set.finite_range (slope (R := R) v p)).toFinset
    (fun i => (Set.Finite.mem_toFinset _).mpr ⟨i,rfl⟩)
  idem := by intro i x; rw [project_inter,Set.inter_self]
  orth i j x := project_orth i j x p

/-- Moving the base point adds the slope to the depth bound on each line. -/
lemma shift_mask {S : Set (Option R)} {X : 𝔤} (hX : C.splitBound v d X)
    (hS : ∀ a ∈ S, s - d ≤ slope v p a) : C.splitBound p s (mask C S X) := by
  classical
  refine ⟨fun χ => ?_, fun a => ?_⟩
  · by_cases h : none ∈ S
    · have hs := hS none h
      simp only [slope,coordShift,sub_zero,sub_nonpos] at hs
      simpa [mask_apply,Set.indicator,h] using (weaken hs hX).1 χ
    · simp [mask_apply,Set.indicator,h]
  · by_cases h : some a ∈ S
    · have hs := hS (some a) h
      simp only [slope,coordShift] at hs
      have he : rootDepth p s a ≤ rootDepth v d a := by unfold rootDepth; linarith
      simpa [mask_apply,Set.indicator,h] using
        (WithTop.coe_le_coe.mpr (Rat.cast_le.mpr he)).trans (hX.2 a)
    · simp [mask_apply,Set.indicator,h]

variable {g : rationalPoints C.G}

lemma adjoint_bound (hg : g ∈ C.fixer v) {X : 𝔤} (hX : C.splitBound v d X) :
    C.splitBound v d (C.geometricAdjoint g X) :=
  (((C.fixes_iff v g).mp hg).2 d X).mpr hX

def onLayer (hg : g ∈ C.fixer v) (d : ℚ) : Layer C v d →+ Layer C v d :=
  induced (C.geometricAdjoint g).toAddMonoidHom (adjoint_bound hg) d

lemma onLayer_reduce (hg : g ∈ C.fixer v) (X : bounded C v d) :
    onLayer hg d (reduce C v d X) =
      reduce C v d ⟨C.geometricAdjoint g X.val,adjoint_bound hg X.property⟩ := rfl

lemma onLayer_mul {h : rationalPoints C.G} (hg : g ∈ C.fixer v) (hh : h ∈ C.fixer v)
    (x : Layer C v d) :
    onLayer hg d (onLayer hh d x) = onLayer ((C.fixer v).mul_mem hg hh) d x := by
  obtain ⟨X,rfl⟩ := reduce_surjective C v d x
  rw [onLayer_reduce,onLayer_reduce,onLayer_reduce]
  apply congrArg (reduce C v d)
  apply Subtype.ext
  exact (congrArg (fun f => f X.val) (map_mul C.geometricAdjoint g h)).symm

lemma onLayer_one (x : Layer C v d) : onLayer (C.fixer v).one_mem d x = x := by
  obtain ⟨X,rfl⟩ := reduce_surjective C v d x
  rw [onLayer_reduce]
  apply congrArg (reduce C v d)
  apply Subtype.ext
  exact congrArg (fun f => f X.val) (map_one C.geometricAdjoint)

lemma onLayer_eq_one (hg : g ∈ C.fixer v) (he : g = 1) (x : Layer C v d) :
    onLayer hg d x = x := by
  subst g
  exact onLayer_one x

/-- The full fixer acts on every geometric quotient. -/
def layerEquiv (hg : g ∈ C.fixer v) (d : ℚ) : Layer C v d ≃+ Layer C v d where
  toFun := onLayer hg d
  invFun := onLayer ((C.fixer v).inv_mem hg) d
  left_inv x := by
    rw [onLayer_mul]
    exact onLayer_eq_one _ (inv_mul_cancel _) _
  right_inv x := by
    rw [onLayer_mul]
    exact onLayer_eq_one _ (mul_inv_cancel _) _
  map_add' := map_add _

/-- A component of smaller slope gains strictly in depth at `v` since
the action also preserves the bound at `p`. -/
lemma triangular_onLayer (hg : g ∈ C.fixer v) (hp : g ∈ C.fixer p) {x : Layer C v d}
    (hx : (slices C v p d).Pure s x) : (slices C v p d).Above s (onLayer hg d x) := by
  intro r hr
  obtain ⟨X,rfl⟩ := reduce_surjective C v d x
  change project C v d {a | slope v p a = s} (reduce C v d X) = reduce C v d X at hx
  change project C v d {a | slope v p a = r} (onLayer hg d (reduce C v d X)) = 0
  rw [← hx,project_reduce,onLayer_reduce,project_reduce,reduce_zero_iff]
  have he : C.splitBound p (d+s) (mask C {a | slope v p a = s} X.val) := by
    refine shift_mask X.property fun a ha => ?_
    change slope v p a = s at ha
    linarith
  refine ⟨d+s-r,by linarith,shift_mask (adjoint_bound hp he) ?_⟩
  intro a ha
  change slope v p a = r at ha
  unfold slope at ha ⊢
  linarith

def triangular (hg : g ∈ C.fixer v) (hp : g ∈ C.fixer p) (d : ℚ) :
    (slices C v p d).Triangular where
  act := layerEquiv hg d
  forward := triangular_onLayer hg hp
  backward := triangular_onLayer ((C.fixer v).inv_mem hg) ((C.fixer p).inv_mem hp)

end Langlands.Endoscopy.Weighted.Facet.Iwahori
