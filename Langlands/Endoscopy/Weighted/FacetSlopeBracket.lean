import Langlands.Endoscopy.Weighted.FacetSlopeQuotient
import Langlands.Endoscopy.Weighted.FacetStandardGeometricGradingProof
import Langlands.Endoscopy.Weighted.FacetSplitBracketNonzero

/-! # The bracket on slope decompositions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Iwahori

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Ngo
open scoped CategoryTheory.MonObj GeometricLie RationalLie Langlands.GroupScheme.Lie.FieldLie
open FixesRational

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 150000

attribute [local instance] Facet.affineBaseChange Facet.relationsFinite Facet.rootsFinite

variable {D : BasedDatum.{i,x,y}} {R I : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {v p : ToralPoint D ℚ} {d e s : ℚ}
  {W : Words I} {N : ℕ}

local notation "Ω" => SeparableClosure F
local notation "𝔤" => Additive (lieKernel C.G Ω)
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

/-- Bracketing with a toral vector acts on each root line by evaluation. -/
theorem torus_lie_root (C : Chart R P) (T : ToralPoint D Ω) (a : R) :
    ⁅C.expand (T,0),C.root a⁆ = T (D.datum.root a) • C.root a := by
  obtain ⟨ξ,hξ,he⟩ := C.toral T
  rw [he,Chart.root,← Lie.adjoint_lie,← Lie.kernelBaseChangeLinearEquiv_lie,
    PinnedOrbit.toral_bracket ξ (C.mem a),← hξ,LeviCoordinates.coordinates_apply,
    map_smul,map_smul]

theorem torus_lie_torus (C : Chart R P) (T U : ToralPoint D Ω) :
    ⁅C.expand (T,0),C.expand (U,0)⁆ = 0 := by
  obtain ⟨ξ,hξ,he⟩ := C.toral T
  obtain ⟨ξ₂,_,hf⟩ := C.toral U
  have hm : toralVector C.p.toSplitPinning ξ₂ ∈ weightSpace C.p.toSplitPinning.inclusion 0 :=
    Lie.targetMap_mem_weightSpace_zero C.p.toSplitPinning.inclusion ξ₂
  rw [he,hf,← Lie.adjoint_lie,← Lie.kernelBaseChangeLinearEquiv_lie,
    PinnedOrbit.toral_bracket ξ hm,← hξ,← map_zero C.L.weight,LeviCoordinates.coordinates_apply,
    map_zero,zero_smul,map_zero,map_zero]

lemma bound_coroot (C : Chart R P) (v : ToralPoint D ℚ) (a : R) :
    C.splitBound v 0 (C.expand (toralCoroot Ω a,0)) := by
  refine ⟨fun χ => ?_,fun b => ?_⟩
  · simpa [toralCoroot_apply] using
      addValuation_intCast_nonneg (F := F) (D.datum.coroot' a χ)
  · simp

private lemma absent_bracket (a b : R) (hn : D.datum.root b ≠ -D.datum.root a)
    (hn' : ¬ ∃ c : R, D.datum.root c = D.datum.root a + D.datum.root b) :
    ⁅C.root a,C.root b⁆ = 0 := by
  have hw := Lie.lie_mem_weightSpace_add C.p.toSplitPinning.inclusion (C.mem a) (C.mem b)
  have hbot : weightSpace C.p.toSplitPinning.inclusion
      (C.L.weight (D.datum.root a) + C.L.weight (D.datum.root b)) = ⊥ := by
    by_contra hne
    have hsum : C.L.weight (D.datum.root a) + C.L.weight (D.datum.root b) ∈
        Set.range C.p.toSplitPinning.rootDatum.root := by
      rw [C.p.toSplitPinning.isRootDatum.2.1]
      refine ⟨fun h => hn ?_,hne⟩
      apply C.L.weight.injective
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_right h
    obtain ⟨i,hi⟩ := hsum
    apply hn'
    refine ⟨C.L.index i,C.L.weight.injective ?_⟩
    rw [C.L.root,map_add,hi]
  rw [hbot,Submodule.mem_bot] at hw
  unfold Chart.root
  rw [← Lie.adjoint_lie,← Lie.kernelBaseChangeLinearEquiv_lie,hw,map_zero,map_zero]

private theorem bound_root_bracket (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hw : C.NormalizedBy W) (v : ToralPoint D ℚ) (a b : R) :
    C.splitBound v (v (D.datum.root a) + v (D.datum.root b)) ⁅C.root a,C.root b⁆ := by
  obtain ⟨S,hS,-⟩ := splitModelGood_of_pieces splitWordModel splitSubsystem splitChartRank hp hr hw
  by_cases h : D.datum.root b = -D.datum.root a
  · obtain ⟨n,_,_,he,_⟩ := exists_bracket_normalized_opposite hp hr hw hS h
    rw [he,h,map_neg,add_neg_cancel]
    exact (bounded C v 0).zsmul_mem (bound_coroot C v a) n
  by_cases he : ∃ c : R, D.datum.root c = D.datum.root a + D.datum.root b
  · obtain ⟨c,hc⟩ := he
    obtain ⟨n,hn,-⟩ := exists_bracket_normalized hp hr hw hS hc
    rw [hn,← map_add,← hc]
    exact (bounded C v _).zsmul_mem ((C.splitBound_root_iff v _ c).mpr le_rfl) n
  rw [absent_bracket a b h he]
  exact splitBound_zero _ _ _

lemma split_sum (C : Chart R P) (X : Additive (lieKernel C.G Ω)) :
    X = C.expand ((C.expand.symm X).1,0) + ∑ a : R, (C.expand.symm X).2 a • C.root a := by
  change X = C.expand ((C.expand.symm X).1,0) +
    ∑ a : R, (C.expand.symm X).2 a • adjoint C.G Ω C.g
      (Lie.kernelBaseChangeLinearEquiv F Ω C.G Ω (C.raw a))
  rw [← C.roots,← map_add]
  simp

/-- Integrality of the bracket at all positions. -/
def IntegralBracket (C : Chart R P) : Prop :=
  ∀ (v : ToralPoint D ℚ) {d e : ℚ} {X Y : Additive (lieKernel C.G Ω)},
    C.splitBound v d X → C.splitBound v e Y → C.splitBound v (d+e) ⁅X,Y⁆

private theorem bound_torus_root {X Y : 𝔤} (hX : C.splitBound v d X) (hY : C.splitBound v e Y)
    (b : R) : C.splitBound v (d+e)
      ⁅C.expand ((C.expand.symm X).1,0),(C.expand.symm Y).2 b • C.root b⁆ := by
  rw [lie_smul,torus_lie_root,smul_smul,C.splitBound_smul_root_iff,AddValuation.map_mul]
  have he : rootDepth v (d+e) b = rootDepth v e b + d := by unfold rootDepth; ring
  rw [he,Rat.cast_add,WithTop.coe_add]
  exact add_le_add (hY.2 b) (hX.1 _)

theorem integralBracket (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hw : C.NormalizedBy W) : IntegralBracket C := by
  intro v d e X Y hX hY
  have heq := congrArg₂ (fun A B : 𝔤 => ⁅A,B⁆) (split_sum C X) (split_sum C Y)
  rw [heq,add_lie,lie_add,torus_lie_torus,zero_add,lie_sum,lie_add,sum_lie,sum_lie_sum]
  refine splitBound_add _ _ (splitBound_sum _ _ _ fun b _ => bound_torus_root hX hY b)
    (splitBound_add _ _ (splitBound_sum _ _ _ fun a _ => ?_)
      (splitBound_sum _ _ _ fun a _ => splitBound_sum _ _ _ fun b _ => ?_))
  · rw [← lie_skew,add_comm d e]
    exact bound_neg (bound_torus_root hY hX a)
  · rw [smul_lie,lie_smul,smul_smul]
    refine splitBound_smul _ _ _ ?_ (bound_root_bracket hp hr hw v a b)
    have he : d+e - (v (D.datum.root a) + v (D.datum.root b)) =
        rootDepth v d a + rootDepth v e b := by unfold rootDepth; ring
    rw [he,Rat.cast_add,WithTop.coe_add,AddValuation.map_mul]
    exact add_le_add (hX.2 a) (hY.2 b)

namespace IntegralBracket

variable (h : IntegralBracket C)

private lemma bound (h : IntegralBracket C) (X : bounded C v 0) (Y : bounded C v d) :
    C.splitBound v d ⁅X.val,Y.val⁆ := by simpa using h v X.property Y.property

private def op (h : IntegralBracket C) (X : bounded C v 0) (d : ℚ) :
    Layer C v d →+ Layer C v d :=
  QuotientAddGroup.lift (deeper C v d)
    (AddMonoidHom.mk' (fun Y : bounded C v d => reduce C v d ⟨⁅X.val,Y.val⁆,h.bound X Y⟩)
      (fun Y Z => by
        rw [← map_add]
        exact congrArg (reduce C v d) (Subtype.ext (lie_add _ _ _))))
    (by
      rintro Y ⟨e,he,hY⟩
      exact (reduce_zero_iff _).mpr ⟨e,he,by simpa using h v X.property hY⟩)

/-- The action of the depth-zero quotient on the quotient of depth `d`. -/
def bracket (h : IntegralBracket C) (v : ToralPoint D ℚ) (d : ℚ) :
    Layer C v 0 →+ Layer C v d →+ Layer C v d :=
  QuotientAddGroup.lift (deeper C v 0)
    (AddMonoidHom.mk' (fun X : bounded C v 0 => h.op X d) (by
      intro X Y
      apply AddMonoidHom.ext
      intro z
      obtain ⟨Z,rfl⟩ := reduce_surjective C v d z
      change reduce C v d ⟨⁅(X+Y).val,Z.val⁆,_⟩ =
        reduce C v d ⟨⁅X.val,Z.val⁆,_⟩ + reduce C v d ⟨⁅Y.val,Z.val⁆,_⟩
      rw [← map_add]
      exact congrArg (reduce C v d) (Subtype.ext (add_lie _ _ _))))
    (by
      rintro X ⟨e,he,hX⟩
      change h.op X d = 0
      apply AddMonoidHom.ext
      intro y
      obtain ⟨Y,rfl⟩ := reduce_surjective C v d y
      exact (reduce_zero_iff _).mpr ⟨e+d,by linarith,h v hX Y.property⟩)

lemma bracket_reduce (X : bounded C v 0) (Y : bounded C v d) :
    h.bracket v d (reduce C v 0 X) (reduce C v d Y) =
      reduce C v d ⟨⁅X.val,Y.val⁆,h.bound X Y⟩ := rfl

lemma intertwines {g : rationalPoints C.G} (hg : g ∈ C.fixer v) (hp : g ∈ C.fixer p) (d : ℚ) :
    Slices.Intertwines (h.bracket v d) (triangular hg hp 0) (triangular hg hp d) := by
  intro x y
  obtain ⟨X,rfl⟩ := reduce_surjective C v 0 x
  obtain ⟨Y,rfl⟩ := reduce_surjective C v d y
  change onLayer hg d (h.bracket v d (reduce C v 0 X) (reduce C v d Y)) =
    h.bracket v d (onLayer hg 0 (reduce C v 0 X)) (onLayer hg d (reduce C v d Y))
  rw [bracket_reduce,onLayer_reduce,onLayer_reduce,onLayer_reduce,bracket_reduce]
  apply congrArg (reduce C v d)
  apply Subtype.ext
  exact Lie.adjoint_lie Ω
    (Lie.affineMap C.G (Algebra.ofId F Ω) (AffineWeil.sectionsCoeffEquiv F C.G g))
    X.val Y.val

private lemma at_plus (X : bounded C v d) (s : ℚ) (p : ToralPoint D ℚ) :
    C.splitBound p (d+s) (mask C {a | slope v p a = s} X.val) := by
  refine shift_mask X.property fun a ha => ?_
  change slope v p a = s at ha
  linarith

private lemma at_minus (X : bounded C v d) (s : ℚ) (p : ToralPoint D ℚ) :
    C.splitBound (v+v-p) (d-s) (mask C {a | slope v p a = s} X.val) := by
  refine shift_mask X.property fun a ha => ?_
  change slope v p a = s at ha
  cases a <;> simp only [slope,coordShift,LinearMap.add_apply,LinearMap.sub_apply] at ha ⊢ <;>
    linarith

private lemma pure_of_off {V : Type*} [AddCommGroup V] {L : Slices V} {x : V}
    (ho : ∀ r, r ≠ s → L.proj r x = 0) : L.Pure s x := by
  apply sub_eq_zero.mp
  refine L.sum_eq_zero fun r _ => ?_
  rw [map_sub]
  by_cases hr : r = s
  · rw [hr,L.idem,sub_self]
  · rw [L.orth r s _ hr,ho r hr,sub_zero]

private lemma pure_of_bounds (Z : bounded C v d)
    (hp : C.splitBound p (d+s) Z.val) (hm : C.splitBound (v+v-p) (d-s) Z.val) :
    (slices C v p d).Pure s (reduce C v d Z) := by
  let L := slices C v p d
  have ho (r : ℚ) (hr : r ≠ s) : L.proj r (reduce C v d Z) = 0 := by
    change project C v d {a | slope v p a = r} _ = 0
    rw [project_reduce,reduce_zero_iff]
    rcases lt_or_gt_of_ne hr with hr | hr
    · refine ⟨d+s-r,by linarith,shift_mask hp ?_⟩
      intro a ha
      change slope v p a = r at ha
      unfold slope at ha ⊢
      linarith
    · refine ⟨d-s+r,by linarith,shift_mask hm ?_⟩
      intro a ha
      change slope v p a = r at ha
      cases a <;> simp only [slope,coordShift,LinearMap.add_apply,LinearMap.sub_apply] at ha ⊢ <;>
        linarith
  exact pure_of_off ho

/-- Bounds at `p` and its reflection about `v` force additivity of slopes in
the associated graded Lie action. -/
theorem homogeneous (v p : ToralPoint D ℚ) (d : ℚ) :
    Slices.Homogeneous (slices C v p 0) (slices C v p d) (h.bracket v d) := by
  intro s t x y hx hy
  obtain ⟨X,rfl⟩ := reduce_surjective C v 0 x
  obtain ⟨Y,rfl⟩ := reduce_surjective C v d y
  change project C v 0 {a | slope v p a = s} _ = _ at hx
  change project C v d {a | slope v p a = t} _ = _ at hy
  rw [← hx,← hy,project_reduce,project_reduce,bracket_reduce]
  apply pure_of_bounds
  · rw [show d+(s+t) = (0+s)+(d+t) by ring]
    exact h p (at_plus X s p) (at_plus Y t p)
  · rw [show d-(s+t) = (0-s)+(d-t) by ring]
    exact h _ (at_minus X s p) (at_minus Y t p)

end IntegralBracket

end Langlands.Endoscopy.Weighted.Facet.Iwahori
