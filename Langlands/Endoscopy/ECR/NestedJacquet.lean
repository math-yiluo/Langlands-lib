import Langlands.Endoscopy.ECR.OuterProjection
import Langlands.Representation.Parabolic.FlattenedJacquetGrothendieck
import Langlands.Representation.Parabolic.OrderedTensorOccurrences
import Langlands.Representation.Parabolic.ThreeBlockRefinementGeometry
import Langlands.Representation.Induction.SingleBlock

/-! # Jacquet restriction in symmetric three-block coordinates -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open GeneralLinear Geometric Parabolic Aubert Classification SmoothRep MixedProductTensor
open SmoothRep.FiniteLengthGrothendieckGroup OrdinarySelection
open Classification.TwoSupercuspidalPartialDerivatives
open scoped Classical TensorProduct
universe v w

variable {d m p : ℕ} [Fact p.Prime] {E : PadicField.{v} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]

local notation "𝒟" => ({} : E.TopologicalData)

/-- Compare ordered restriction with a refinement even when the total ranks are
written with different parentheses. The two coordinate maps have a common source. -/
theorem ordered_jacquet {n n' : ℕ} (h : n = n') (A : BlockShape n) (C : BlockShape n')
    (S : BlockRefinement C)
    (e : ((i : Fin C.length) × Fin (S i).length) ≃ Fin A.length)
    (hs : ∀ q, (S q.1).size q.2 = A.size (e q))
    (ho : ∀ a b : (i : Fin C.length) × Fin (S i).length,
      a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.val < b.2.val) → e a < e b)
    {U : Type v} [Group U] [TopologicalSpace U]
    (f : U ≃ₜ* A.Levi E.Carrier) (g : U ≃ₜ* (∀ i, (S i).Levi E.Carrier))
    (he : ∀ x q, HEq (g x q.1 q.2) (f x (e q)))
    (x : Classes.{v,max v w} E n) :
    FiniteLengthGrothendieckGroup.pullback f (normalizedJacquetK0 E 𝒟 A x) =
    FiniteLengthGrothendieckGroup.pullback (g.trans (refinedLeviEquivContinuous E.Carrier C S))
      (normalizedRefinedJacquetK0 E 𝒟 C S (normalizedJacquetK0 E 𝒟 C (moveRank 𝒟 h x))) := by
  subst n'
  have hA : C.flatten S = A := A.flatten_eq_of_orderedLabels C S e ho hs
  subst A
  have heq : e = C.flattenBlockEquiv S := by
    ext q
    have hv := congrArg Fin.val ((C.flatten S).orderedFlatten_label C S e ho q)
    simpa only [Fin.val_cast] using hv.symm
  subst e
  have hfg : g = f.trans (flattenedLeviProductEquivContinuous E.Carrier C S) := by
    apply ContinuousMulEquiv.ext
    intro z
    apply (flattenedLeviProductEquivContinuous E.Carrier C S).symm.injective
    rw [ContinuousMulEquiv.trans_apply,ContinuousMulEquiv.symm_apply_apply]
    funext k
    have hk := he z ((C.flattenBlockEquiv S).symm k)
    rw [Equiv.apply_symm_apply] at hk
    exact eq_of_heq hk
  subst g
  rw [← normalizedFlattenedJacquetK0_eq]
  change FiniteLengthGrothendieckGroup.pullback f
    (FiniteLengthGrothendieckGroup.pullback (flattenedLeviEquivContinuous E.Carrier C S)
      (normalizedComposedJacquetK0 E 𝒟 C S x)) = _
  exact (LinearMap.congr_fun (pullback_trans (flattenedLeviEquivContinuous E.Carrier C S) f)
    (normalizedComposedJacquetK0 E 𝒟 C S x)).symm

variable (hd : 0 < d) (hm : 0 < m)
local notation "C" => Shahidi.twoBlocks d (m+d) hd (Nat.add_pos_left hm d)
local notation "S" => leftRefinement d m d hd hm hd
local notation "P" => Product d m E.Carrier
local notation "ι₀" => BlockShape.singleBlockLeviEquivContinuous (S 0) rfl E.Carrier

/-- The one-block Levi on the first factor and the two-block Levi on the rest. -/
def splitCoordinates : P ≃ₜ* (∀ i, (S i).Levi E.Carrier) where
  toFun x := Fin.cons ((ι₀).symm x.1.1)
    (Fin.cons (rightCoordinates (E := E) hm hd (x.1.2,x.2)) finZeroElim)
  invFun y := ((ι₀ (y 0),((rightCoordinates (E := E) hm hd).symm (y 1)).1),
    ((rightCoordinates (E := E) hm hd).symm (y 1)).2)
  left_inv x := by
    have h := (rightCoordinates (E := E) hm hd).symm_apply_apply (x.1.2,x.2)
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext (Prod.ext ((ι₀).apply_symm_apply x.1.1) h₁) h₂
  right_inv y := by
    funext i
    fin_cases i
    · exact (ι₀).symm_apply_apply _
    · exact (rightCoordinates (E := E) hm hd).apply_symm_apply _
  map_mul' x y := by
    funext i
    fin_cases i
    · exact map_mul (ι₀).symm x.1.1 y.1.1
    · exact map_mul (rightCoordinates (E := E) hm hd) (x.1.2,x.2) (y.1.2,y.2)
  continuous_toFun := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact (ι₀).symm.continuous.comp (continuous_fst.comp continuous_fst)
    · exact (rightCoordinates (E := E) hm hd).continuous.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  continuous_invFun := by
    have h := (rightCoordinates (E := E) hm hd).symm.continuous.comp
      (continuous_apply (A := fun i => (S i).Levi E.Carrier) (1 : Fin 2))
    exact (((ι₀).continuous.comp (continuous_apply (A := fun i => (S i).Levi E.Carrier)
      (0 : Fin 2))).prodMk h.fst).prodMk h.snd

/-- Refine the second block of ranks $d,m+d$ and put the outer pair first. -/
def nestedJacquet : (C).FiniteLengthGrothendieckGroup.{w,v} E.Carrier →ₗ[ℤ]
    SmoothRep.FiniteLengthGrothendieckGroup.{0,v,max v w} ℂ P :=
  (FiniteLengthGrothendieckGroup.pullback ((splitCoordinates (E := E) hd hm).trans
    (refinedLeviEquivContinuous E.Carrier C S))).comp (normalizedRefinedJacquetK0 E 𝒟 C S)

theorem nestedJacquet_eq (m : ℕ) (x : Classes.{v,max v w} E (d+(m+1)+d)) :
    FiniteLengthGrothendieckGroup.pullback (continuousCoordinates hd E.Carrier (m+1)).symm
      (normalizedJacquetK0 E 𝒟 (blocks hd (m+1)) x) =
    nestedJacquet hd (Nat.succ_pos m) (normalizedJacquetK0 E 𝒟
      (Shahidi.twoBlocks d (m+1+d) hd (by omega)) (moveRank 𝒟 (Nat.add_assoc d (m+1) d) x)) := by
  have h := Nat.succ_pos m
  refine ordered_jacquet (Nat.add_assoc d (m+1) d) (blocks hd (m+1)) _
    (leftRefinement d (m+1) d hd h hd) (leftLabelEquiv d (m+1) d hd h hd)
    (leftLabelEquiv_size d (m+1) d hd h hd) (leftLabelEquiv_lex d (m+1) d hd h hd)
    _ (splitCoordinates hd h) ?_ x
  rintro z ⟨i,j⟩
  fin_cases i
  · fin_cases j
    apply heq_of_eq
    exact BlockShape.singleBlockLeviEquiv_symm_coordinate
      (leftRefinement d (m+1) d hd h hd (0 : Fin 2)) rfl z.1.1 (0 : Fin 1)
  · fin_cases j <;> rfl

end Langlands.Endoscopy.ECR.SymmetricBlocks
