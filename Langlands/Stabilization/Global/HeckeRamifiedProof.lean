import Langlands.Stabilization.Global.HeckeRamified

/-! # Proof of the localization of the integrated characters of a positive expansion

The outside value is the inverse central character of any admissible shift,
tests represented by a product are invariant under the outside units, and on
an assembled family the integrated characters vanish off the unramified
support and factor into local characters. See `HeckeRamifiedProof.md`. -/

noncomputable section
set_option autoImplicit false
open scoped Classical CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.Global

universe u i r k z j p w t y

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

namespace HeckeData.ProductAt

variable {D : HeckeData F G} {τ : HeckeData.Symmetries F G} {S : Finset (Place F)}

/-- Two admissible shifts at the same point have the same central character. -/
theorem χ_eq_of_outsideShift (M : D.ProductAt τ S) (hM : M.CentralUnits)
    {x : AdelicGroupPoints F G} {z y : D.X}
    (hz : D.OutsideShift M.K (finitePlacesIn S) x z)
    (hy : D.OutsideShift M.K (finitePlacesIn S) x y) : D.χ z = D.χ y := by
  have e : (z * y⁻¹ : D.X).val = (x * z.val⁻¹)⁻¹ * (x * y.val⁻¹) := by
    show z.val * y.val⁻¹ = _
    group
  have h := hM (z * y⁻¹) ?_ ?_ ?_
  · rwa [map_mul, map_inv, mul_inv_eq_one] at h
  · rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hz.1, hy.1, inv_one, mul_one]
  · intro q hq
    rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hz.2.1 q hq, hy.2.1 q hq,
      inv_one, mul_one]
  · intro q hq
    rw [e, map_mul, map_inv]
    exact mul_mem (inv_mem (hz.2.2 q hq)) (hy.2.2 q hq)

/-- Under `CentralUnits` the outside value can be computed from any
admissible shift. -/
theorem outsideValue_eq (M : D.ProductAt τ S) (hM : M.CentralUnits)
    (x : AdelicGroupPoints F G) (z : D.X) (hz : D.OutsideShift M.K (finitePlacesIn S) x z) :
    D.outsideValue M.K (finitePlacesIn S) x = ((D.χ z)⁻¹ : ℂˣ).val := by
  have h : ∃ z, D.OutsideShift M.K (finitePlacesIn S) x z := ⟨z, hz⟩
  unfold outsideValue
  rw [dite_eq_left h, χ_eq_of_outsideShift M hM h.choose_spec hz]

/-- Translation by an outside unit preserves the admissible shifts, in both
directions. -/
theorem outsideShift_mul (M : D.ProductAt τ S) {g : AdelicGroupPoints F G}
    (hg : g ∈ M.outsideUnits) (x : AdelicGroupPoints F G) :
    D.OutsideShift M.K (finitePlacesIn S) (g * x) = D.OutsideShift M.K (finitePlacesIn S) x := by
  funext z
  apply propext
  unfold OutsideShift
  refine and_congr Iff.rfl (and_congr Iff.rfl
    (forall_congr' fun q => imp_congr_right fun hq => ?_))
  rw [mul_assoc, map_mul]
  constructor
  · intro h
    have h' := mul_mem (inv_mem (hg.2 q hq)) h
    rwa [inv_mul_cancel_left] at h'
  · exact mul_mem (hg.2 q hq)

/-- The outside value is invariant under the outside units. -/
theorem outsideValue_mul (M : D.ProductAt τ S) {g : AdelicGroupPoints F G}
    (hg : g ∈ M.outsideUnits) (x : AdelicGroupPoints F G) :
    D.outsideValue M.K (finitePlacesIn S) (g * x) = D.outsideValue M.K (finitePlacesIn S) x := by
  unfold outsideValue
  rw [outsideShift_mul M hg x]

/-- A test represented by a product is invariant under the outside units. -/
theorem represents_invariant (M : D.ProductAt τ S) {f : ∀ v : S, D.localTests τ v.val}
    {g : D.symmetric τ} (hg : M.Represents f g) : TestAction.Invariant M.outsideUnits g := by
  intro u hu x
  rw [hg.value]
  unfold tensor
  rw [outsideValue_mul M hu x]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [map_mul, (mem_awayKernel F G S u).mp hu.1 v.val v.property, one_mul]

end HeckeData.ProductAt

/-- The integrated action of the zero test is zero. -/
theorem TestAction.act_zero {H : Type} [Group H] [TopologicalSpace H] {M : HaarData H}
    {Q : Submodule ℂ (H → ℂ)} (R : TestAction.{z} M Q) : R.act 0 = 0 := by
  ext a
  rw [R.integrated]
  simp

variable {W : Type u} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : HeckeData F G}
  {A : FamilySystem.{u,i,r} D L a} {E : FamilySystem.PositiveExpansion.{u,i,r,k,z} A}

namespace FamilySystem.PositiveExpansion.Localization

variable {K : Localization.{u,i,r,j,p,w,t,y,k,z} E}

/-- Evaluating a local test through the cast of `productPoint`. -/
theorem eval_cast (X : K.Tests) (v : K.S) {c d : (K.system v).E} (h : c = d)
    (q : (K.system v).H d) :
    ((X v).val c).val (cast (congrArg (K.system v).H h.symm) q) = ((X v).val d).val q := by
  subst h
  rfl

/-- Every assembled family acts by zero on every inactive label. -/
theorem act_inactive (hT : HeckeTensorStatement.{z,t})
    (hb : OperatorTraceBasisStatement.{z,max t z}) (hb' : OperatorTraceBasisStatement.{t,t})
    (hl : OperatorTraceLinearityStatement.{z}) (T : K.TensorModel) {X : K.Tests} {Y : A.Fam}
    (h : K.assemble X Y) (l : E.I) (hla : l ∉ K.active) :
    (E.rep l).act (A.member (E.coord l) Y) = 0 := by
  have h' : K.B.Assembles (fun v e => K.target v e ((X v).val (K.loc v e))) Y := h
  by_cases hU : E.coord l ∈ K.U
  · have hinv := HeckeData.ProductAt.represents_invariant _ (h'.active ⟨E.coord l, hU⟩)
    exact ((hT hb hb' hl (E.rep l) _ _ hinv).2.1 (T.noFixed l hla hU)).1
  · rw [h'.inactive _ hU]
    exact TestAction.act_zero _

/-- On an active label the integrated character of an assembled family is the
product of the local characters. -/
theorem character_active (hT : HeckeTensorStatement.{z,t})
    (hb : OperatorTraceBasisStatement.{z,max t z}) (hb' : OperatorTraceBasisStatement.{t,t})
    (hl : OperatorTraceLinearityStatement.{z}) (T : K.TensorModel) {X : K.Tests} {Y : A.Fam}
    (h : K.assemble X Y) (l : K.active) :
    E.character l.val Y = K.character (K.label l) X := by
  have h' : K.B.Assembles (fun v e => K.target v e ((X v).val (K.loc v e))) Y := h
  have hrep := h'.active (K.activeDatum l)
  have hinv := HeckeData.ProductAt.represents_invariant _ hrep
  have key := ((hT hb hb' hl (E.rep l.val) _ _ hinv).2.2
    (fun v => (K.P v).rep (K.label l v)) _ (K.productPoint T.C l) (T.basis l)
    (∏ v, (T.C (K.activeDatum l)).scale v)
    (fun v => (X v).val ((K.P v).coord (K.label l v))) ?_).2.2
  · unfold FamilySystem.PositiveExpansion.character Localization.character
      LocalFamily.Expansion.character
    rw [key, T.normalized l, one_mul]
  · intro x
    have hv := congrFun hrep.value x
    refine hv.trans ?_
    unfold HeckeData.ProductAt.tensor
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [(T.C (K.activeDatum l)).pull]
    congr 1
    exact (eval_cast X v (K.coordinate l v) _).symm

end FamilySystem.PositiveExpansion.Localization

/-- Descent through central shifts, annihilation off the unramified support,
and factorization of the characters on assembled families. -/
theorem heckeRamified : HeckeRamifiedStatement.{u,i,r,k,z,j,p,w,t,y} := by
  intro hT hb hb' hl F _ _ G _ D
  refine ⟨fun M hM => ⟨fun x z hz => HeckeData.ProductAt.outsideValue_eq M hM x z hz,
    fun f g hg => HeckeData.ProductAt.represents_invariant M hg⟩, ?_⟩
  intro W _ _ L a A E K T
  refine ⟨fun X Y h l hla =>
      FamilySystem.PositiveExpansion.Localization.act_inactive hT hb hb' hl T h l hla,
    ⟨fun X Y h l =>
      FamilySystem.PositiveExpansion.Localization.character_active hT hb hb' hl T h l,
    fun X Y h l hla => ?_⟩⟩
  unfold FamilySystem.PositiveExpansion.character
  rw [FamilySystem.PositiveExpansion.Localization.act_inactive hT hb hb' hl T h l hla]
  exact (hl _).1

end Langlands.Stabilization.Global
