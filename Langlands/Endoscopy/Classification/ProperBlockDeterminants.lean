import Langlands.Endoscopy.Classification.ProperUnitCharacters
import Langlands.Endoscopy.Classification.TensorRange

/-! # Weil determinants of individual blocks and direct sums -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Parameter Parameter.LocalKind CoTempered _root_.Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u v w i g r o l
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {V : Type l} [Group V] [TopologicalSpace V]
    {ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)} {q : V →* B.C.U}

/-- At the Weil elements only, compare the determinants of individual blocks. -/
def WeilDeterminants (B : PacketTable.{u,v,w,i,g,r,o} K)
    (ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)) (q : V →* B.C.U) : Prop :=
  ∀ b z, B.C.det {b} (q z) = GeneralLinearGroup.det ((ρ b).val ((z,1),1))

/-- One-dimensional blocks detect catalogue units and include all finite-image
continuous Weil characters. -/
structure LineTests (B : PacketTable.{u,v,w,i,g,r,o} K)
    (ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)) : Prop where
  detect : ∀ x, (∀ b, B.C.dim b = 1 → B.C.det {b} x = 1) → x = 1
  cover : ∀ χ : V →ₜ* ℂˣ, (Set.range χ).Finite → ∃ b, B.C.dim b = 1 ∧
    ∀ z, GeneralLinearGroup.det ((ρ b).val ((z,1),1)) = χ z

theorem LineTests.characters (h : B.LineTests ρ) (hd : B.WeilDeterminants ρ q) :
    UnitChart.CharacterTests q where
  separate x hx := h.detect x fun b _ => hx (B.C.det {b}) (by
    change Continuous fun z => B.C.det {b} (q z)
    simp_rw [hd b]
    exact GeneralLinearGroup.continuous_det.comp (ρ b).property.1.2.1)
  descend χ hf := by
    obtain ⟨b,_,hb⟩ := h.cover χ hf
    exact ⟨B.C.det {b},MonoidHom.ext fun z => (hd b z).trans (hb z)⟩

theorem LineTests.unique (h : B.LineTests ρ) {q' : V →* B.C.U}
    (hd : B.WeilDeterminants ρ q) (hd' : B.WeilDeterminants ρ q') : q = q' := by
  apply MonoidHom.ext
  intro z
  apply div_eq_one.mp
  apply h.detect
  intro b _
  rw [map_div]
  exact div_eq_one.mpr ((hd b z).trans (hd' b z).symm)

private theorem det_weil {n : ℕ} (P : ARep nonarchimedean V n) (z : V) (d a : SL₂) :
    GeneralLinearGroup.det (P.val ((z,d),a)) = GeneralLinearGroup.det (P.val ((z,1),1)) := by
  have trivial (χ : SL₂ →* ℂˣ) (s : SL₂) : χ s = 1 := by
    have hs : s ∈ commutator SL₂ := by
      rw [Matrix.SL2.commutator_eq_top (a := (2 : ℂ)) (by norm_num) (by norm_num)]
      exact Subgroup.mem_top _
    exact Abelianization.commutator_subset_ker χ hs
  let χ := GeneralLinearGroup.det.comp P.val
  have ha : χ (1,a) = 1 := trivial (χ.comp (MonoidHom.inr _ _)) a
  have hd : χ ((1,d),1) = 1 := trivial (χ.comp ((MonoidHom.inl _ _).comp (MonoidHom.inr _ _))) d
  change χ ((z,d),a) = χ ((z,1),1)
  calc
    _ = χ (((z,1),1) * ((1,d),1) * (1,a)) := by simp
    _ = _ := by rw [map_mul,map_mul,ha,hd,mul_one,mul_one]

namespace OrdinaryCatalog
variable {B : PacketTable.{u,v,w,i,g,r,o} (W := W) none} (M : B.OrdinaryCatalog)

private theorem block (G : Index (Quadratic W)) (h : G.extension = none) (b : B.C.Block)
    (z : G.Weil) (d a : SL₂) :
    ((B.block G h b).val ((z,d),a)).val.det =
      (GeneralLinearGroup.det ((M.rep b).val ((ground G z,1),1)) : ℂ) := by
  obtain ⟨g,hg⟩ := Quotient.exact (M.table G h b)
  have he := congrArg GeneralLinearGroup.det (hg ((ground G z,d),a))
  rw [map_mul,map_mul,mul_comm _ (GeneralLinearGroup.det g)] at he
  have hd := (mul_left_cancel he).trans (det_weil (M.rep b) _ d a)
  cases G with
  | unitary => cases h
  | _ => exact congrArg Units.val hd

theorem ordinary_of_singletons (mul : ∀ L J, B.C.det (L + J) = B.C.det L * B.C.det J)
    {a : W →* B.C.U} (ha : Function.Surjective a) (hd : B.WeilDeterminants M.rep a) :
    B.OrdinaryDeterminants := by
  intro _
  refine ⟨a,ha,?_⟩
  intro G h L z d t
  induction L using Multiset.induction_on with
  | empty =>
    have h0 : B.C.det 0 = 1 := by
      apply MonoidHom.ext
      intro x
      have h := DFunLike.congr_fun (mul 0 0) x
      rw [zero_add,MonoidHom.mul_apply] at h
      exact mul_left_cancel (h.symm.trans (mul_one _).symm)
    simp [h0,blockDet]
  | cons b L ih =>
    rw [← Multiset.singleton_add, mul, MonoidHom.mul_apply, Units.val_mul, hd, ih,
      ← M.block G h b z d t]
    simp [blockDet]

theorem ordinary_iff : B.OrdinaryDeterminants ↔
    (∀ L J, B.C.det (L + J) = B.C.det L * B.C.det J) ∧
    ∃ a : W →* B.C.U, Function.Surjective a ∧ B.WeilDeterminants M.rep a := by
  refine ⟨fun hd => ?_,fun ⟨mul,a,ha,hs⟩ => M.ordinary_of_singletons mul ha hs⟩
  obtain ⟨a,ha,h⟩ := hd rfl
  let G : Index (Quadratic W) := .oddSO 0
  constructor
  · intro L J
    apply MonoidHom.ext
    intro x
    obtain ⟨z,rfl⟩ := ha x
    apply Units.ext
    change (B.C.det (L + J) (a (ground G z)) : ℂ) =
      (B.C.det L (a (ground G z)) : ℂ) * (B.C.det J (a (ground G z)) : ℂ)
    rw [h G rfl _ z 1 1,h G rfl _ z 1 1,h G rfl _ z 1 1]
    simp [blockDet]
  · refine ⟨a,ha,fun b z => Units.ext ?_⟩
    exact (h G rfl {b} z 1 1).trans (by simpa [blockDet, G, ground] using M.block G rfl b z 1 1)

end OrdinaryCatalog
end Langlands.Endoscopy.Classification.PacketTable
