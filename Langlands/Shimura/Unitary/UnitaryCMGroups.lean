import Langlands.Shimura.Unitary.UnitaryCMCoefficients

/-! # Regrouping the linear and unitary groups by real-subfield place -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

open NumberField Topology
open Langlands.BaseChange.Unitary Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzUnramified
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.UnitaryFundamentalLemma

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n p : ℕ} [Fact p.Prime] {D : CentralSimpleUnitaryData E K A n}
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
  (hp : IsUnramifiedAt (rationalPrimePlace p) K)

local notation "V" => FinitePlacesAbove E (rationalPrimePlace p)
local notation "T" => FinitePlacesAbove K (rationalPrimePlace p)
local notation "U" => chartUnitaryDatum c hp
local notation "Fibre" => fun v : V => cmFibre v c hp

private def regroup {I : Type} {J : I → Type} {L : Type} (e : (Σ i, J i) ≃ L)
    (B : L → Type) [∀ l, TopologicalSpace (B l)] :
    (∀ l, B l) ≃ₜ (∀ i j, B (e ⟨i,j⟩)) :=
  (Homeomorph.piCongrLeft (Y := B) e).symm.trans
    { toFun := fun x i j => x ⟨i,j⟩
      invFun := fun y z => y z.1 z.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_pi fun i => continuous_pi fun j => continuous_apply (Sigma.mk i j)
      continuous_invFun := continuous_pi fun z => (continuous_apply z.2).comp (continuous_apply z.1) }

/-- The linear group of the full chart as a product of the linear groups in the fibres. -/
def cmSplitH : (U).H ≃ₜ* (∀ v, (Fibre v).H) := by
  let e : (U).R ≃ₜ (∀ v, (Fibre v).R) :=
    regroup (cmLabel (E := E) (K := K) (p := p)) (fun w : T => Matrix (Fin n) (Fin n)
      (w.1.adicCompletion K))
  exact (Units.mapContinuousMulEquiv (ContinuousMulEquiv.mk' e (fun _ _ => funext fun _ => funext fun _ => rfl))).trans
    ContinuousMulEquiv.piUnits

theorem cmSplitH_twist (x : (U).H) (v : V) :
    cmSplitH c hp ((U).twist x) v = (Fibre v).twist (cmSplitH c hp x v) := by
  apply Units.ext
  funext w
  rfl

theorem cmSplitH_norm (x : (U).H) (v : V) :
    cmSplitH c hp ((U).norm x) v = (Fibre v).norm (cmSplitH c hp x v) := by
  change cmSplitH c hp (x * (U).twist x) v = _
  rw [map_mul, Pi.mul_apply, cmSplitH_twist]
  rfl

theorem cmSplitH_mem (x : (U).H) :
    x ∈ (U).KH.subgroup ↔ ∀ v, cmSplitH c hp x v ∈ (Fibre v).KH.subgroup := by
  constructor
  · intro h v
    exact ⟨fun w => h.1 (cmLabel ⟨v,w⟩), fun w => h.2 (cmLabel ⟨v,w⟩)⟩
  · intro h
    constructor
    · intro w
      obtain ⟨⟨v,z⟩, rfl⟩ := (cmLabel (E := E)).surjective w
      exact (h v).1 z
    · intro w
      obtain ⟨⟨v,z⟩, rfl⟩ := (cmLabel (E := E)).surjective w
      exact (h v).2 z

theorem cmSplitH_regular (x : (U).H) :
    (U).IsRegularSemisimple x ↔ ∀ v, (Fibre v).IsRegularSemisimple (cmSplitH c hp x v) := by
  refine ⟨fun h v w => h (cmLabel ⟨v,w⟩), fun h w => ?_⟩
  obtain ⟨⟨v,z⟩, rfl⟩ := (cmLabel (E := E)).surjective w
  exact h v z

theorem cmSplitH_conj (x y : (U).H) :
    (∃ h : (U).H, MulAut.conj h x = y) ↔
    ∀ v, ∃ h : (Fibre v).H, MulAut.conj h (cmSplitH c hp x v) = cmSplitH c hp y v := by
  have he (h : (U).H) : MulAut.conj h x = y ↔
      ∀ v, MulAut.conj (cmSplitH c hp h v) (cmSplitH c hp x v) = cmSplitH c hp y v := by
    rw [← (cmSplitH c hp).injective.eq_iff, MulAut.conj_apply, map_mul, map_mul, map_inv]
    exact funext_iff
  constructor
  · rintro ⟨h,hh⟩ v
    exact ⟨_, (he h).mp hh v⟩
  · intro h
    choose g hg using h
    refine ⟨(cmSplitH c hp).symm g, (he _).mpr ?_⟩
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact hg

/-- Restrict regrouping to the fixed group of the twist. -/
def cmSplitG : (U).G ≃ₜ* (∀ v, (Fibre v).G) where
  toFun x v := ⟨cmSplitH c hp x.val v, (Fibre v).mem_G_iff _ |>.mpr (by
    rw [← cmSplitH_twist, ((U).mem_G_iff _).mp x.property])⟩
  invFun y := ⟨(cmSplitH c hp).symm (fun v => (y v).val), ((U).mem_G_iff _).mpr (by
    apply (cmSplitH c hp).injective
    funext v
    rw [cmSplitH_twist, ContinuousMulEquiv.apply_symm_apply]
    exact ((Fibre v).mem_G_iff _).mp (y v).property)⟩
  left_inv x := Subtype.ext ((cmSplitH c hp).symm_apply_apply x.val)
  right_inv y := funext fun v => Subtype.ext (congrFun
    ((cmSplitH c hp).apply_symm_apply (fun z => (y z).val)) v)
  map_mul' x y := funext fun v => Subtype.ext (congrFun (map_mul (cmSplitH c hp) x.val y.val) v)
  continuous_toFun := continuous_pi fun v => ((continuous_apply v).comp
    ((cmSplitH c hp).continuous.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := ((cmSplitH c hp).symm.continuous.comp
    (continuous_pi fun v => continuous_subtype_val.comp (continuous_apply v))).subtype_mk _

end Langlands.Shimura.UnitaryFundamentalLemma
