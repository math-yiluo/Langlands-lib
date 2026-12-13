import Langlands.BaseChange.Unitary.SimilitudeLeviLeadingOrbital
import Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.RegularCommutant

/-! # Product coordinates on the regular reference centralizer -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

open Langlands.GeneralLinear Langlands.TraceFormula Langlands.QuotientIntegration

namespace Langlands.BaseChange.Unitary

section Product

variable {ι : Type*} {L H : ι → Type*} [∀ i, Group (L i)] [∀ i, Group (H i)]
    [∀ i, TopologicalSpace (L i)] [∀ i, TopologicalSpace (H i)]
    {M J : Type*} [Group M] [Group J] [TopologicalSpace M] [TopologicalSpace J]
    (D : M ≃ₜ* (∀ i, H i) × J) (e : ∀ i, H i ≃ₜ* L i) (x : M) (S : Subgroup J)
    (hS : ∀ b : J, b ∈ S ↔ b * (D x).2 = (D x).2 * b)

private def fieldProductChart : (∀ i, L i) × J ≃ₜ* M :=
  ContinuousMulEquiv.trans
    { toMulEquiv := (MulEquiv.piCongrRight (fun i => (e i).symm.toMulEquiv)).prodCongr
        (MulEquiv.refl J)
      continuous_toFun := (continuous_pi (fun i => (e i).symm.continuous.comp
        ((continuous_apply i).comp continuous_fst))).prodMk continuous_snd
      continuous_invFun := (continuous_pi (fun i => (e i).continuous.comp
        ((continuous_apply i).comp continuous_fst))).prodMk continuous_snd }
    D.symm

local notation "A" => fun i => twistedCentralizer (MonoidHom.id _) (e i ((D x).1 i))

include hS in
private theorem fieldProductChart_mem (p : (∀ i, L i) × J) :
    fieldProductChart D e p ∈ Subgroup.centralizer {x} ↔
      p ∈ (Subgroup.pi Set.univ (A)).prod S := by
  rw [Subgroup.mem_centralizer_singleton_iff, ← D.injective.eq_iff, map_mul, map_mul]
  change D (D.symm ((fun i => (e i).symm (p.1 i)), p.2)) * D x =
    D x * D (D.symm ((fun i => (e i).symm (p.1 i)), p.2)) ↔ _
  rw [ContinuousMulEquiv.apply_symm_apply, Prod.ext_iff, Subgroup.mem_prod, hS]
  apply and_congr_left'
  rw [funext_iff, Subgroup.mem_pi]
  apply forall_congr'
  intro i
  simp only [Set.mem_univ, true_implies, twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff]
  change (e i).symm (p.1 i) * (D x).1 i = (D x).1 i * (e i).symm (p.1 i) ↔ _
  rw [← (e i).injective.eq_iff, map_mul, map_mul, ContinuousMulEquiv.apply_symm_apply]

/-- Centralizer coordinates with the linear factors expressed in field charts. -/
def productCentralizerEquiv (h : ∀ b : J, b ∈ S ↔ b * (D x).2 = (D x).2 * b) :
    (∀ i, ↥((A) i)) × S ≃ₜ* Subgroup.centralizer {x} :=
  let p := piSubgroupHomeomorph (A)
  let f : (∀ i, ↥((A) i)) × S ≃ₜ* (Subgroup.pi Set.univ (A)) × S :=
    { toMulEquiv := p.symm.toMulEquiv.prodCongr (MulEquiv.refl S)
      continuous_toFun := (p.symm.continuous.comp continuous_fst).prodMk continuous_snd
      continuous_invFun := (p.continuous.comp continuous_fst).prodMk continuous_snd }
  (f.trans (prodSubgroupHomeomorph _ S).symm).trans
    (subgroupContinuousMulEquiv (fieldProductChart D e) _ _ (fieldProductChart_mem D e x S h))

theorem productCentralizerEquiv_val (a : ∀ i, ↥((A) i)) (b : S) :
    (productCentralizerEquiv D e x S hS (a, b)).val =
      D.symm ((fun i => (e i).symm (a i).val), b.val) := rfl

end Product

namespace SimilitudeModel

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [IsTopologicalRing F]
    {n : ℕ} (C : SimilitudeModel F n) (P : StandardLeviShape C.unitary)
    (x : C.standardLevi P)

/-- For an ambient regular element, inclusion of the Levi identifies its
ordinary centralizer with the full reference centralizer. -/
def leviReferenceInclusion (h : C.IsRegularSemisimple x.val) :
    Subgroup.centralizer {x} ≃ₜ* C.centralizer x.val where
  toFun t := ⟨t.val.val, Subgroup.mem_centralizer_singleton_iff.mpr
    (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp t.property))⟩
  invFun t := ⟨⟨t.val, C.mem_standardLevi_of_commute P x.property h
      (Subgroup.mem_centralizer_singleton_iff.mp t.property)⟩,
    Subgroup.mem_centralizer_singleton_iff.mpr
      (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp t.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

open SimilitudeModel

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ}
    (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)
    (hE : IsField E.base.M) (w : E.base.unitary.W) (B : BlockShape n)
    (P : StandardLeviShape E.base.unitary) (hP : ∀ v, P.blocks v = B)
    (hB : B.reverse = B) (m : E.base.standardLevi P) (hm : E.base.IsRegularSemisimple m.val)

local notation "f" => fun j : LeadingBlock B => E.linearBlockBaseEquiv hE w (B.size j.val)

section Middle
variable (i : MiddleBlock B)
local notation "D" => E.base.leviProductEquivMiddle B P hP hB i
local notation "J" => (E.antidiagonalRank (B.size i.val)).base

/-- The regular reference centralizer in the presence of a middle block. -/
def middleReferenceEquiv (h : E.base.IsRegularSemisimple m.val) :
    E.LeadingReference hE w B ((D) m).1 × (J).centralizer ((D) m).2 ≃ₜ*
      E.base.centralizer m.val :=
  (productCentralizerEquiv D (f) m ((J).centralizer ((D) m).2)
    (fun _ => Subgroup.mem_centralizer_singleton_iff)).trans
      (E.base.leviReferenceInclusion P m h)

theorem middleReferenceEquiv_val (a : E.LeadingReference hE w B ((D) m).1)
    (b : (J).centralizer ((D) m).2) :
    (E.middleReferenceEquiv hE w B P hP hB m i hm (a,b)).val =
      ((D).symm ((fun j => ((f) j).symm (a j).val), b.val)).val := rfl

end Middle

section Multiplier
variable (hi : IsEmpty (MiddleBlock B))
local notation "D" => E.base.leviProductEquivMultiplier B P hP hB hi

/-- Without a middle block the last reference group is the full multiplier group. -/
def multiplierReferenceEquiv (h : E.base.IsRegularSemisimple m.val) :
    E.LeadingReference hE w B ((D) m).1 × Fˣ ≃ₜ* E.base.centralizer m.val :=
  let t : E.LeadingReference hE w B ((D) m).1 × Fˣ ≃ₜ*
      E.LeadingReference hE w B ((D) m).1 × (⊤ : Subgroup Fˣ) :=
    { toMulEquiv := (MulEquiv.refl _).prodCongr Subgroup.topEquiv.symm
      continuous_toFun := continuous_fst.prodMk (continuous_snd.subtype_mk _)
      continuous_invFun := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd) }
  (t.trans (productCentralizerEquiv D (f) m ⊤
    (fun b => iff_of_true (Subgroup.mem_top b) (mul_comm _ _)))).trans
      (E.base.leviReferenceInclusion P m h)

theorem multiplierReferenceEquiv_val (a : E.LeadingReference hE w B ((D) m).1) (b : Fˣ) :
    (E.multiplierReferenceEquiv hE w B P hP hB m hi hm (a,b)).val =
      ((D).symm ((fun j => ((f) j).symm (a j).val), b)).val := rfl

end Multiplier
end UnramifiedSimilitudeDatum
end Langlands.BaseChange.Unitary
