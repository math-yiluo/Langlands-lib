import Langlands.Endoscopy.GenericIntertwining.UnitaryBlockDuality
import Langlands.Endoscopy.GenericIntertwining.PadicBlockDualityProof
import Langlands.Endoscopy.GenericIntertwining.InducedPairFactorsProof

/-! # Trace duality for opposite unitary blocks

The signed Asai blocks are paired by a twisted trace form; the induced mixed
blocks are handled by inducing the mixed duality of `padicBlockDuality`. -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ArthurNormalization Parameter ClassicalReflection Matrix
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open _root_.Langlands.LocalFactor.NonabelianSystem.DeligneHenniart
open scoped Classical

universe u v

open private Langlands.Endoscopy.GenericIntertwining.ArtinBlocks.dual_of_adjoint
  Langlands.Endoscopy.GenericIntertwining.ArtinBlocks.opposite_weight
  from Langlands.Endoscopy.GenericIntertwining.PadicBlockDualityProof

namespace AsaiDuality

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F) {m : ℕ}

private def changeTensor (C D : ComplexGL m) : Sq (Fin m) ≃ₗ[ℂ] Sq (Fin m) where
  toFun P := C.val * P * D.val.transpose
  invFun P := C.inv * P * D.inv.transpose
  left_inv P := by
    simp only [Matrix.mul_assoc,← transpose_mul,D.inv_val,transpose_one,Matrix.mul_one]
    rw [← Matrix.mul_assoc,C.inv_val,Matrix.one_mul]
  right_inv P := by
    simp only [Matrix.mul_assoc,← transpose_mul,D.val_inv,transpose_one,Matrix.mul_one]
    rw [← Matrix.mul_assoc,C.val_inv,Matrix.one_mul]
  map_add' P Q := by simp [Matrix.mul_add,Matrix.add_mul]
  map_smul' c P := by simp

private lemma trace_inside (A B C D q g P Q : Sq (Fin m))
    (hC : q * C = Bᵀ * q) (hD : g * D = Aᵀ * g) :
    trace ((A * P * Bᵀ) * (q * Q * gᵀ)) = trace (P * (q * (C * Q * Dᵀ) * gᵀ)) := by
  rw [← trace_move]
  have h := congrArg Matrix.transpose hD
  rw [transpose_mul,transpose_mul,transpose_transpose] at h
  simp only [Matrix.mul_assoc,h]
  rw [← Matrix.mul_assoc q C,hC]
  simp only [Matrix.mul_assoc]

private lemma trace_outside (A B C D q g P Q : Sq (Fin m)) (δ : ℂ)
    (hC : q * C = Aᵀ * g) (hD : g * D = Bᵀ * q) :
    trace ((A * (δ • Pᵀ) * Bᵀ) * (q * Q * gᵀ)) =
      trace (P * (q * (C * (δ • Qᵀ) * Dᵀ) * gᵀ)) := by
  rw [← trace_move, ← trace_transpose,transpose_mul,transpose_smul,transpose_transpose,
    trace_mul_comm]
  have h := congrArg Matrix.transpose hD
  rw [transpose_mul,transpose_mul,transpose_transpose] at h
  simp only [transpose_mul,transpose_transpose,Matrix.mul_assoc,h,Matrix.smul_mul,Matrix.mul_smul]
  rw [← Matrix.mul_assoc q C,hC]
  simp only [Matrix.mul_assoc]

private lemma asai_adjoint {Γ : Type*} [Group Γ] {H : Subgroup Γ} (hi : H.index = 2)
    (s : Γ) (hs : s ∉ H) (δ : ℂ) (X Z : H →* ComplexGL m) (g : ComplexGL m)
    (hg : ∀ a b : H, b.val = s⁻¹ * a.val * s → g.val * (Z a⁻¹).val = (X b).valᵀ * g.val)
    (u : H) (hu : u.val = s * s) (x : Γ) (P Q : Sq (Fin m)) :
    let q := (X u).invᵀ * g.val
    trace (Unitary.asai hi s hs δ X x P * (q * Q * g.valᵀ)) =
      trace (P * (q * Unitary.asai hi s hs δ Z x⁻¹ Q * g.valᵀ)) := by
  intro q
  have hc (a : H) : s⁻¹ * a.val * s ∈ H := by
    simp [Subgroup.mul_mem_iff_of_index_two hi,hs,a.property]
  have hq (a : H) : q * (Z a⁻¹).val = (X (⟨s⁻¹ * a.val * s,hc a⟩ * u⁻¹)).valᵀ * g.val := by
    dsimp [q]
    rw [Matrix.mul_assoc, hg a _ (show (⟨_,hc a⟩ : H).val = _ from rfl),map_mul,map_inv]
    simp only [Units.val_mul,transpose_mul,Matrix.mul_assoc]
  have hX (a : H) : (X a).valᵀ * q = (X (u⁻¹ * a)).valᵀ * g.val := by
    simp only [q,map_mul,map_inv,Units.val_mul,transpose_mul,Matrix.mul_assoc]
    rfl
  unfold Unitary.asai
  by_cases hx : x ∈ H
  · rw [dite_eq_left hx, dite_eq_left (H.inv_mem hx)]
    apply trace_inside
    · rw [show (⟨x⁻¹,H.inv_mem hx⟩ : H) = (⟨x,hx⟩ : H)⁻¹ from rfl, hq, hX]
      congr 4
      apply Subtype.ext
      simp only [Subgroup.coe_mul,Subgroup.coe_inv,hu]
      group
    · have hy : s*x*s⁻¹ ∈ H := by simp [Subgroup.mul_mem_iff_of_index_two hi,hs,hx]
      have e (h) : (⟨s*x⁻¹*s⁻¹,h⟩ : H) = (⟨s*x*s⁻¹,hy⟩ : H)⁻¹ := by
        apply Subtype.ext
        simp [mul_assoc]
      rw [e]
      apply hg
      simp [mul_assoc]
  · rw [dite_eq_right hx, dite_eq_right (mt H.inv_mem_iff.mp hx)]
    apply trace_outside
    · have hz : s*x ∈ H := by simp [Subgroup.mul_mem_iff_of_index_two hi,hs,hx]
      have e (h) : (⟨x⁻¹*s⁻¹,h⟩ : H) = (⟨s*x,hz⟩ : H)⁻¹ := by
        apply Subtype.ext
        simp
      rw [e,hq]
      congr 4
      apply Subtype.ext
      simp only [Subgroup.coe_mul,Subgroup.coe_inv,hu]
      group
    · have hy : x*s⁻¹ ∈ H := by simp [Subgroup.mul_mem_iff_of_index_two hi,hs,hx]
      have e (h) : (⟨s*x⁻¹,h⟩ : H) = (⟨x*s⁻¹,hy⟩ : H)⁻¹ := by
        apply Subtype.ext
        simp
      rw [e,hX]
      apply hg
      simp only [Subgroup.coe_mul,Subgroup.coe_inv,hu]
      group

open ClassicalReflection.Tower

private theorem asai_dual (hd : Module.finrank F.Carrier E.field = 2) (s : base F)
    (hs : s ∉ sub F E) (r : ℕ) (X Z : LRep .nonarchimedean (weilSubgroup F E) m)
    (hz : lClassOf Z = lClassOf (dualL ((⟨hd,s.val,hs⟩ : QuadraticWeilLift F E).conjugateL X))) :
    Nonempty (WeilDeligneRepresentation.Equiv
      (artinFactorPair.{u,v} F (baseExtension F) (asaiL r hd s hs X)).dual
      (artinFactorPair.{u,v} F (baseExtension F) (asaiL r hd s hs Z))) := by
  let S : QuadraticWeilLift F E := ⟨hd,s.val,hs⟩
  obtain ⟨g,hg⟩ : ∃ g : ComplexGL m, ∀ t, g * Z.val t = (dualL (S.conjugateL X)).val t * g :=
    Quotient.exact hz
  let t : base F × SL₂ := (s,1)
  let hi := (index_langlands F E).trans hd
  let u : langlands F E := ⟨t*t, by rw [← pow_two]; exact Subgroup.sq_mem_of_index_two hi t⟩
  let q := GeneralLinear.inverseTranspose m ℂ (X.val (project F E u)) * g
  let e := flatten m m
  apply Langlands.Endoscopy.GenericIntertwining.ArtinBlocks.dual_of_adjoint F (baseExtension F)
    (asaiL r hd s hs X) (asaiL r hd s hs Z)
    (e.symm.trans ((trDual (Fin m) (Fin m)).trans (e.symm.trans (changeTensor q g)).dualMap))
  intro x v w
  obtain ⟨P,rfl⟩ := (flatten m m).surjective v
  obtain ⟨Q,rfl⟩ := (flatten m m).surjective w
  rw [← asaiL_act,← asaiL_act]
  simp only [e,LinearEquiv.trans_apply,LinearEquiv.dualMap_apply,
    LinearEquiv.symm_apply_apply,trDual_apply]
  refine asai_adjoint hi t hs (-(Unitary.pinned r).ε) (X.val.comp (project F E))
    (Z.val.comp (project F E)) g ?_ u rfl x P Q
  intro a b hb
  have he : (S.conjugateL X).val (project F E a) = X.val (project F E b) := by
    change X.val (S.action (project F E a).1, (project F E a).2) = _
    congr 1
    apply Prod.ext
    · apply Subtype.ext
      rw [S.action_val]
      change s.val⁻¹ * a.val.1.val * s.val = b.val.1.val
      rw [hb]
      rfl
    · change a.val.2 = b.val.2
      simp [hb,t]
  have he' : g.val * (Z.val (project F E a)⁻¹).val =
      ((S.conjugateL X).val (project F E a)⁻¹).invᵀ * g.val :=
    congrArg Units.val (hg (project F E a)⁻¹)
  rw [map_inv (S.conjugateL X).val,he] at he'
  rw [MonoidHom.comp_apply, map_inv (project F E)]
  exact he'

open WeilDeligneRepresentation in
private theorem induced_dual (A B : Pair.{u,v} F E) (e : WeilDeligneRepresentation.Equiv A.dual B) :
    Nonempty (WeilDeligneRepresentation.Equiv (inducedPair F (baseExtension F) E bot_le A).dual
      (inducedPair F (baseExtension F) E bot_le B)) := by
  let φ := (nestedWeilEquiv F (baseExtension F) E bot_le).toMonoidHom
  let ν := (normCharacter F (baseExtension F)).toMonoidHom
  exact ⟨(PairInduction.dualInduction (ν := ν) (sub F E) (WeilDeligneRepresentation.restrict φ A)).symm.trans
    (induceEquiv (ν := ν) (sub F E) (restrictEquiv φ e))⟩

end AsaiDuality

open AsaiDuality

theorem unitaryBlockDuality : UnitaryBlockDualityStatement.{u,v} := by
  intro p _ F D hd s hs S
  refine ⟨fun r _ => asai_dual F D hd s hs r, ?_⟩
  intro r n L X pair hpair χ hχ χ' hχ' hn hr hz
  have h := hpair χ hχ χ' hχ' hn hr
  have h' := hpair χ' hχ' χ hχ (sub_ne_zero.mpr (sub_ne_zero.mp hn).symm)
    (Langlands.Endoscopy.GenericIntertwining.ArtinBlocks.opposite_weight hr)
  rw [neg_sub]
  by_cases e : χ' = -χ
  · obtain ⟨Z, he, hZ⟩ := hz e
    obtain ⟨f⟩ := h.2 e
    obtain ⟨g⟩ := h'.2 (by rw [e, neg_neg])
    obtain ⟨d⟩ := asai_dual.{u,v} F D hd s hs r _ _ hZ
    rw [he] at g
    exact ⟨(WeilDeligneRepresentation.dualEquiv f).symm.trans (d.trans g.symm)⟩
  · obtain ⟨f⟩ := h.1 e
    obtain ⟨g⟩ := h'.1 (fun he => e (by rw [he, neg_neg]))
    obtain ⟨e⟩ := (padicBlockDuality.{u,v} F).1 D (X χ).2 (X χ').2
    obtain ⟨d⟩ := induced_dual F D _ _ e
    exact ⟨(WeilDeligneRepresentation.dualEquiv f).symm.trans (d.trans g.symm)⟩

end Langlands.Endoscopy.GenericIntertwining
