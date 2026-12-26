import Langlands.Endoscopy.GenericIntertwining.UnitaryMixedDiagonal
import Langlands.Endoscopy.GenericIntertwining.UnitaryInductionDiagonalProof
import Langlands.Endoscopy.GenericIntertwining.UnitaryAsaiDiagonalProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalBlockDiagonalsProof

/-! # The two cosets of the mixed Artin factor -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned Parameter ArtinBlocks
open ClassicalReflection.Tower
open ClassicalReflection (factorCoords factorCoords_weil mixedL)
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open _root_.Langlands.LocalFactor.NonabelianSystem.DeligneHenniart
open _root_.Matrix
open scoped Classical

universe u v
namespace UnitaryBlocks.Mixed

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {D : Extension F} {ι κ : Type}

private lemma mixed_matrix {m n : ℕ} (X : LRep .nonarchimedean (weilSubgroup F D) m)
    (Y : LRep .nonarchimedean (weilSubgroup F D) n) (z : weilSubgroup F D)
    {a : ι → ℂ} {b : κ → ℂ} (ha : IndexedDiagonal (X.val (z,1)) a)
    (hb : IndexedDiagonal (Y.val (z,1)) b) :
    IndexedDiagonal ((mixedL X Y).val (z,1)) (fun i : ι × κ => a i.1 * (b i.2)⁻¹) := by
  obtain ⟨f,C,U,hC,hU,hu⟩ := ha
  obtain ⟨g,E,V,hE,hV,hv⟩ := hb
  obtain ⟨l,K,T,hK,hT,hd⟩ := (classicalBlockDiagonals (z,1) X C U hC hU).2.1 Y E V hE hV
  refine ⟨l.trans (Equiv.prodCongr f g),K,T,hK,hT,?_⟩
  intro i
  simp only [hd,hu,hv,Equiv.trans_apply,Equiv.prodCongr_apply]
  rfl

private lemma artin {n : ℕ} (φ : LRep .nonarchimedean (weilSubgroup F D) n) (z : weilSubgroup F D)
    (hn : (geometricNorm F D).diagonal z⁻¹ = 1) {a : ι → ℂ}
    (ha : IndexedDiagonal (φ.val (z⁻¹,1)) a) :
    TriangularCoordinates ((artinFactorPair.{u,v} F D φ).representation z) a := by
  obtain ⟨f,C,U,hC,hU,hu⟩ := ha
  let eC := (GeneralLinearGroup.toLin C).toLinearEquiv
  let J := factorCoords.{u,v} φ eC
  let b := Pi.basisFun ℂ (Fin n)
  let r := J.trans (b.dualBasis.equivFun.trans (LinearEquiv.funCongrLeft ℂ ℂ f.symm))
  have he (x : artinFactorPair.{u,v} F D φ) (i : Fin n) : r x (f i) = J x (b i) := by
    change b.dualBasis.repr (J x) (f.symm (f i)) = _
    rw [Equiv.symm_apply_apply,Module.Basis.dualBasis_repr]
  refine ⟨fun i => -((f.symm i).val : ℤ),r,?_⟩
  intro x i hx
  obtain ⟨i,rfl⟩ := f.surjective i
  have hY : eC (U.val *ᵥ b i) = (φ.val (z⁻¹,(geometricNorm F D).diagonal z⁻¹)).val *ᵥ eC (b i) := by
    rw [hn,hC]
    change C.val *ᵥ (U.val *ᵥ b i) = (C * U * C⁻¹).val *ᵥ (C.val *ᵥ b i)
    rw [mulVec_mulVec,mulVec_mulVec,← Units.val_mul,← Units.val_mul,inv_mul_cancel_right]
  have hr (j : Fin n) : b.repr (U.val *ᵥ b i) j = U.val j i := by simp [b]
  rw [he,he]
  unfold J
  rw [factorCoords_weil φ eC z _ _ _ hY,← b.sum_repr (U.val *ᵥ b i),map_sum,Fintype.sum_eq_single i]
  · rw [map_smul,smul_eq_mul,hr,hu]
  · intro j hji
    rw [map_smul,smul_eq_mul,hr]
    rcases lt_or_gt_of_ne hji with h | h
    · have hj := hx (f j) (by simp only [Equiv.symm_apply_apply]; omega)
      rw [he] at hj
      exact mul_eq_zero_of_right _ hj
    · rw [hU h,zero_mul]

private lemma tags {n : ℕ} {L : Levi .linear n} {β : Weight n}
    (f : Bool × (ι × κ) ≃ ↥(lines L β))
    (h : ∀ a i j, (f (!a,i,j)).val = L.galois.act (f (a,i,j)).val) :
    DiagramSigns L β (fun z => (f.symm z).1) := by
  let σ (z : ↥(lines L β)) := f (!(f.symm z).1,(f.symm z).2)
  have hs (a i j) : σ (f (a,i,j)) = f (!a,i,j) := by simp [σ]
  refine ⟨σ,?_,?_,?_,?_⟩
  · intro z
    obtain ⟨⟨a,i,j⟩,rfl⟩ := f.surjective z
    simp [σ]
  · intro z
    obtain ⟨⟨a,i,j⟩,rfl⟩ := f.surjective z
    rw [hs,h]
  · intro z _
    simp [σ]
  · intro z hz
    obtain ⟨⟨a,i,j⟩,rfl⟩ := f.surjective z
    rw [hs] at hz
    cases a <;> simp at hz

private lemma transfer {P Q : Pair.{u,v} F (baseExtension F)} (w : base F)
    (he : WeilDeligneRepresentation.Equiv P Q) {d : ι → ℂ}
    (h : TriangularCoordinates (Q.representation w) d) :
    TriangularCoordinates (P.representation w) d := by
  obtain ⟨k,r,hr⟩ := h
  let g := he.representationEquiv.toLinearEquiv
  have hg (x : P) : g (P.representation w x) = Q.representation w (g x) :=
    LinearMap.congr_fun (he.representationEquiv.isIntertwining' w) x
  refine ⟨k,g.trans r,?_⟩
  intro x i hx
  rw [LinearEquiv.trans_apply,hg]
  exact hr _ _ hx

end UnitaryBlocks.Mixed
open UnitaryBlocks UnitaryBlocks.Mixed

set_option maxHeartbeats 1300000 in
theorem unitaryMixedDiagonal : UnitaryMixedDiagonalStatement.{u,v} := by
  intro p hp F D hd s hs e w hw η hη hk b n c X t ht χ hχ χ' hχ' β hlabels P he
  obtain ⟨f,hf,hg,hσ⟩ := hlabels
  let L := Unitary.level b c
  let I := ↥(fiber L χ)
  let J := ↥(fiber L χ')
  let M := mixedL (X χ).2 (X χ').2
  let Q := artinFactorPair.{u,v} F D M
  let V := FiniteRepresentation.restrict (nestedWeilEquiv F (baseExtension F) D bot_le).toMonoidHom
    Q.toFiniteRepresentation
  let mark := fun z => (f.symm z).1
  let d := fun z : ↥(lines L β) => ((t z.val).toMul : ℂ) * (SignedOrbit.character η (mark z) w : ℂ)
  obtain ⟨he⟩ := he
  refine ⟨mark,tags f hσ,(unitaryInductionDiagonal.{u,max u v}).1 _ _ d f (transfer w he ?_)⟩
  change TriangularCoordinates ((FiniteRepresentation.induce (sub F D) V).representation w)
    (fun i => d (f i))
  have hi := (index_sub F D).trans hd
  have hn := ((padicArtinWeights.{u,v,0} F e).2 (baseExtension F) w hw).1
  have act (z : base F) (hz : z ∈ sub F D) (hz' : z⁻¹ ∈ sub F D)
      (hnz : (geometricNorm F (baseExtension F)).diagonal z⁻¹ = 1)
      (u : Fin (SplitBC.size b n) → ℂ) (hu : StandardDiagonals F D L X (inside F D z⁻¹ hz') u) :
      TriangularCoordinates (V.representation ⟨z,hz⟩)
        (fun a : I × J => u a.1.val * (u a.2.val)⁻¹) := by
    exact artin.{u,v} M (inside F D z hz) hnz
      (mixed_matrix (X χ).2 (X χ').2 (inside F D z⁻¹ hz') (hu χ hχ) (hu χ' hχ'))
  let a : I × J → ℂˣ := fun i => (t (axis i.1.val - axis i.2.val)).toMul
  let a' : I × J → ℂˣ := fun i => (t (axis i.2.val.rev - axis i.1.val.rev)).toMul
  have hcase := (unitaryInductionDiagonal.{u,max u v}).2 (sub F D) hi V w (ι := I × J)
  by_cases hx : w⁻¹ ∈ sub F D
  · have hw' := (sub F D).inv_mem_iff.mp hx
    have hc : s * w * s⁻¹ ∈ sub F D := by simp [Subgroup.mul_mem_iff_of_index_two hi,hw',hs]
    have hc' : s * w⁻¹ * s⁻¹ ∈ sub F D := by simp [Subgroup.mul_mem_iff_of_index_two hi,hx,hs]
    have hp : (s * w * s⁻¹)⁻¹ = s * w⁻¹ * s⁻¹ := by group
    obtain ⟨ha,hb⟩ := ht.1 hx hc'
    have h₁ : TriangularCoordinates (V.representation ⟨w,hw'⟩) (fun i => (a i : ℂ)) := by
      simpa only [a,sub_eq_add_neg,map_add,map_neg,toMul_add,toMul_neg,Units.val_mul,Units.val_inv_eq_inv_val] using act w hw' hx hn _ ha
    have h₂ : TriangularCoordinates (V.representation ⟨s * w * s⁻¹,hc⟩) (fun i => (a' i : ℂ)) := by
      have hzn : (geometricNorm F (baseExtension F)).diagonal (s * w * s⁻¹)⁻¹ = 1 := by
        rw [hp,map_mul,map_mul,hn,map_inv,mul_one,mul_inv_cancel]
      have hbc : StandardDiagonals F D L X (inside F D _ ((sub F D).inv_mem hc))
          (fun j => ((t (-axis j.rev)).toMul : ℂ)) := by
        rw [show inside F D _ ((sub F D).inv_mem hc) = inside F D _ hc' by exact Subtype.ext (congrArg (fun z : base F => z.val) hp)]
        exact hb
      have h' := act _ hc _ hzn _ hbc
      convert h' using 1
      funext i
      simp only [a',sub_eq_add_neg,map_add,map_neg,toMul_add,toMul_neg,Units.val_mul,
        Units.val_inv_eq_inv_val,inv_inv,mul_comm]
    have hd' : (fun i => d (f i)) = (fun i : Bool × (I × J) => if i.1 then (a' i.2 : ℂ) else (a i.2 : ℂ)) := by
      funext i
      rcases i with ⟨_|_,j,k⟩ <;> simp [d,mark,hf,hg,a,a',SignedOrbit.character,(hk w).mpr hw']
    rw [hd']
    exact hcase.1 s hs hw' hc _ _ h₁ h₂
  · have hw' : w ∉ sub F D := fun h => hx ((sub F D).inv_mem h)
    have h₂ : w ^ 2 ∈ sub F D := by simp [pow_two,Subgroup.mul_mem_iff_of_index_two hi]
    have hx₂ : (w⁻¹)^2 ∈ sub F D := by simp [pow_two,Subgroup.mul_mem_iff_of_index_two hi]
    obtain ⟨hr,ha⟩ := ht.2 hx
    have hzn : (geometricNorm F (baseExtension F)).diagonal (w ^ 2)⁻¹ = 1 := by
      rw [← inv_pow,map_pow,hn,one_pow]
    have hbc : StandardDiagonals F D L X (inside F D _ ((sub F D).inv_mem h₂))
        (fun j => ((t (axis j - axis j.rev)).toMul : ℂ)) := by
      rw [show inside F D _ ((sub F D).inv_mem h₂) = inside F D _ hx₂ by
        exact Subtype.ext (congrArg (fun z : base F => z.val) (inv_pow w 2).symm)]
      exact ha hx₂
    have hsq : TriangularCoordinates (V.representation ⟨w^2,h₂⟩) (fun i => (a i : ℂ) ^ 2) := by
      have h' := act _ h₂ _ hzn _ hbc
      convert h' using 1
      funext i
      simp only [a,sub_eq_add_neg,map_add,map_neg,hr,neg_neg,toMul_add,toMul_neg,Units.val_mul,
        Units.val_inv_eq_inv_val,pow_two,_root_.mul_inv_rev]
      ring
    have hd' : (fun i => d (f i)) = (fun i : Bool × (I × J) => if i.1 then -(a i.2 : ℂ) else (a i.2 : ℂ)) := by
      funext i
      rcases i with ⟨_|_,j,k⟩
      · simp [d,mark,hf,a,SignedOrbit.character]
      · simp [d,mark,hg,a,SignedOrbit.character,outside_sign hη hk hx,map_sub,hr]
        rw [mul_comm,div_eq_mul_inv]
    rw [hd']
    exact hcase.2 hw' h₂ a hsq

end Langlands.Endoscopy.GenericIntertwining
