import Langlands.Endoscopy.Classification.ProperTwistRows
import Langlands.Endoscopy.Classification.TensorCatalog
import Langlands.Endoscopy.CoTempered.SegmentBlocks
import Langlands.Weil.Representation.IrreducibleCharacter

/-! # Weil twists from tensor coordinates of Arthur blocks -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Parameter Parameter.LocalKind CoTempered CoTempered.PacketCoordinates Matrix
open Langlands.Weil.Local Langlands.Correspondence Langlands.Weil.FiniteIndexRestrictionSemisimplicity
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
universe u v w i g r o f
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{f} p}

namespace WeilRow
variable {n m : ℕ} {R : WeilRow F n} {S : WeilRow F m}

theorem twistBy_of_trace (e : ReciprocityCandidate F) (χ : QuasiCharacter F)
    (hs : n = m) (hl : R.m = S.m)
    (ht : ∀ w, trace (S.ρ w).val = (LocalFactor.RankOne.weilCharacter F e χ w : ℂ) *
      trace (R.ρ w).val) : R.TwistBy S e χ := by
  have hd : R.d + 1 = S.d + 1 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos R.m)
    rw [R.size,hl,S.size,hs]
  refine ⟨Nat.succ.inj hd,hl,?_⟩
  let ξ := LocalFactor.RankOne.weilCharacter F e χ
  let A := FiniteRepresentation.twist ξ.toMonoidHom (matrixObject R.ρ)
  change FiniteRepresentation.classOf A = FiniteRepresentation.classOf (matrixObject S.ρ)
  apply (FiniteRepresentation.classOf_eq_iff _ _).mpr
  apply FiniteRepresentation.irreducibleCharacterComparison
  · exact (Langlands.Weil.OperationClosure.irreducible_twist_iff _ _).mpr R.simple
  · change Module.finrank ℂ (Fin (R.d+1) → ℂ) = Module.finrank ℂ (Fin (S.d+1) → ℂ)
    rw [hd]
  · funext w
    change LinearMap.trace ℂ _ ((ξ w : ℂ) • toLin' (R.ρ w).val) =
      LinearMap.trace ℂ _ (toLin' (S.ρ w).val)
    rw [map_smul,smul_eq_mul,trace_toLin'_eq,trace_toLin'_eq,ht]

end WeilRow

namespace PacketTable.TensorCatalog
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K}
    {σ : ∀ b, ARep nonarchimedean (localWeilGroup F) (B.C.dim b)}
    (M : B.TensorCatalog σ)


theorem slTrace_one (n : ℕ+) : slTrace n 1 = (n.val : ℂ) := by
  change trace (Matrix.of (GlobalGL.arthurEntry n 1)) = _
  rw [GlobalGL.arthurEntry_one_eq,trace_one,Fintype.card_fin]

theorem deligne_twist (A : PacketCoordinates B) (tw : B.CommonTwist σ) (η)
    (hη : B.C.character η) (hs : ∀ z, η (B.C.conjugate z) = (η z)⁻¹) (b : B.C.Block) :
    ((M.shape (B.C.twist η b)).2.1 : ℕ) = ((M.shape b).2.1 : ℕ) := by
  let X := M.toBlockModels.interchange tw M.exchange M.exchangesAt
    ((starCatalog A M.toBlockModels M.compatible).2 A.base)
  have he : B.C.twist η (M.exchange b) = M.exchange (B.C.twist η b) := X.twist η hη hs b
  have ha := B.twist_arthur η hη (M.exchange b)
  rw [he,M.adim,M.adim,M.shape_exchange,M.shape_exchange] at ha
  exact ha

/-- Read the Deligne length and the Weil character in the positive-rank row. -/
private theorem positive_coordinates
    (mk : ∀ {n d m : ℕ}, 0 < d → 0 < m → n = d * m →
      ∀ τ : localWeilGroup F →* ComplexGL d, Continuous τ →
      (matrixObject τ).IsIrreducible → BoundedOnWeil τ → WeilRow F n)
    (h : ∀ {n d m : ℕ} (hd : 0 < d+1) (hm : 0 < m+1) (hn : n = (d+1)*(m+1))
      (τ : localWeilGroup F →* ComplexGL (d+1)) (hc hi hb),
      (mk hd hm hn τ hc hi hb).m + 1 = m+1 ∧
      ∀ w, trace ((mk hd hm hn τ hc hi hb).ρ w).val = trace (τ w).val)
    {n d m : ℕ} (hd : 0 < d) (hm : 0 < m) (hn : n = d*m)
    (τ : localWeilGroup F →* ComplexGL d) (hc hi hb) :
    (mk hd hm hn τ hc hi hb).m + 1 = m ∧
    ∀ w, trace ((mk hd hm hn τ hc hi hb).ρ w).val = trace (τ w).val := by
  cases d with
  | zero => omega
  | succ d =>
    cases m with
    | zero => omega
    | succ m => exact h hd hm hn τ hc hi hb

theorem weilRow_coordinates (b : B.C.Block) :
    (M.weilRow b).m + 1 = ((M.shape b).2.1 : ℕ) ∧
    ∀ w, trace ((M.weilRow b).ρ w).val = trace (M.τ (M.shape b).1 w).val := by
  unfold weilRow
  apply positive_coordinates
  intros
  exact ⟨rfl, fun _ => rfl⟩

theorem restricted_trace (b : B.C.Block) (w : localWeilGroup F) :
    trace ((σ b).val ((w,1),1)).val = trace ((M.weilRow b).ρ w).val *
      (((M.weilRow b).m + 1 : ℕ) : ℂ) * (B.C.arthurDim b : ℂ) := by
  rw [M.tensor_trace,slTrace_one,slTrace_one,(M.weilRow_coordinates b).1,
    (M.weilRow_coordinates b).2,M.adim]

/-- Fix the character used on the Weil group in every sized Arthur class. -/
def TwistAt (σ : ∀ b, ARep nonarchimedean (localWeilGroup F) (B.C.dim b))
    (η : B.C.U →* ℂˣ) (ξ : localWeilGroup F →* ℂˣ) : Prop :=
  ∀ b, ∃ (ν : localWeilGroup F →ₜ* ℂˣ) (hc : IsCompact (closure (Set.range ν))),
    ν.toMonoidHom = ξ ∧
    (⟨_,aClassOf (σ (B.C.twist η b))⟩ : Σ k, AClass nonarchimedean (localWeilGroup F) k) =
      ⟨_,twistAClass ν hc (aClassOf (σ b))⟩

private theorem restrict_conjugate {n m : ℕ}
    (P : ARep nonarchimedean (localWeilGroup F) n)
    (Q : ARep nonarchimedean (localWeilGroup F) m)
    (h : (⟨_,aClassOf P⟩ : Σ k, AClass nonarchimedean (localWeilGroup F) k) =
      ⟨_,aClassOf Q⟩) (w : localWeilGroup F) :
    trace (P.val ((w,1),1)).val = trace (Q.val ((w,1),1)).val := by
  have hn : n = m := congrArg Sigma.fst h
  subst n
  have he : aClassOf P = aClassOf Q := eq_of_heq (Sigma.mk.inj h).2
  obtain ⟨g,hg⟩ := Quotient.exact he
  rw [← trace_units_conj g, ← Units.val_mul, ← Units.val_mul, hg, mul_inv_cancel_right]

theorem TwistAt.restrict {η : B.C.U →* ℂˣ} {ξ : localWeilGroup F →* ℂˣ}
    (h : TwistAt (B := B) σ η ξ) (b : B.C.Block) (w : localWeilGroup F) :
    trace ((σ (B.C.twist η b)).val ((w,1),1)).val = (ξ w : ℂ) *
      trace ((σ b).val ((w,1),1)).val := by
  obtain ⟨ν,hc,rfl,hν⟩ := h b
  rw [restrict_conjugate _ (twistA ν hc (σ b)) hν]
  change trace (GeneralLinearGroup.scalar _ (ν w) * (σ b).val ((w,1),1)).val = _
  rw [Units.val_mul,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,
    ← Matrix.smul_eq_diagonal_mul,Matrix.trace_smul,smul_eq_mul]
  rfl

theorem weilRow_twist (A : PacketCoordinates B) (tw : B.CommonTwist σ) (η)
    (hη : B.C.character η) (hs : ∀ z, η (B.C.conjugate z) = (η z)⁻¹)
    (e : ReciprocityCandidate F) (χ : QuasiCharacter F)
    (h : TwistAt (B := B) σ η (weilCharacter F e χ)) (b : B.C.Block) :
    (M.weilRow b).TwistBy (M.weilRow (B.C.twist η b)) e χ := by
  have ha := B.twist_arthur η hη b
  have hd := B.twist_dim η hη b
  unfold ECR.Catalog.dim at hd
  rw [ha] at hd
  have hl : (M.weilRow (B.C.twist η b)).m = (M.weilRow b).m := by
    apply Nat.succ.inj
    exact (M.weilRow_coordinates _).1.trans ((M.deligne_twist A tw η hη hs b).trans
      (M.weilRow_coordinates _).1.symm)
  apply WeilRow.twistBy_of_trace e χ (Nat.eq_of_mul_eq_mul_right (B.C.arthurPos b) hd.symm) hl.symm
  intro w
  have H := h.restrict b w
  rw [M.restricted_trace,M.restricted_trace,ha,hl,← mul_assoc,← mul_assoc] at H
  have hn : (((M.weilRow b).m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have ha' : (B.C.arthurDim b : ℂ) ≠ 0 := by exact_mod_cast (B.C.arthurPos b).ne'
  exact mul_right_cancel₀ hn (mul_right_cancel₀ ha' H)

/-- A common Arthur twist yields a single quasi-character for every Weil row.
The input block supplies continuity of the common homomorphism. -/
theorem exists_weilRow_twist (A : PacketCoordinates B) (tw : B.CommonTwist σ)
    (e : ReciprocityCandidate F) (η) (hη : B.C.character η)
    (hs : ∀ z, η (B.C.conjugate z) = (η z)⁻¹) (b₀ : B.C.Block) :
    ∃ χ : QuasiCharacter F, TwistAt (B := B) σ η (weilCharacter F e χ) ∧
      ∀ b, (M.weilRow b).TwistBy (M.weilRow (B.C.twist η b)) e χ := by
  obtain ⟨ξ,hξ⟩ := tw η hη hs
  obtain ⟨ν,_,hν,_⟩ := hξ b₀
  let χ := LocalFactor.RankOne.fieldCharacter F e ν
  have eq : weilCharacter F e χ = ξ := by
    unfold weilCharacter χ
    rw [LocalFactor.RankOne.weilCharacter_fieldCharacter,hν]
  have h : TwistAt (B := B) σ η (weilCharacter F e χ) := eq.symm ▸ hξ
  exact ⟨χ,h,M.weilRow_twist A tw η hη hs e χ h⟩

end PacketTable.TensorCatalog
end Langlands.Endoscopy.Classification
