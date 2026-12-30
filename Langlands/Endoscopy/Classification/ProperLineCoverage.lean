import Langlands.Endoscopy.Classification.ProperTraceSummand
import Langlands.Endoscopy.Classification.ProperCharacterPlane
import Langlands.Endoscopy.Classification.ProperBlockDeterminants

/-! # Bounded Weil characters occur in the degree-two tests -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Parameter Parameter.LocalKind Parameter.HyperbolicPair _root_.Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u v w i g r o l
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {V : Type l} [Group V] [TopologicalSpace V]

namespace CharacterPlane

/-- One degree-two test index in each tower. -/
def testIndex : Option (Quadratic W) → Index (Quadratic W)
  | none => .oddSO 1
  | some q => .unitary q 2

theorem field (K : Option (Quadratic W)) : (testIndex K).extension = K := by
  cases K <;> rfl

theorem test [IsTopologicalGroup W] (K : Option (Quadratic W))
    (χ : (testIndex K).Weil →ₜ* ℂˣ) (hc : IsCompact (closure (Set.range χ))) :
    ∃ (P : ARep nonarchimedean (testIndex K).Weil (testIndex K).degree)
      (Q : ARep nonarchimedean (testIndex K).Weil 1),
      (testIndex K).Fits P.val ∧ ∀ z,
        trace (P.val z).val = trace ((line χ hc).val z).val + trace (Q.val z).val := by
  cases K with
  | none =>
    exact ⟨plane (.untwisted W) continuous_id χ hc,
      line _ (bounded (.untwisted W) continuous_id χ hc),ordinary χ hc,fun z => sumTrace _ _⟩
  | some q =>
    exact ⟨plane (lift q) (continuous_lift q) χ hc,
      line _ (bounded (lift q) (continuous_lift q) χ hc),unitary q χ hc,fun z => sumTrace _ _⟩

end CharacterPlane

namespace PacketTable
open CharacterPlane
variable {B : PacketTable.{u,v,w,i,g,r,o} K} {ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)}

/-- Inclusion of every bounded character in the determinants of degree-one blocks. -/
def BoundedLines (B : PacketTable.{u,v,w,i,g,r,o} K)
    (ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)) : Prop :=
  ∀ χ : V →ₜ* ℂˣ, IsCompact (closure (Set.range χ)) → ∃ b, B.C.dim b = 1 ∧
    ∀ z, GeneralLinearGroup.det ((ρ b).val ((z,1),1)) = χ z

private theorem line_det {n : ℕ} (hn : n = 1) (X : ComplexGL n) :
    (GeneralLinearGroup.det X : ℂ) = trace X.val := by
  subst n
  rw [GeneralLinearGroup.val_det_apply,det_fin_one,trace_fin_one]

theorem BlockModels.boundedLines [IsTopologicalGroup W] (M : B.BlockModels ρ)
    (hc : Continuous (M.weil (testIndex K) (field K)))
    (hi : ∀ b, (matrixObject (B.block (testIndex K) (field K) b).val).IsIrreducible)
    (hp : ∀ x, B.Presents x) : B.BoundedLines ρ := by
  intro χ hχ
  let G := testIndex K
  let j := M.weil G (field K)
  let η : G.Weil →ₜ* ℂˣ := ⟨χ.toMonoidHom.comp j.toMonoidHom,χ.continuous.comp hc⟩
  have hη : IsCompact (closure (Set.range η)) := by
    change IsCompact (closure (Set.range (χ ∘ j)))
    rw [Set.range_comp,j.surjective.range_eq,Set.image_univ]
    exact hχ
  obtain ⟨P,Q,hP,hQ⟩ := test K η hη
  let x : Key K := ⟨G,field K,⟨aClassOf P,P,rfl,hP⟩⟩
  have hs : TraceSummand (B.P x).blocks (fun b => (B.block G (field K) b).val) (line η hη).val := by
    obtain ⟨R,he,hR⟩ := (hp x).1
    obtain ⟨U,hU⟩ := Quotient.exact (show aClassOf R = aClassOf P from he)
    refine ⟨1,Q.val,fun z => ?_⟩
    have hz : P.val z = U * R.val z * U⁻¹ := by rw [hU,mul_inv_cancel_right]
    exact (hR z).symm.trans ((show _root_.Matrix.trace (R.val z).val = _root_.Matrix.trace (P.val z).val by
      rw [hz,Units.val_mul,Units.val_mul,trace_units_conj]).trans (hQ z))
  obtain ⟨b,_,hb⟩ := hs.member (simple η hη) (fun b _ => hi b)
  have hd : B.C.dim b = 1 := by
    have h := hb 1
    simp only [map_one,Units.val_one,trace_one,Fintype.card_fin] at h
    exact_mod_cast h
  refine ⟨b,hd,fun z => Units.ext ?_⟩
  rw [line_det hd,← M.trace G (field K) b z 1 1,hb,trace_fin_one,entry]
  exact congrArg (fun w => (χ w : ℂ)) (j.apply_symm_apply z)

theorem BoundedLines.tests (hl : B.BoundedLines ρ)
    (h : ∀ x, (∀ b, B.C.dim b = 1 → B.C.det {b} x = 1) → x = 1) : B.LineTests ρ :=
  ⟨h,fun χ hf => hl χ hf.isCompact.closure⟩

/-- The ordinary comparison uses the ground Weil group itself. -/
theorem OrdinaryCatalog.boundedLines [IsTopologicalGroup W]
    {B : PacketTable.{u,v,w,i,g,r,o} (W := W) none} (R : B.OrdinaryCatalog)
    {σ : ∀ b, ARep nonarchimedean V (B.C.dim b)} (M : B.TensorCatalog σ)
    (hp : ∀ x, B.Presents x) : B.BoundedLines R.rep :=
  R.models.boundedLines continuous_id (M.irreducible _ _) hp

theorem TensorCatalog.boundedLines [IsTopologicalGroup W] (M : B.TensorCatalog ρ)
    (hc : Continuous (M.weil (testIndex K) (field K))) (hp : ∀ x, B.Presents x) :
    B.BoundedLines ρ := M.toBlockModels.boundedLines hc (M.irreducible _ _) hp

end PacketTable
end Langlands.Endoscopy.Classification
