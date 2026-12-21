import Langlands.Endoscopy.CoTempered.MixedDiagonal

/-! # The original mixed sequence with the tempered factor on the right -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex
open _root_.CategoryTheory Langlands.Classification Langlands.Classification.SpehPair
open Langlands.Classification.SegmentCenter PadicField.TopologicalData CoTempered.MixedTransition
universe u v
set_option maxHeartbeats 1400000

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData} {n a : ℕ}
    {P : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear a E.Carrier)}
    {X Y Z : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier)}

/-- Induce both arrows with the same right factor, allowing the left
factor to be reducible. -/
def InputSequence.rightProduct (s : InputSequence.{u,v} D n X Y Z) (a : ℕ) :
    letI := D.topology
    let Φ := D.binaryNormalizedProductFunctor.{u,max u v} n a
    ∀ P : SmoothRep.{0,u,max u v} ℂ (GeneralLinear a E.Carrier), P.HasFiniteLength →
      InputSequence.{u,v} D (n+a) (Φ.obj (X,P)) (Φ.obj (Y,P)) (Φ.obj (Z,P)) := by
  letI := D.topology
  intro Φ P hP
  have hf := Aubert.binaryProduct_preservesFiniteLength.{u,v} E D n a
  exact ⟨hf X P s.finiteX hP, hf Y P s.finiteY hP, hf Z P s.finiteZ hP,
    SmoothRep.hom (Φ.map (CategoryTheory.Prod.mkHom (SmoothRep.ofHom s.i) (𝟙 P))),
    SmoothRep.hom (Φ.map (CategoryTheory.Prod.mkHom (SmoothRep.ofHom s.q) (𝟙 P))),
    (Aubert.binaryProductExactness.{u,v} E D n a).1 ⟨P,hP⟩ ⟨X,s.finiteX⟩ ⟨Y,s.finiteY⟩
      ⟨Z,s.finiteZ⟩ s.i s.q s.exact⟩

namespace Original

/-- Transport the total rank, keeping the order of all inducing factors. -/
def rankCast (s : Original.{u,v} D n X Y Z) {m : ℕ} (h : n = m) :
    letI := D.topology
    let F := Derivative.generalLinearRankCast.{u,max u v} D h
    Original.{u,v} D m (F.obj X) (F.obj Y) (F.obj Z) := by
  subst m
  exact s

/-- A centered segment of the right factor cannot be preceded by either
half-shift of the length-two block. -/
theorem standard_right (hn : 0 < n) (ha : 0 < a)
    {A : D.Multisegment.{max u v,u}} (hP : A.IsLanglandsHead P)
    (hc : ∀ B ∈ A, HasCenter B 0) {Γ : D.Segment.{max u v,u}} (hΓ : HasCenter Γ 0)
    (hY : IsStandardQuotient (spehSegmentMultisegment Γ 2) Y) :
    letI := D.topology
    IsStandardQuotient (A + spehSegmentMultisegment Γ 2)
      ((D.binaryNormalizedProductFunctor n a).obj (Y,P)) := by
  let := D.topology
  have eq : twoBlockFactors hn ha Y P = Parabolic.pairSmoothFamily D Y P := by
    funext i
    fin_cases i <;> rfl
  rw [BinaryProductBridge.binaryNormalizedProductFunctor_obj_eq_twoBlocks E D hn ha,
    eq, add_comm A]
  apply IsStandardQuotient.prod hn ha hY (isStandardQuotient_of_isLanglandsHead hP)
  intro B hB C hC
  obtain ⟨i,hi,hi'⟩ := SpehPair.HasCenter.of_mem_spehSegmentMultisegment hΓ hB
  apply HasCenter.not_precedes_of_lt hi' (hc C hC)
  have h : (i : ℝ) ≤ 1 := by exact_mod_cast (show i ≤ 1 by omega)
  norm_num
  linarith

private theorem simple_right (hn : 0 < n) (ha : 0 < a) :
    letI := D.topology
    X.IsIrreducible → IsUnitarizable X.representation → P.IsIrreducible →
      IsUnitarizable P.representation → ((D.binaryNormalizedProductFunctor n a).obj (X,P)).IsIrreducible := by
  let := D.topology
  intro hx ux hp up
  rw [BinaryProductBridge.binaryNormalizedProductFunctor_obj_eq_twoBlocks E D hn ha]
  apply (bernsteinUnitaryProductIrreducibility.{u,v} E D (n+a) (Shahidi.twoBlocks n a hn ha)
    (twoBlockFactors hn ha X P) ?_).1
  intro i
  fin_cases i
  · exact ⟨hx,ux⟩
  · exact ⟨hp,up⟩

/-- Attach a tempered factor on the right before reversing the order by
opposite induction. Both ends remain simple and the middle has scalar endomorphisms. -/
def withRight (s : Original.{u,v} D n X Y Z) (hn : 0 < n) (ha : 0 < a)
    {A : D.Multisegment.{max u v,u}} (hP : A.IsLanglandsHead P) (hc : ∀ B ∈ A, HasCenter B 0)
    {Γ : D.Segment.{max u v,u}} (hΓ : HasCenter Γ 0)
    (hY : IsStandardQuotient (spehSegmentMultisegment Γ 2) Y)
    (hZ : (spehSegmentMultisegment Γ 2).IsLanglandsHead Z)
    (hX : letI := D.topology; IsUnitarizable X.representation) :
    letI := D.topology
    let Φ := D.binaryNormalizedProductFunctor.{u,max u v} n a
    Original.{u,v} D (n+a) (Φ.obj (X,P)) (Φ.obj (Y,P)) (Φ.obj (Z,P)) := by
  letI := D.topology
  have hp := centered_head hP hc
  have hz := unitary_speh hΓ (by decide : 0 < 2) hn hZ
  exact ⟨s.rightProduct a P (SmoothRep.hasFiniteLength_of_isIrreducible hp.1),
    simple_right hn ha s.simpleX hX hp.1 hp.2, simple_right hn ha s.simpleZ hz hp.1 hp.2,
    scalarEnd_of_standardQuotient (by omega : 0 < n+a) (standard_right hn ha hP hc hΓ hY)⟩

end Original

namespace Diagonal

variable (Γ : D.Segment.{max u v,u})
    (γ : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear Γ.degree E.Carrier))
    {R : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear (2 * Γ.degree) E.Carrier)}

theorem standard_pair (hγ : D.IsSegmentHead Γ γ)
    (hR : (spehSegmentMultisegment Γ 2).IsLanglandsHead R) :
    IsStandardQuotient (spehSegmentMultisegment Γ 2) (pair Γ γ).induced :=
  letI := D.topology
  let h := head Γ γ hγ hR
  ⟨pair Γ γ,h.1,h.2.1,rfl,𝟙 _,fun y => ⟨y,rfl⟩⟩

/-- The sequence of the linked pair times a centered tempered factor,
in the order giving the tempered dual first after opposite induction. -/
def rightFamily (hc : HasCenter Γ 0) (hγ : D.IsSegmentHead Γ γ)
    (hR : (spehSegmentMultisegment Γ 2).IsLanglandsHead R)
    (ha : 0 < a) {A : D.Multisegment.{max u v,u}}
    (hP : A.IsLanglandsHead P) (hA : ∀ B ∈ A, HasCenter B 0)
    (s : Original.{u,v} D (2 * Γ.degree) (datum Γ).induced (pair Γ γ).induced R) :
    letI := D.topology
    let Φ := D.binaryNormalizedProductFunctor.{u,max u v} (2 * Γ.degree) a
    Original.{u,v} D (2 * Γ.degree + a) (Φ.obj ((datum Γ).induced,P))
      (Φ.obj ((pair Γ γ).induced,P)) (Φ.obj (R,P)) :=
  letI := D.topology
  s.withRight (Nat.mul_pos (by decide) Γ.degree_pos) ha hP hA hc
    (standard_pair Γ γ hγ hR) hR (Original.centered (datum Γ) (heads Γ) (centered Γ hc)).2

end Diagonal
end Langlands.Endoscopy.TwistedAubert.GLComplex
