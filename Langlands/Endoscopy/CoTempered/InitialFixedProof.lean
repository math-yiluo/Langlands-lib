import Langlands.Endoscopy.CoTempered.InitialFixed
import Langlands.Representation.Aubert.General.CanonicalRationalCuspidalEigenvalueProof
import Langlands.Representation.Category.CoproductSize
import Langlands.Representation.Aubert.Twisted.RestrictionPair

/-! # Duality on the discrete residual occurrence -/

noncomputable section
set_option maxHeartbeats 1800000
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR HarmonicAnalysis
open SmoothRep Aubert.General Aubert.General.RationalPointFamily Aubert.Twisted
open scoped Classical CategoryTheory.MonObj

universe u g r t v k i o w a m p l j z

namespace InitialFixed

private theorem no_twist {E : Type a} [Field E] [TopologicalSpace E]
    {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {C : ClassicalParabolics E G} {T : LocalFieldData E} {W : Type w} [dec : DecidableEq W]
    {attached : W → ∀ n, SmoothRep.{0,a,r} ℂ (GeneralLinear n E) → Prop}
    {π : SmoothRep.{0,g,r} ℂ G} {X : JacquetSpectrum.{w,m,p} W} {σ : X.Rep}
    (ht : InitialDiscrete X.system σ) (H : X.Tests.{g,r,w,m,p,l,j,z,a} σ C T attached π)
    (x : ℝ) : ¬ C.OccursTwist T π (fun _ _ => True) x := by
  intro hx
  obtain ⟨ρ,hρ,n,hn⟩ := H.parity x hx
  have hpos : (0 : ℝ) < n := by rw [← hn]; linarith [H.strict x hx]
  have hn' : 0 < n := by exact_mod_cast hpos
  let d := n.toNat + 1
  have hd : 2 ≤ d := by unfold d; omega
  have he : ((d : ℝ)-1)/2 = x := by
    have hcast : (n.toNat : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg hn'.le
    unfold d
    push_cast
    rw [hcast, ← hn]
    ring
  have ho : C.OccursTwist T π (attached ρ) (((d : ℝ)-1)/2) := he ▸ hρ
  have hm := H.support ρ d hd ho
  obtain ⟨hcount,hzero⟩ := ht.2 ρ d hd hm
  have hone : (X.param σ).count (ρ,d) = 1 := by
    have hd' : dec = Classical.typeDecidableEq W := Subsingleton.elim _ _
    subst dec
    exact le_antisymm hcount (Multiset.count_pos.mpr hm)
  obtain ⟨D⟩ := H.top ρ d hd hm hone
  apply (H.detects ρ d hd hm).mpr ho
  simpa only [JacquetSpectrum.power, hone, pow_one] using D.none_iff.mp hzero

variable {L : LocalGroup.{g}}

private theorem connected {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : LocalGroup.RationalChart F} {e : D.X ≃ₜ* L.X}
    (hc : ∀ x, x ∈ L.identity) (π : L.Irr.{g,max (u+1) r}) {occurs : ℝ → Prop}
    (first : First.{u,g,r} D e π occurs) (vanish : ∀ x, ¬ occurs x) :
    (D.atGroup e hc).dual π = π := by
  have hπ : D.PointCuspidal e π := by
    intro I
    by_contra hn
    obtain ⟨x,hx⟩ := first I I.property hn
    exact vanish x hx
  have hs := D.pointSeries_support e hc π
  rw [D.series_eq_univ_of_cuspidal e π hπ hs] at hs
  apply (D.atGroup_dual_iff e hc π π).mpr
  refine ⟨Finset.univ,hs,?_⟩
  rw [Finset.card_univ]
  exact canonicalRationalCuspidalEigenvalue.{u,r} F D.G D.reductive D.T D.i D.maximal D.ν D.generic
    dynamicInductionFiniteLength dynamicJacquetFiniteLength (SmoothRep.pullback e (L.model π))
    ((isIrreducible_comp_continuousMulEquiv_iff _ e).mpr π.val.exists_eq.choose_spec.choose)
    (fun I hi => (SmoothRep.isZero_iff_subsingleton _).mpr (hπ ⟨I,hi⟩))

private theorem component (M : L.AubertModels.{g,r}) (π : L.Irr.{g,r}) (h : Full M π) :
    M.dual π = π := by
  rcases h with h | ⟨⟨D⟩, computes, ⟨P,hP⟩, rank, raw⟩
  · exact h.elim _ _
  have i : (L.model π).IsIrreducible := π.val.exists_eq.choose_spec.choose
  apply Subtype.ext
  refine ((irreducibleIsoClass_eq_iff_nonempty_equiv (M.irreducible π) i).mpr ?_).trans
    π.val.exists_eq.choose_spec.choose_spec
  apply (ComponentAssignment.equiv_iff_outer D (M.admissible π) π.property (M.irreducible π) i P hP).mpr
  intro f hf
  have eq := (computes f).2 hf
  rw [raw f hf] at eq
  rcases rank with even | red
  · rw [even.neg_one_pow, one_mul] at eq
    exact eq.symm
  have a := (isAdmissible_twist_iff D.character (L.model π).representation
    (D.open_character L.identity.isOpen)).mpr π.property
  have zero : L.theta π f = 0 := by
    have e := D.twistOfReducible (ρ := (L.model π).representation) i red
    have he : L.theta π f = -L.theta π f := by
      unfold LocalGroup.theta
      conv_lhs => rw [Character.distribution_eq_of_equiv L.haar π.property a e]
      rw [ComponentAssignment.outer_twist D D.character (le_of_eq D.character_ker.symm) π.property a f hf,
        D.character_of_not_mem D.not_mem, Units.val_neg, Units.val_one, neg_one_mul]
    exact CharZero.eq_neg_self_iff.mp he
  rw [zero] at eq
  exact ((mul_eq_zero.mp eq.symm).resolve_left (by simp)).trans zero.symm

end InitialFixed

open InitialFixed

theorem initialFixed : InitialFixedStatement.{u,g,r,t,v,k,i,o,w,a} := by
  intro V _ _ K F _ _ _ _ B W _ O T U act inputs σ ht
  obtain ⟨E,_,_,C,T₀,attached,⟨H⟩,first,full⟩ := inputs σ ht
  let := LocalGroup.isNonarchimedean (B.Y.group σ.code.1)
  have vanish := no_twist ht H
  have he : (O.models σ.code.1).dual σ.code.2 = σ.code.2 := by
    unfold PacketTable.Operators.models
    split
    · exact component _ _ (full ‹_› vanish)
    · exact connected.{u,g,r} (B.Y.connected _ ‹_›) _ (first ‹_›) vanish
  exact (act σ.code.1 σ.code.2).trans (congrArg (Sigma.mk σ.code.1) he)

end Langlands.Endoscopy.CoTempered
