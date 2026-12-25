import Langlands.Endoscopy.CoTempered.OrderedTerminal
import Langlands.Endoscopy.Tempered.ResidualSpectrumProof

/-! # Detecting the terminal degree on the identity component -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Langlands.Aubert.Twisted Packet
open Langlands.Aubert.General MeasureTheory ComponentEuler
open scoped Classical

universe u v w i g r o j
namespace OrderedTerminal

section
variable {L : LocalGroup.{g}} [LocallyCompactSpace L.identity.toSubgroup]
    [NonarchimedeanGroup L.identity.toSubgroup] {D : IndexTwo L.identity.toSubgroup}
    {ι : Type j} [Fintype ι] [LinearOrder ι] (C : D.TerminalData ι)
    (M : L.AubertModels.{g,max g r}) (Z : CenterRanks) (μ : Measure L.identity.toSubgroup)
    [μ.IsHaarMeasure] (π ρ : L.Irr.{g,max g r}) (m n : ℕ)

local notation "res" => SmoothRep.restrictSubgroup L.identity.toSubgroup

private theorem above (E : ExactTerminal C (L.model ρ) n) (h : n < m) :
    Subsingleton ((C.connected.{j,g,r} m).obj (res (L.model ρ))) := by
  have : Subsingleton (Complex.Degree C.P C.M C.U C.dec C.closed (res (L.model ρ)) m) := by
    refine ⟨fun x y => funext fun s => ?_⟩
    exact (E.vanish s.1 (h.trans_eq s.2.symm)).elim _ _
  exact (Complex.terminalProjection_surjective C.P C.M C.U C.dec C.closed C.unimod C.anti
    C.mono (res (L.model ρ)) m).subsingleton

private theorem le (a : LabelTerms C M π m Z μ) (b : LabelTerms C M ρ n Z μ)
    (e : res (L.model π) ≅ res (L.model ρ)) : m ≤ n := by
  by_contra! h
  have := above C ρ m n b.choose h
  have irr := (assigned_label C M π m Z μ a).irreducible
  have nt : Nontrivial ((C.connected.{j,g,r} m).obj (res (L.model π))) :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ L.X) (C.fullObj m (L.model π)).representation.asModule
  exact not_subsingleton _ (SmoothRep.equivOfIso ((C.connected m).mapIso e)).injective.subsingleton

private theorem pair (a : LabelTerms C M π m Z μ) (b : LabelTerms C M ρ n Z μ)
    (e : res (L.model π) ≅ res (L.model ρ)) :
    m = n ∧ TerminalDeterminant.Pair.{g,r,j} D M π ρ := by
  have h := le_antisymm (le C M Z μ π ρ m n a b e) (le C M Z μ ρ π n m b a e.symm)
  subst n
  exact ⟨rfl, inferInstance, inferInstance, ι, inferInstance, inferInstance, C, m,
    Z.correction D, Z.trivial_on D, assigned_label C M π m Z μ a, assigned_label C M ρ m Z μ b⟩

end

section
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}

private theorem along {G H : B.C.G} (h : G = H) (t : B.S.DetTwist G) (π ρ : B.S.Irr G)
    (a : ρ = t.twist π) : (show B.S.Irr H from h ▸ ρ) =
      (show B.S.DetTwist H from h ▸ t).twist (show B.S.Irr H from h ▸ π) := by
  subst H
  exact a

private theorem restricted (reg : (B.group x).haar.Regular)
    (D : IndexTwo (B.group x).identity.toSubgroup) (d : B.S.DetTwist (B.P x).group)
    (π : (B.group x).Irr.{g,max g r}) :
    Nonempty (SmoothRep.restrictSubgroup (B.group x).identity.toSubgroup ((B.group x).model π) ≅
      SmoothRep.restrictSubgroup (B.group x).identity.toSubgroup ((B.group x).model (d.twist π))) := by
  obtain ⟨hi, ht, he⟩ := Tempered.residualSpectrum B x reg
  have hc (z : (B.group x).X) : (D.character z : ℂ) =
      if z ∈ (B.group x).identity then 1 else -1 := by
    split
    · next hz => rw [D.character_of_mem hz, Units.val_one]
    · next hz => rw [D.character_of_not_mem hz, Units.val_neg, Units.val_one]
  obtain ⟨t, hh⟩ := he D.character hc
  have eq : d.twist π = t.twist π := by
    apply LinearIndependent.injective hi
    funext f
    obtain ⟨_, _, h₀, h₁, ha⟩ := ht.split 0 f
    rw [ha, ha (t.twist _), d.trace _ _ _ h₀, d.trace _ _ _ h₁,
        t.trace _ _ _ h₀, t.trace _ _ _ h₁]
  rw [eq]
  obtain ⟨e⟩ := hh π
  apply Nonempty.intro
  apply Iso.symm
  refine SmoothRep.mkIso { toLinearEquiv := e.toLinearEquiv, isIntertwining' := ?_ }
  intro y
  change e.toLinearEquiv.toLinearMap.comp (((B.group x).model (t.twist π)).representation y.val) =
    (((B.group x).model π).representation y.val).comp e.toLinearEquiv.toLinearMap
  have h := e.isIntertwining' y.val
  change e.toLinearEquiv.toLinearMap.comp (((B.group x).model (t.twist π)).representation y.val) =
    ((D.character y.val : ℂ) • ((B.group x).model π).representation y.val).comp
      e.toLinearEquiv.toLinearMap at h
  rwa [D.character_of_mem y.property, Units.val_one, one_smul] at h

end
end OrderedTerminal

set_option maxHeartbeats 1400000 in
/-- Labels with isomorphic restrictions to the identity component have equal terminal
degrees and form a terminal determinant pair; on the old row of a swap, a label and its
determinant twist form such a pair. -/
theorem orderedTerminal : OrderedTerminalStatement.{u,v,w,i,g,r,o,j} := by
  refine ⟨OrderedTerminal.pair, ?_⟩
  intro W _ _ K B x X reg D M terms d b c h
  obtain ⟨lc, na, ι, fi, lo, C, Z, μ, ha, labels⟩ := terms
  obtain ⟨m, hb⟩ := labels b
  obtain ⟨n, hc⟩ := labels c
  have eq : X.old.label c = (SwapDeterminant.transported X d).twist (X.old.label b) :=
    OrderedTerminal.along (B := B) (B.unique ((B.group_eq X.original).trans (B.group_eq x).symm))
      d _ _ h
  refine (OrderedTerminal.pair C M Z μ _ _ m n hb hc ?_).2
  rw [eq]
  exact (OrderedTerminal.restricted reg D _ _).some

end Langlands.Endoscopy.CoTempered
