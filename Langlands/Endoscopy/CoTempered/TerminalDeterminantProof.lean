import Langlands.Endoscopy.CoTempered.TerminalDeterminant
import Langlands.Endoscopy.Tempered.ResidualSpectrumProof

/-! # Commuting the quotient twist with the assigned dual -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Langlands.Aubert.Twisted
open scoped Classical
universe u v w i g r o j

namespace TerminalDeterminant
variable {L : LocalGroup.{g}}

private theorem model_eq {π ρ : L.Irr.{g,r}}
    (e : (L.model π).representation.Equiv (L.model ρ).representation) : π = ρ := by
  obtain ⟨hπ, a⟩ := π.val.exists_eq.choose_spec
  obtain ⟨hρ, b⟩ := ρ.val.exists_eq.choose_spec
  exact Subtype.ext (a.symm.trans
    (((SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv hπ hρ).mpr ⟨e⟩).trans b))

private theorem spectral {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) (h : (B.group x).haar.Regular)
    (D : IndexTwo (B.group x).identity.toSubgroup) (d : B.S.DetTwist (B.P x).group)
    (π : (B.group x).Irr.{g,r}) :
    Nonempty (((B.group x).model (d.twist π)).representation.Equiv
      (twist D.character ((B.group x).model π).representation)) := by
  obtain ⟨hi, ht, he⟩ := Tempered.residualSpectrum B x h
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
  exact hh π

set_option maxHeartbeats 1200000 in
private theorem sharp (D : IndexTwo L.identity.toSubgroup) (M : L.AubertModels.{g,max g r})
    (π ρ : L.Irr.{g,max g r}) (pair : Pair.{g,r,j} D M π ρ)
    (e : (L.model ρ).representation.Equiv (twist D.character (L.model π).representation)) :
    Nonempty ((M.sharp ρ).representation.Equiv (twist D.character (M.sharp π).representation)) := by
  obtain ⟨lc, na, ι, fi, lo, C, k, χ, hχ, a, b⟩ := pair
  obtain ⟨ea⟩ := a.assigned hχ
  obtain ⟨eb⟩ := b.assigned hχ
  let t : L.model ρ ≅ (D.quotientTwist C.isOpen).obj (L.model π) := SmoothRep.mkIso e
  let m := (C.fullFunctor.{j,g,r} k).mapIso t ≪≫ (C.twistIso.{j,g,r} k).app (L.model π)
  have hm := SmoothRep.equivOfIso m
  have he : Nonempty ((twist χ (M.sharp ρ).representation).Equiv
      (twist D.character (twist χ (M.sharp π).representation))) :=
    ⟨eb.symm.trans (hm.trans (twistEquiv D.character ea))⟩
  rw [twist_twist, mul_comm D.character, ← twist_twist] at he
  obtain ⟨f⟩ := he
  exact ⟨{ toLinearEquiv := f.toLinearEquiv
           isIntertwining' := (untwistIntertwining χ f.toIntertwiningMap).isIntertwining' }⟩

end TerminalDeterminant
open TerminalDeterminant

/-- The common correction character disappears on passage to the assigned labels. -/
theorem terminalDeterminant : TerminalDeterminantStatement.{u,v,w,i,g,r,o,j} := by
  intro W _ _ K B x reg D M d π h
  obtain ⟨e⟩ := spectral B x reg D d π
  obtain ⟨f⟩ := sharp D M π _ h e
  obtain ⟨g⟩ := spectral B x reg D d (M.dual π)
  exact model_eq (L := B.group x) ((DualImages.assignedEquiv M _ _ rfl).symm.trans
    (f.trans ((twistEquiv D.character (DualImages.assignedEquiv M π _ rfl)).trans g.symm)))

end Langlands.Endoscopy.CoTempered
