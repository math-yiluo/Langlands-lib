import Langlands.Endoscopy.CoTempered.ComponentTransferStatement

/-! # Proof of the exponent implications across an open component -/

noncomputable section
set_option maxHeartbeats 1200000
namespace Langlands.Endoscopy.CoTempered

universe u v

/-- Detect a given exponent on an irreducible constituent of the restriction.
For the dual, lift the occurrence on its partner through the opposite cut. -/
theorem componentTransfer : ComponentTransferStatement.{u,v} := by
  intro F E G _ _ _ _ _ tE _ _ _ _ _ _ _ _ _ H C S D R T hT
  subst tE
  let := T.topology
  let : T2Space F := BruhatTits.localField_t2Space F
  let : NonarchimedeanGroup G := {
    is_nonarchimedean := by
      intro U hU
      obtain ⟨K, _, hK⟩ := ((Topology.LocallyProfiniteProof.vanDantzig G).mp
        Topology.isLocallyProfinite_of_mathlib).2 U hU
      exact ⟨K, hK⟩ }
  let : LocallyCompactSpace H := S.opened.locallyCompactSpace
  constructor
  · intro π hi ht s hs
    obtain ⟨P, hP, h⟩ := hs
    obtain ⟨X, hx, hX, hocc⟩ := ((S.component P hP).occursTwist_iff_constituent S.index
      S.opened (S.closed P hP) (R.cut P hP) T rfl π hi (fun _ => True) s).mp h
    obtain ⟨_, _, _, hnonneg⟩ := (R.cut P hP).exists_exponent_of_occursTwist
      rfl (ht X hx hX) hocc
    exact hnonneg
  · intro hop π π' hi _ hi' _ hd s hs
    obtain ⟨P, hP, h⟩ := hs
    obtain ⟨X, hx, hX, hocc⟩ := ((S.component P hP).occursTwist_iff_constituent S.index
      S.opened (S.closed P hP) (R.cut P hP) T rfl π hi (fun _ => True) s).mp h
    obtain ⟨Y, hy, hY, hdual⟩ := hd X hx hX
    obtain ⟨Q, hQ, B, hAB⟩ := hop P hP
    have hocc' := ClassicalLevi.CutData.reflect T D X Y hdual s (R.cut P hP) B hAB hocc
    exact ⟨Q, hQ, ((S.component Q hQ).occursTwist_iff_constituent S.index S.opened
      (S.closed Q hQ) B T rfl π' hi' (fun _ => True) (-s)).mpr ⟨Y, hy, hY, hocc'⟩⟩

end Langlands.Endoscopy.CoTempered
