import Langlands.Endoscopy.MW.ReverseCoordinates

/-! # Ambient equivalences and the embedded indices of reverse endoscopy -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Parameter Generic Data
open scoped Pointwise

/-- Test transport of the embedded index by the specified ambient equivalence,
and retain the same Levi chart under the corresponding change of coordinates. -/
def CoordinateTransportStatement : Prop :=
  ∀ {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} (E F : EndoscopicDatum L a) (u : ComplexGL L.n),
    E.IsEquivalence F u → ∀ (I : DatumLevi E) (K : DatumLevi F)
      (M : DualSubgroup L), M.IsJointLevi → ∀ x : ComplexGL L.n,
    (ConjAct.toConjAct (u, (1 : W)) • I.group = K.group →
      (I.Placement M x ↔ K.Placement M (x * u⁻¹)) ∧
      (F.cocycle = a → ∀ (J : EndoscopicDatum L a) (D : EndoscopicDatum M.model a),
        I.Coordinates x J D →
        ∃ (H : EndoscopicDatum L a) (R : EndoscopicDatum M.model a),
          K.Coordinates (x * u⁻¹) H R ∧ H.group = J.group ∧ R.group = D.group ∧
          ∃ z ∈ center L.toMatrixLGroup, z ∈ center M.model.toMatrixLGroup ∧
            H.s = z * J.s ∧ R.s = z * D.s)) ∧
    ∀ N : DualSubgroup L, N.IsJointLevi → ∀ (y : ComplexGL L.n)
      (J H : EndoscopicDatum L a) (D : EndoscopicDatum M.model a) (R : EndoscopicDatum N.model a),
      I.Coordinates x J D → K.Coordinates y H R →
      (ConjAct.toConjAct (u, (1 : W)) • I.group = K.group ↔
        LeviPair.IsEquivalence ⟨M.embedding, D⟩ ⟨N.embedding, R⟩ (y * u * x⁻¹))

end Langlands.Endoscopy.MW
