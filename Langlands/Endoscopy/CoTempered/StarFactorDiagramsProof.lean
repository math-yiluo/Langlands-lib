import Langlands.Endoscopy.CoTempered.StarFactorDiagrams

/-! # Jacquet diagrams by induction on the selected order -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet ECR ECR.DerivativeRank ECR.Spectrum
open scoped Classical
universe u v w i g r o t z
variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
set_option maxHeartbeats 4000000

namespace StarJacquetFactor
variable (B : StarJacquetFactor.{u,v,w,i,g,r,o,t,z} S)

private def twisted := B.A.diagram B.start B.finish (Function.Embedding.refl B.U)
  B.copies.card B.ε _ _ rfl rfl B.top B.above

private theorem vanishing : divided (complexEnd B.F) (B.copies.card+1) (packet B.src B.L) = 0 := by
  have h := congrArg (fun v : B.A.stable => (v : B.U →₀ ℂ)) B.twisted.stable_above
  change (B.A.stable.subtype (divided ((complexEnd B.F).restrict B.A.invariant)
    (B.copies.card+1) ⟨packet B.src B.L, B.start⟩)) = 0 at h
  rw [divided, LinearMap.smul_apply, Module.End.pow_restrict, map_smul,
    Submodule.subtype_apply, LinearMap.coe_restrict_apply] at h
  exact h

private theorem stableSum : ∑ a, B.D (B.L.label a) = B.ε • B.M.packetVector 0 := by
  rw [← B.twisted.read_top, B.twisted.stable_top, map_smul, B.twisted.read_finish]

private def datum (h : B.Valid) : ScalarDatum S where
  P := B.P
  Q := B.Q
  L := B.L
  M := B.M
  D := B.D
  copies := B.copies
  ε := 1
  stable := h.2
  simple := B.simple
  index := B.index
  zero := fun _ => rfl
  sign := fun _ => Or.inl rfl

private def normalized (h : B.Valid) := B.A.diagram B.start B.finish (Function.Embedding.refl B.U)
  B.copies.card 1 _ _ rfl rfl (by rw [B.top, h.1]) B.above

private def side (h : B.Valid) : StableSide (B.datum h) :=
  TwistedJacquet.side (N := B.datum h) (B.normalized h)

private theorem finish_eq (h : B.Valid) : (B.side h).finish =
    (⟨packet B.tgt B.M, B.finish⟩ : B.A.stable) :=
  TwistedJacquet.side_finish (N := B.datum h) (B.normalized h)

end StarJacquetFactor

private def StarJacquetTransfer.diagram
    {P Q : ECR.Parameter.{u,v,w,i} C} {L : PacketAt.{u,v,w,i,g,r,o} S P}
    {M : PacketAt.{u,v,w,i,g,r,o} S Q} {U : Type t} {F : Module.End ℕ (U →₀ ℕ)}
    {s : S.Irr P.group ↪ U} {a : S.Irr Q.group ↪ U} {copies : Finset P.I}
    {x : A P.I} {y : A Q.I} {n m : StarJacquetFactor.{u,v,w,i,g,r,o,t,z} S}
    (B : StarJacquetTransfer L M F s a copies x y n m) (hn : n.Valid) (hm : m.Valid)
    (hi : LinearIndependent ℂ (S.theta P.group))
    (ht : C.kind P.group = .evenO → S.ComponentTests P.group ∧
      ∃ d : S.DetTwist P.group, Nonempty (d.PacketAction L)) :
    S.JacquetDiagram L M (coeff F copies.card s a) copies x y (n.datum hn) (m.datum hm) where
  negative := B.negative
  positive := B.positive
  first := n.side hn
  second := m.side hm
  W := U →₀ ℂ
  J := complexEnd F
  input := fun p => Finsupp.single (s p) 1
  output := Finsupp.lcomapDomain a a.injective
  derivative := fun _ => project_divided F s a _ _
  transfer := B.transfer
  compatible := B.compatible
  source := by
    have he := B.source
    rw [B.tests.eq_packet hi ht, PairedPacket.packetVector, map_sum] at he
    simpa only [map_smul, Finsupp.linearCombination_single, one_smul] using! he
  target := by
    intro f hf
    rw [n.finish_eq hn, m.finish_eq hm]
    exact B.target f hf

namespace StarJacquetFactor
variable {B : StarJacquetFactor.{u,v,w,i,g,r,o,t,z} S}
    {Z : Set (StarJacquetFactor.{u,v,w,i,g,r,o,t,z} S)}

private theorem Step.vector (h : B.Step Z) {x : Packet.A B.P.I} {y : Packet.A B.Q.I}
    (hd : B.Q.family.det y = B.P.family.det x)
    (hc : ∀ f, S.Support B.Q y f → S.weightedValue B.L B.D (B.P.family.centralRelations.mkQ x) f =
      ∑ j, B.M.pairing j (B.Q.family.centralRelations.mkQ y) * S.theta B.Q.group (B.M.label j) f) :
    ∑ a, B.L.pairing a (B.P.family.centralRelations.mkQ x) • B.D (B.L.label a) =
      B.M.packetVector (B.Q.family.centralRelations.mkQ y) := by
  apply S.realize_injective h.independent
  funext f
  rw [PairedPacket.packetVector, ← S.weightedValue_eq B.L B.D,
    ← S.weightedValue_eq B.M (fun π => Finsupp.single π 1), S.weightedValue_single]
  by_cases he : C.kind B.Q.group = .evenO
  · obtain ⟨T⟩ := h.twist he
    obtain ⟨f₁, f₂, h₁, h₂, ha⟩ := T.tests.split (B.Q.family.det y) f
    have hr := T.right.vanish T.target.commutes_single y h₂
    rw [hd] at h₂
    have hl := T.left.vanish T.commutes x h₂
    rw [← S.weightedValue_single B.M, S.weightedValue_add_test B.L _ _ ha,
      S.weightedValue_add_test B.M _ _ ha, hl, hr, S.weightedValue_single]
    exact congrArg (· + 0) (hc f₁ (S.support_of_component h₁))
  · exact hc f (fun e => (he e).elim)

private theorem normalizedFamily (hb : StarDerivativeBoundStatement.{t,r,i,o})
    (hs : StarSplitDerivativeStatement.{t,r,r,i,i,o,o})
    (step : ∀ A ∈ Z, 1 < A.copies.card → A.Step Z) (A : StarJacquetFactor S) (hA : A ∈ Z) :
    A.Valid := by
  induction hk : A.copies.card using Nat.strong_induction_on generalizing A with
  | h k ih =>
    by_cases hsmall : A.copies.card ≤ 1
    · exact ⟨A.twisted.positive_sign hsmall A.simple A.index (A.sign hsmall),
        A.twisted.stable_small hsmall A.simple A.index (A.sign hsmall)⟩
    have hgt := lt_of_not_ge hsmall
    have h := step A hA hgt
    obtain ⟨G,hG⟩ := h.induce
    have hu := (hb A.L A.src A.F G _ hG h.sourceSimple A.vanishing).2
    refine hs A.L A.M A.src A.tgt A.F A.copies A.ε (Finset.card_pos.mp (by omega))
      h.distinct A.simple A.index hu A.stableSum ?_
    intro x hx
    obtain ⟨y, hd, n, hn, m, hm, ⟨T⟩⟩ := h.split x hx
    have hn' : n.copies.card = 1 := T.negative.trans hx
    have hsum : A.copies.card = m.copies.card + n.copies.card := by
      rw [T.positive, T.negative]
      exact (Finset.card_filter_add_card_filter_not (s := A.copies) (fun j => x j = 0)).symm
    have nv := ih _ (show n.copies.card < k by omega) n hn rfl
    have mv := ih _ (show m.copies.card < k by omega) m hm rfl
    have H := (T.diagram nv mv h.sourceIndependent h.component).comparison
    refine ⟨_, h.vector hd ?_⟩
    intro f hf
    simpa only [datum, one_mul] using H.compare f hf

private def dataSet (Z : Set (StarJacquetFactor.{u,v,w,i,g,r,o,t,z} S)) :
    Set (ScalarDatum.{u,v,w,i,g,r,o} S) := {D | ∃ B ∈ Z, ∃ h : B.Valid, D = B.datum h}

private theorem recursion (step : ∀ A ∈ Z, 1 < A.copies.card → A.Step Z)
    (valid : ∀ A ∈ Z, A.Valid) : ScalarDatum.Recursion (dataSet Z) where
  independent := by
    rintro _ ⟨A,hA,hv,rfl⟩ h
    exact (step A hA h).independent
  twist := by
    rintro _ ⟨A,hA,hv,rfl⟩ h he
    obtain ⟨T⟩ := (step A hA h).twist he
    exact ⟨T.tests, T.target, ⟨T.right⟩⟩
  split := by
    rintro _ ⟨A,hA,hv,rfl⟩ h
    change 1 < A.copies.card at h
    have H := step A hA h
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < A.copies.card by omega)
    have eq : (A.copies.filter fun l => e j l ≠ 0) = {j} := by
      ext l
      by_cases hl : l = j <;> simp [e, hl, hj]
    obtain ⟨y, _, n, hn, m, hm, ⟨T⟩⟩ := H.split (e j) (by rw [eq, Finset.card_singleton])
    exact ⟨j, hj, y, _, ⟨n, hn, valid n hn, rfl⟩, _, ⟨m, hm, valid m hm, rfl⟩,
      (T.diagram (valid n hn) (valid m hm) H.sourceIndependent H.component).comparison⟩

end StarJacquetFactor

theorem starFactorDiagrams : StarFactorDiagramsStatement.{u,v,w,i,g,r,o,t,z} := by
  intro hb hs C S Z step
  have valid := StarJacquetFactor.normalizedFamily hb hs step
  refine ⟨valid, StarJacquetFactor.dataSet Z, StarJacquetFactor.recursion step valid, ?_⟩
  rintro P Q L M U F s a copies x y hi ht ⟨n,hn,m,hm,⟨T⟩⟩
  exact ⟨_, ⟨n, hn, valid n hn, rfl⟩, _, ⟨m, hm, valid m hm, rfl⟩,
    ⟨T.diagram (valid n hn) (valid m hm) hi ht⟩⟩

end Langlands.Endoscopy.CoTempered
