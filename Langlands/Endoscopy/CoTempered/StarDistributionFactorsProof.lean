import Langlands.Endoscopy.CoTempered.StarDistributionFactors

/-! # Recovering the final pairing by the highest derivative

The ordinary transfer takes values in functions on tests. Simultaneous descent
provides one operator on those functions for both the ambient evaluations and
the bilinear pairing. Its highest divided power realizes the final pairing as
an ambient evaluation, so the conditional target formula applies.
-/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet ECR ECR.DerivativeRank ECR.Spectrum
open scoped Classical
universe u v w i g r o t z
variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}

open StarDistributionFactors StarDistributionDescent

namespace StarJacquetFactor
variable (B : StarJacquetFactor.{u,v,w,i,g,r,o,t,z} S)

/-- The twisted calculation of a factor, with the next rank read in all of `B.U`. -/
private def twisted := B.A.diagram B.start B.finish (Function.Embedding.refl B.U)
  B.copies.card B.ε _ _ rfl rfl B.top B.above

/-- The ordinary divided power one order higher kills the stable source packet. -/
private theorem vanishing : divided (complexEnd B.F) (B.copies.card+1) (packet B.src B.L) = 0 := by
  have h := congrArg (fun v : B.A.stable => (v : B.U →₀ ℂ)) B.twisted.stable_above
  change (B.A.stable.subtype (divided ((complexEnd B.F).restrict B.A.invariant)
    (B.copies.card+1) ⟨packet B.src B.L, B.start⟩)) = 0 at h
  rw [divided, LinearMap.smul_apply, Module.End.pow_restrict, map_smul,
    Submodule.subtype_apply, LinearMap.coe_restrict_apply] at h
  exact h

/-- The ordinary derivative of the stable source packet, read in the target rank. -/
private theorem stableSum : ∑ a, B.D (B.L.label a) = B.ε • B.M.packetVector 0 := by
  rw [← B.twisted.read_top, B.twisted.stable_top, map_smul, B.twisted.read_finish]

/-- The scalar datum of a normalized factor, with scalar one. -/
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

/-- The twisted calculation of a normalized factor, restated with scalar one. -/
private def normalized (h : B.Valid) := B.A.diagram B.start B.finish (Function.Embedding.refl B.U)
  B.copies.card 1 _ _ rfl rfl (by rw [B.top, h.1]) B.above

/-- The stable side on the stable subspace of a normalized factor. -/
private def side (h : B.Valid) : StableSide (B.datum h) :=
  TwistedJacquet.side (N := B.datum h) (B.normalized h)

/-- The finish of the normalized side is the packet used by the endpoint tests. -/
private theorem finish_eq (h : B.Valid) : (B.side h).finish =
    (⟨packet B.tgt B.M, B.finish⟩ : B.A.stable) :=
  TwistedJacquet.side_finish (N := B.datum h) (B.normalized h)

end StarJacquetFactor

/-- A linear map intertwining two operators intertwines their divided powers. -/
private theorem intertwine {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y]
    [Module ℂ Y] {E : X →ₗ[ℂ] Y} {J : Module.End ℂ X} {K : Module.End ℂ Y}
    (h : ∀ x, K (E x) = E (J x)) (k : ℕ) (x : X) :
    divided K k (E x) = E (divided J k x) := by
  have he : (K ^ k) (E x) = E ((J ^ k) x) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [pow_succ', Module.End.mul_apply, ih, h]
  rw [divided, divided, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, he]

/-- A transfer between two normalized factors gives a Jacquet diagram on the
complex functions on tests. The output is a linear left inverse of evaluation
followed by projection to the target rank. -/
private theorem StarDistributionFactors.Transfer.diagram
    (desc : StarDistributionDescentStatement.{t,t,t,t})
    {P Q : ECR.Parameter.{u,v,w,i} C} {L : PacketAt.{u,v,w,i,g,r,o} S P}
    {M : PacketAt.{u,v,w,i,g,r,o} S Q} {U : Type t} {F : Module.End ℕ (U →₀ ℕ)}
    {s : S.Irr P.group ↪ U} {a : S.Irr Q.group ↪ U} {copies : Finset P.I}
    {x : A P.I} {y : A Q.I} {n m : StarJacquetFactor.{u,v,w,i,g,r,o,t,z} S}
    (B : Transfer L M F s a copies x y n m) (hn : n.Valid) (hm : m.Valid)
    : Nonempty (S.JacquetDiagram.{u,v,w,i,g,r,o,t,i} L M (coeff F copies.card s a)
        copies x y (n.datum hn) (m.datum hm)) := by
  let E := LinearMap.pi B.eval
  let T : (n.side hn).V →ₗ[ℂ] (m.side hm).V →ₗ[ℂ] B.R → ℂ :=
    tensor (X := ↥n.A.stable) (Y := ↥m.A.stable) B.pair
  obtain ⟨K,hK,hT⟩ := desc (X := ↥n.A.stable) (Y := ↥m.A.stable) B.descent
  obtain ⟨r,hr⟩ := E.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr B.separates)
  have retract (v) : r (E v) = v := LinearMap.congr_fun hr v
  let v := ∑ i, L.pairing i (P.family.centralRelations.mkQ x) • Finsupp.single (s (L.label i)) (1 : ℂ)
  have source : T (n.side hn).start (m.side hm).start = E v := funext B.source
  have orders : copies.card = n.copies.card + m.copies.card := by
    rw [B.negative, B.positive, add_comm]
    exact (Finset.card_filter_add_card_filter_not (s := copies) (fun j => x j = 0)).symm
  -- This puts the final pair in the image of E before applying the chosen left inverse.
  have final : T (n.side hn).finish (m.side hm).finish = E (divided (complexEnd F) copies.card v) := by
    rw [← intertwine hK, orders, ← source]
    have compat : DividedTransfer.Compatible (n.side hn).J (m.side hm).J K T := hT
    have top := compat.highest (n.side hn).above (m.side hm).above
    rw [(n.side hn).highest, (m.side hm).highest] at top
    simpa only [StarJacquetFactor.datum, one_smul] using! top.symm
  refine ⟨{
    negative := B.negative
    positive := B.positive
    first := n.side hn
    second := m.side hm
    W := B.R → ℂ
    J := K
    input := fun p => E (Finsupp.single (s p) 1)
    output := (Finsupp.lcomapDomain a a.injective).comp r
    derivative := ?_
    transfer := T
    compatible := hT
    source := ?_
    target := ?_ }⟩
  · intro i
    rw [LinearMap.comp_apply, intertwine hK, retract]
    exact project_divided F s a _ _
  · rw [source]
    simp only [v, map_sum, map_smul]
  · intro f hf
    rw [LinearMap.comp_apply, final, retract]
    rw [n.finish_eq hn, m.finish_eq hm] at final
    exact B.target _ (congrFun final) f hf

namespace StarDistributionFactors
variable {B : StarJacquetFactor.{u,v,w,i,g,r,o,t,z} S}
    {Z : Set (StarJacquetFactor.{u,v,w,i,g,r,o,t,z} S)}

/-- For equal determinants the twist comparison extends the identity from supported
tests to all tests. Independence then gives equality of formal vectors. -/
private theorem Step.vector (h : Step B Z) {x : Packet.A B.P.I} {y : Packet.A B.Q.I}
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

/-- Every factor of the family is normalized, by strong induction on its order. -/
private theorem normalizedFamily (hb : StarDerivativeBoundStatement.{t,r,i,o})
    (hs : StarSplitDerivativeStatement.{t,r,r,i,i,o,o})
    (desc : StarDistributionDescentStatement.{t,t,t,t})
    (step : ∀ A ∈ Z, 1 < A.copies.card → Step A Z) (A : StarJacquetFactor S) (hA : A ∈ Z) :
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
    obtain ⟨diag⟩ := T.diagram desc nv mv
    have H := diag.comparison
    refine ⟨_, h.vector hd ?_⟩
    intro f hf
    simpa only [StarJacquetFactor.datum, one_mul] using H.compare f hf

/-- The scalar data of the normalized factors of the family. -/
private def dataSet (Z : Set (StarJacquetFactor.{u,v,w,i,g,r,o,t,z} S)) :
    Set (ScalarDatum.{u,v,w,i,g,r,o} S) := {D | ∃ B ∈ Z, ∃ h : B.Valid, D = B.datum h}

/-- The scalar data satisfy the recursion, splitting at any selected copy. -/
private theorem recursion (desc : StarDistributionDescentStatement.{t,t,t,t})
    (step : ∀ A ∈ Z, 1 < A.copies.card → Step A Z)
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
    obtain ⟨diag⟩ := T.diagram desc (valid n hn) (valid m hm)
    exact ⟨j, hj, y, _, ⟨n, hn, valid n hn, rfl⟩, _, ⟨m, hm, valid m hm, rfl⟩,
      diag.comparison⟩

end StarDistributionFactors

/-- Simultaneous descent and the highest Jacquet identity reduce the ordinary
transfers on test functions to Jacquet diagrams with normalized factors. -/
theorem starDistributionFactors : StarDistributionFactorsStatement.{u,v,w,i,g,r,o,t,z} := by
  intro desc hb hs C S Z step
  have valid := StarDistributionFactors.normalizedFamily hb hs desc step
  refine ⟨valid, StarDistributionFactors.dataSet Z, StarDistributionFactors.recursion desc step valid, ?_⟩
  rintro P Q L M U F s a copies x y ⟨n,hn,m,hm,⟨T⟩⟩
  exact ⟨_, ⟨n, hn, valid n hn, rfl⟩, _, ⟨m, hm, valid m hm, rfl⟩,
    T.diagram desc (valid n hn) (valid m hm)⟩

end Langlands.Endoscopy.CoTempered
