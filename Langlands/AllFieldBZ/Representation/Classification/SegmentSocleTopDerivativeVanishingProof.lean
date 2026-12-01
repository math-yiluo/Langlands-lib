import Langlands.AllFieldBZ.Representation.Classification.SegmentFullJacquetProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleTopDerivativeVanishingStatement
import Langlands.AllFieldBZ.Representation.Derivative.CuspidalProductDetectedConstituent
import Langlands.AllFieldBZ.Representation.Derivative.OrderedCuspidalProductNondegeneracyProof

/-! Top derivative vanishing for the increasing segment socle. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

open CategoryTheory

namespace Langlands.AllFieldBZ.Classification

open Langlands.GeneralLinear LocalFieldPackage.TopologicalData
open Langlands.Classification (IsIrreducibleSubrepresentation IsIrreducibleQuotient)
open Langlands.AllFieldBZ.Derivative Langlands.AllFieldBZ.Classification.SegmentFullJacquet
open Langlands.Derivative.LevelCalculus

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

private theorem nontrivial_top_of_ordered_embedding (n : ℕ) (hn : 0 < n)
    (B : BlockShape n)
    (A : letI := T.topology
      ∀ i, SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := B.size i))
    (hA : Derivative.OrderedCuspidalProductNondegeneracy.Ordered T B A)
    (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier _ T.topology) :
    letI := T.topology
    ∀ π : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier),
      IsIrreducibleSubrepresentation
        ((T.normalizedProductInductionFunctor B).obj fun i => (A i).obj).representation
        π.representation →
      Nontrivial ((generalLinearDerivative T ψ n n le_rfl).obj π) := by
  let := T.topology
  cases n with
  | zero => omega
  | succ n =>
    intro π ⟨hπ, j, hj⟩
    let R := generalLinearRestriction.{uF,max uF uV} T n
    let f := R.map (SmoothRep.ofHom j)
    have hf : Function.Injective (SmoothRep.hom f) := hj
    let : Nontrivial (R.obj π) :=
      Langlands.Classification.SupercuspidalTopDerivative.nontrivial_of_isIrreducible
        π.representation hπ
    let D := mirabolicDerivativeOfOrder.{uF,max uF uV} T ψ n (n + 1) ⟨Nat.succ_pos n, le_rfl⟩
    have hD : Nontrivial (D.obj (SmoothRep.subrepresentation _ (SmoothRep.hom f).range)) :=
      orderedCuspidalProductNoDegenerateSubmodules.{uF,uV} F T ψ n B A hA _
        (range_ne_bot f hf)
    rw [RestrictionBridge.generalLinearDerivative_succ_obj_eq T ψ le_rfl ⟨Nat.succ_pos n, le_rfl⟩]
    exact (SmoothRep.equivOfIso (D.mapIso (isoRange f hf))).symm.injective.nontrivial

private theorem decreasing_order (Δ : Segment.{uV,uF} T)
    (A : letI := T.topology; SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := Δ.rank))
    (hA : Δ.base.IsRepresentedBy A) :
    Derivative.OrderedCuspidalProductNondegeneracy.Ordered T
      (BlockShape.uniform Δ.length Δ.rank Δ.rank_pos)
      (fun i => T.segmentFactor Δ A i.rev) := by
  let := T.topology
  intro i j hij he
  have hc : (T.segmentFactor Δ A j.rev).isoClass =
      T.supercuspidalClassRealPowerTwist Δ.rank 1 (T.segmentFactor Δ A i.rev).isoClass :=
    eq_of_heq (Sigma.mk.inj_iff.mp he).2
  rw [T.segmentFactor_isRepresentedBy Δ hA j.rev, T.segmentFactor_isRepresentedBy Δ hA i.rev] at hc
  have hm : Δ.member j.rev = (Δ.member i.rev).twist 1 :=
    congrArg (CuspidalDatum.mk Δ.rank Δ.rank_pos) hc
  have hnext : (Δ.member i.rev).twist 1 = Δ.member ((i.rev : ℕ) + 1) := by
    simp only [Segment.member, CuspidalDatum.twist_twist, Nat.cast_add, Nat.cast_one]
    rw [add_comm]
  have hIndex := segment_member_injective T Δ (hm.trans hnext)
  simp only [Fin.val_rev, Fin.lt_def] at hIndex hij
  have hi := i.isLt
  have hj := j.isLt
  omega

private theorem endpoints_inequivalent (Δ : Segment.{uV,uF} T) (hΔ : 2 ≤ Δ.length)
    (A : letI := T.topology; SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := Δ.rank))
    (hA : Δ.base.IsRepresentedBy A) :
    letI := T.topology
    ∀ (Z S : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier)),
      IsIrreducibleSubrepresentation (T.segmentInduced Δ A).representation Z.representation →
      IsIrreducibleQuotient (T.segmentInduced Δ A).representation S.representation →
      ¬ Nonempty (Z.representation.Equiv S.representation) := by
  let := T.topology
  intro Z S hZ hS ⟨e⟩
  let B := BlockShape.uniform Δ.length Δ.rank Δ.rank_pos
  let p : Equiv.Perm (Fin Δ.length) := 1
  let q : Equiv.Perm (Fin Δ.length) := Fin.revPerm
  let X := FiniteTensor.externalSmoothObject (twistedFactors T A p)
  let Y := FiniteTensor.externalSmoothObject (twistedFactors T A q)
  have hFull := segmentFullJacquet.{uF,uV} F T
  obtain ⟨eZ⟩ := (hFull Δ A Z hA).1 hZ
  obtain ⟨eS⟩ := (hFull Δ A S hA).2 hS
  let eJ := SmoothRep.equivOfIso ((T.normalizedJacquetFunctor B).mapIso (SmoothRep.mkIso e))
  let E : X.representation.Equiv Y.representation := (eZ.symm.trans eJ).trans eS
  -- An equivalence preserves the action of the separating scalar on a nonzero vector.
  obtain ⟨ω, hw⟩ := exists_hasScalarCharacter T A
  let z := separatingScalar F T Δ.length Δ.rank Δ.rank_pos
  have hX := (tensor_irreducible_cuspidal T Δ.length_pos Δ.rank_pos A p).1
  obtain ⟨x, hx⟩ := CentralEigenspaceSplitting.exists_ne_zero_of_isIrreducible hX
  have hs : segmentScalar T ω Δ.rank Δ.length p.symm =
      segmentScalar T ω Δ.rank Δ.length q.symm := by
    apply smul_left_injective ℂ hx
    exact (tensor_scalar T Δ.rank_pos A ω hw p x).symm.trans
      (CentralEigenspaceSplitting.apply_eq_smul_of_equiv E z _
        (tensor_scalar T Δ.rank_pos A ω hw q) x)
  have hsymm : p.symm = q.symm := segmentScalar_injective T ω Δ.rank_pos Δ.length hs
  have hperm : p = q := congrArg Equiv.symm hsymm
  have hp := congrArg (fun e' : Equiv.Perm (Fin Δ.length) =>
    (e' ⟨0, Δ.length_pos⟩ : ℕ)) hperm
  change 0 = (⟨0, Δ.length_pos⟩ : Fin Δ.length).rev.val at hp
  simp only [Fin.val_rev] at hp
  omega

private theorem subsingleton_of_derivative_line
    (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier _ T.topology) (n : ℕ) :
    letI := T.topology
    ∀ (Z P S : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier))
      (j : Z ⟶ P) (q : P ⟶ S),
      Function.Injective (SmoothRep.hom j) →
      Function.Surjective (SmoothRep.hom q) → j ≫ q = 0 →
      let D := generalLinearDerivative.{uF,max uF uV} T ψ n n le_rfl
      Module.finrank ℂ (D.obj P) = 1 → Nontrivial (D.obj S) → Subsingleton (D.obj Z) := by
  let := T.topology
  intro Z P S j q hj hq hzero D hP hS
  have hD : Langlands.Derivative.Mirabolic.MapsShortExactIntertwiners D :=
    generalLinearDerivativeExactness F T ψ n n le_rfl
  have hj' := map_injective_of_exact hD j hj
  have hq' := map_surjective_of_exact hD q hq
  let : (D.obj P).IsIrreducible := ExactFunctorIrreducibility.isIrreducible_of_finrank_eq_one _ hP
  have hq0 : SmoothRep.hom (D.map q) ≠ 0 := by
    obtain ⟨s, hs⟩ := exists_ne (0 : D.obj S)
    obtain ⟨v, rfl⟩ := hq' s
    exact fun h => hs (by rw [h]; rfl)
  have hq_injective :=
    (Representation.IsIrreducible.injective_or_eq_zero (SmoothRep.hom (D.map q))).resolve_right hq0
  let := ExactFunctorIrreducibility.preservesZero_of_exact D hD
  have hz : D.map j ≫ D.map q = 0 := by rw [← D.map_comp, hzero, D.map_zero]
  have hzero' (x : D.obj Z) : SmoothRep.hom (D.map q) (SmoothRep.hom (D.map j) x) = 0 :=
    congrArg (fun f : D.obj Z ⟶ D.obj S => SmoothRep.hom f x) hz
  exact ⟨fun x y => hj' (hq_injective ((hzero' x).trans (hzero' y).symm))⟩

/-- The reversed product makes the special head nondegenerate. Exactness
then forces the distinct increasing socle to have zero top derivative. -/
theorem segmentSocleTopDerivativeVanishing : SegmentSocleTopDerivativeVanishingStatement.{uF,uV} := by
  intro F T
  let := T.topology
  intro ψ Δ Z hΔ hZ
  obtain ⟨A, hA, hZ⟩ := hZ
  obtain ⟨S, hS⟩ := segmentHeadExistence.{uF,uV} T Δ
  have hEnds := segmentOppositeEndpoints.{uF,uV} T Δ A hA S
  obtain ⟨hSirr, jS, hjS, _⟩ := hEnds.2.mp hS
  obtain ⟨A', hA', hS'⟩ := hS
  have hHead := hS'.of_equiv (SmoothRep.equivOfIso (T.segmentInducedIsoOfRepresented Δ hA' hA))
  obtain ⟨hZirr, j, hj, _⟩ := hZ
  obtain ⟨_, q, hq, _⟩ := hHead
  let B := BlockShape.uniform Δ.length Δ.rank Δ.rank_pos
  let D := generalLinearDerivative.{uF,max uF uV} T ψ Δ.degree Δ.degree le_rfl
  let P := T.segmentInduced Δ A
  have hSnon : Nontrivial (D.obj S) :=
    nontrivial_top_of_ordered_embedding T Δ.degree Δ.degree_pos B _
      (decreasing_order T Δ A hA) ψ S ⟨hSirr, jS, hjS⟩
  have hPline : Module.finrank ℂ (D.obj P) = 1 :=
    (cuspidalProductTopDerivativeLineEquiv T ψ Δ.degree_pos B (T.segmentFactor Δ A)).finrank_eq.trans
      (Module.finrank_self ℂ)
  have hnot := endpoints_inequivalent T Δ hΔ A hA Z S ⟨hZirr, j, hj⟩ ⟨hSirr, q, hq⟩
  have hjq : q.comp j = 0 := by
    let := hZirr
    let := hSirr
    by_contra h
    exact hnot ⟨(q.comp j).ofBijective
      ⟨(Representation.IsIrreducible.injective_or_eq_zero (q.comp j)).resolve_right h,
        (Representation.IsIrreducible.surjective_or_eq_zero (q.comp j)).resolve_right h⟩⟩
  exact subsingleton_of_derivative_line T ψ Δ.degree Z P S (SmoothRep.ofHom j) (SmoothRep.ofHom q)
    hj hq (congrArg SmoothRep.ofHom hjq) hPline hSnon

end Langlands.AllFieldBZ.Classification
