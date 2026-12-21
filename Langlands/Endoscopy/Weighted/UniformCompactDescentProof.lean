import Langlands.Endoscopy.Weighted.UniformCompactDescent
import Langlands.Endoscopy.Weighted.LaurentCompactDescentProof
import Langlands.Endoscopy.Weighted.RankUniformTransferProof

/-! # Bounding all the covered comparisons by the ambient rank -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection GeometricLie RootInduction ValuativeRel Langlands.Ngo.Nonstandard

attribute [local instance] LocalField.Laurent.valuativeRel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

private theorem lattice_ranks (D : BasedDatum) : Module.finrank ℤ D.X = Module.finrank ℤ D.Y := by
  classical
  exact (D.datum.toLinearMap.toPerfPair.trans
    (Module.Free.chooseBasis ℤ D.Y).toDualEquiv.symm).finrank_eq

/-- Only the first cocharacter injection and the placement of the Levi
are needed. The rational pullback gives the second bound. -/
theorem CompactLieData.pair_ranks.{t,u,v,w,a,b,i,j,k}
    {E : Type t} [Field E] [ValuativeRel E] {U : ModelField E} {p : ℕ}
    (P : CompactLieData.{t,u,v,w,a,b,i,j,k} U p) {N : ℕ} (hN : Module.finrank ℤ P.D.X ≤ N)
    (x : P.X.Common) :
    Module.finrank ℤ (P.pair x).first.X ≤ N ∧ Module.finrank ℤ (P.pair x).second.X ≤ N := by
  have ha : Module.finrank ℤ (P.pair x).first.X ≤ N := calc
    _ = Module.finrank ℤ (P.pair x).first.Y := lattice_ranks _
    _ ≤ Module.finrank ℤ P.C.Mε.datum.Y := LinearMap.finrank_le_finrank_of_injective
      (f := (P.pair x).coroots.e₁.toIntLinearMap) (P.pair x).coroots.inj₁
    _ ≤ Module.finrank ℤ P.D.Y := LinearMap.finrank_le_finrank_of_surjective
      (f := P.C.Mε.placement.characters.toIntLinearMap) P.C.Mε.placement.onto
    _ = Module.finrank ℤ P.D.X := (lattice_ranks _).symm
    _ ≤ N := hN
  refine ⟨ha, ?_⟩
  have hr := (P.pair x).ψ.pull.finrank_eq
  change Module.finrank ℚ (TensorProduct ℤ ℚ (P.pair x).second.X) =
    Module.finrank ℚ (TensorProduct ℤ ℚ (P.pair x).first.X) at hr
  rw [Module.finrank_baseChange, Module.finrank_baseChange] at hr
  exact hr.le.trans ha

/-- An individual regular equation only requires the rank tests together
with the lattice and splitting conditions at the given prime. -/
theorem CompactLieData.LaurentAt.regular_of_rank.{t,u,v,w,a,b,i,j,k,r}
    {E : Type t} [Field E] [ValuativeRel E] {U : ModelField E} {p : ℕ}
    {P : CompactLieData.{t,u,v,w,a,b,i,j,k} U p} {x : P.X.Common} {N : ℕ}
    (hx : CompactLieData.LaurentAt.{t,u,v,w,a,b,i,j,k,r} P x)
    (hN : Module.finrank ℤ P.D.X ≤ N)
    (h2 : 2 < ringChar (LocalField.ResidueField U.F))
    (hg : WaldspurgerGood N (ringChar (LocalField.ResidueField U.F)))
    (hΓ : ¬ ringChar (LocalField.ResidueField U.F) ∣ Nat.card P.Γ)
    (hc : (P.pair x).ψ.LatticeCompatible (ringChar (LocalField.ResidueField U.F)))
    (H : WeightedFacetIndependenceStatement.{0,0,0,0,t,t,t,r}) :
    PairedRegularIdentity (P.pair x).M P.π (P.pair x).j (P.values x).first (P.values x).second := by
  obtain ⟨V, _, _, _, e, X, Y, hd, he, hX, hY, hA, hB, hsrc, hpair, hx₁, hx₂⟩ := hx
  let R := ComparisonFields.laurent P.π
  obtain ⟨hchar, hp⟩ := ComparisonFields.laurent_char (LocalField.ResidueField U.F)
  let : Fact (ringChar (LocalField.ResidueField U.F)).Prime := ⟨hp⟩
  let : CharP (LaurentSeries (LocalField.ResidueField U.F)) (ringChar (LocalField.ResidueField U.F)) := by
    rw [← hchar]
    infer_instance
  obtain ⟨ha, hb⟩ := P.pair_ranks hN x
  obtain ⟨L, hL, hu, -⟩ := hA.exists_family
    (fun h => hg.groupGoodAt ha (P.pair x).ρ.first (dvd_mul_of_dvd_left h _)) hΓ hd
  obtain ⟨W, hW, hw, -⟩ := hB.exists_family
    (fun h => hg.groupGoodAt hb (P.pair x).ρ.second (dvd_mul_of_dvd_left h _)) hΓ
    (hd.paired (P.pair x).M)
  obtain ⟨-, good, ht⟩ := rankUniformTransfer.{0,0,0,0,0,0,0,t,t,t,r} (P.pair x).M N
    (LocalField.ResidueField U.F) P.π (LaurentSeries (LocalField.ResidueField U.F))
    R.first.frame.card R.second.frame.card ha hb h2 hg hc
  obtain ⟨-, -, J, J', -, -, hm, ht'⟩ := ht R
  obtain ⟨m, n, μ, ν, hgraph, hp', -, -, -, -, hs, -, hc'⟩ := ht' X Y L W
  have hj : (P.pair x).j = J := Equiv.ext fun q => (hgraph q).graph (P.pair x).transport
  have hreg := (hsrc (L.withMeasures μ) (W.withMeasures ν) hL hW).regular good he
    ((L.withMeasures_unramified μ).mpr hu) ((W.withMeasures_unramified ν).mpr hw)
    ToralIntegral.toralIntegralStatement J' hm.2.1 (fun q => hp' q.val)
  have match_eq := hc' hL.symm hW.symm hX hY hu hw H H
  obtain ⟨c, -, scale⟩ := hs
  intro q
  change (P.first x q).value = _ * (P.second x ((P.pair x).j q)).value
  rw [(hx₁ q).value_eq, (hx₂ _).value_eq, hj]
  obtain ⟨z, hqz, -⟩ := hm.2.2.2.2.1 q
  obtain ⟨h₁, h₂⟩ := match_eq q z hqz
  have hpair' : q.Integral → PairedAt (P.pair x).M X Y q (J q) := by
    rw [← hj]
    exact fun hi => hpair ⟨q, hi⟩
  rw [(scale q hpair').1, (scale q hpair').2, h₁, h₂, hreg z, mul_left_comm]

/-- The same cutoff works even if the index set and isogenies vary. -/
theorem uniformCompactDescent.{t,u,v,w,a,b,i,j,k,r} {E : Type t} [Field E] [ValuativeRel E]
    (U : ModelField E) [CharZero U.F] [CharP (IsLocalRing.ResidueField (valuation E).integer)
      (ringChar (LocalField.ResidueField U.F))]
    (P : CompactLieData.{t,u,v,w,a,b,i,j,k} U (ringChar (LocalField.ResidueField U.F))) (N : ℕ) :
    UniformCompactDescentStatement.{t,u,v,w,a,b,i,j,k,r} U P N := by
  intro hN
  refine ⟨P.pair_ranks hN, ?_⟩
  intro hlt hΓ hc hx H
  obtain ⟨h2, hbound⟩ := max_lt_iff.mp hlt
  have hp := (ComparisonFields.laurent_char (LocalField.ResidueField U.F)).2
  have hg : WaldspurgerGood N (ringChar (LocalField.ResidueField U.F)) := by
    refine ⟨hp, ?_, fun _ _ hn A => rootPrimeTests_of_lt hn hbound A⟩
    unfold eventualBound at hbound
    omega
  have hns : P.nonstandard := fun x => (hx x).regular_of_rank hN h2 hg hΓ (hc x) H
  have hpr := P.projected hp descentProjection
  obtain ⟨hj, hratio, hsum⟩ := inducedPairs P.X P.C P.spaces P.π P.pair P.values P.sI P.sJ
    (fun x => (hpr x).1) (fun x => (hpr x).2) hns
  exact ⟨hns, hj, hratio, hsum, fun hs => (P.ordinary_eq hs).trans (hsum.trans P.innerValues.sum_eq)⟩

end Langlands.Endoscopy.Weighted
