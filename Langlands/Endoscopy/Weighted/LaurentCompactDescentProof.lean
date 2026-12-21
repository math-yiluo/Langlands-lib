import Langlands.Endoscopy.Weighted.LaurentCompactDescent
import Langlands.Endoscopy.Weighted.PairedLaurentTransferProof
import Langlands.Endoscopy.Weighted.InducedPairsProof
import Langlands.Endoscopy.Weighted.CentralProjection.DescentProjectionProof

/-! # Simultaneous comparison of the covered Lie evaluations in compact descent -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection GeometricLie RootInduction ValuativeRel

attribute [local instance] LocalField.Laurent.valuativeRel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

theorem LieEvaluation.PresentsLocal.value_eq.{t,a,b,i,j,k,r}
    {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {L : LieEvaluation.{t,a,b,i,j,k} F}
    {Γ : Type} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
    {D : BasedDatum.{0,0,0}} {σ : Γ →* D.datum.Aut} {S : Set D.I} {h : IsLevi D σ S}
    {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D}
    {X : StableLieFamily h π e} {q : RegularParameter π σ S}
    (hl : L.PresentsLocal X q) : L.value = X.stable q :=
  L.value_eq hl

/-- A presentation at one common index suffices for the full regular
identity. The two supports vanish simultaneously outside the integral set. -/
theorem CompactLieData.LaurentAt.regular.{t,u,v,w,a,b,i,j,k,r}
    {E : Type t} [Field E] [ValuativeRel E] {U : ModelField E} {p : ℕ}
    {P : CompactLieData.{t,u,v,w,a,b,i,j,k} U p} {x : P.X.Common}
    (hx : CompactLieData.LaurentAt.{t,u,v,w,a,b,i,j,k,r} P x)
    (hlt : max (pairedPrimeBound (P.pair x).ψ) (Nat.card P.Γ) < ringChar (LocalField.ResidueField U.F))
    (H : WeightedFacetIndependenceStatement.{0,0,0,0,t,t,t,r})
    (hK : OrdinaryKernelStatement.{t}) (hT : ToralIntegralStatement.{t}) :
    PairedRegularIdentity (P.pair x).M P.π (P.pair x).j (P.values x).first (P.values x).second := by
  obtain ⟨V, _, _, _, e, X, Y, hd, he, hX, hY, hA, hB, hsrc, hpair, hx₁, hx₂⟩ := hx
  obtain ⟨-, L, N, μ, ν, -, -, J₀, J, hL, hN, -, -, -, -, hm, -, hgraph, -, -, -, -, -, -, hres⟩ :=
    pairedLaurentTransfer (P.pair x).M X Y hlt hd hX hY hA hB H H hK hT
  have hj : (P.pair x).j = J := Equiv.ext fun q => (hgraph q).graph (P.pair x).transport
  have hi (q : RegularParameter P.π (P.pair x).ρ.first (P.pair x).M.first) :
      q.Integral ↔ ((P.pair x).j q).Integral := by
    rw [hj]
    exact hm.2.1 q
  have horig := (hres he (hsrc L N hL hN)).2
  have hreg : PairedRegularIdentity (P.pair x).M P.π (P.pair x).j X.stable Y.stable := by
    apply (PairedRegularIdentity.iff_integral hi (fun _ => X.stable_zero hT)
      (fun _ => Y.stable_zero hT)).mpr
    exact fun q => horig _ _ (hpair q)
  intro q
  change (P.first x q).value = _ * (P.second x ((P.pair x).j q)).value
  rw [(hx₁ q).value_eq, (hx₂ _).value_eq]
  exact hreg q

/-- Apply the two central projections to the comparison at every common
index and sum the resulting weighted equalities. -/
theorem laurentCompactDescent.{t,u,v,w,a,b,i,j,k,r} {E : Type t} [Field E] [ValuativeRel E]
    (U : ModelField E) [CharZero U.F] [CharP (IsLocalRing.ResidueField (valuation E).integer)
      (ringChar (LocalField.ResidueField U.F))]
    (P : CompactLieData.{t,u,v,w,a,b,i,j,k} U (ringChar (LocalField.ResidueField U.F))) :
    LaurentCompactDescentStatement.{t,u,v,w,a,b,i,j,k,r} U P := by
  intro hlt hx H hK hT
  have hns : P.nonstandard := by
    intro x
    have hb := Finset.le_sup (f := fun y => pairedPrimeBound (P.pair y).ψ) (Finset.mem_univ x)
    exact (hx x).regular ((max_le_max hb (le_refl (Nat.card P.Γ))).trans_lt hlt) H hK hT
  have hp := (ComparisonFields.laurent_char (LocalField.ResidueField U.F)).2
  have hpr := P.projected hp descentProjection
  obtain ⟨hj, hratio, hsum⟩ := inducedPairs P.X P.C P.spaces P.π P.pair P.values P.sI P.sJ
    (fun x => (hpr x).1) (fun x => (hpr x).2) hns
  exact ⟨hns, hj, hratio, hsum, fun hs => (P.ordinary_eq hs).trans (hsum.trans P.innerValues.sum_eq)⟩

end Langlands.Endoscopy.Weighted
