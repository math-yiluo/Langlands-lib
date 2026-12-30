import Langlands.Stabilization.Geometric.OrdinaryStableRows
import Langlands.Stabilization.Geometric.OrdinaryLevelInductionProof
import Langlands.Stabilization.Geometric.OrdinaryLevelsProof
import Langlands.Stabilization.Geometric.GeometricCorollarySupportProof

/-! # Restricting the unit coefficient and extending the stable formula by zero -/

noncomputable section

open Langlands.Global Filter
open scoped Classical

namespace Langlands.Stabilization.Geometric

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]

namespace OrbitalLevis.Level

variable {B : CoefficientCase.{0,0,0,0} F} {L : OrbitalLevis B}
    {S : Finset (Place F)} (X : L.Level S)

private theorem mem_of_bEll_ne_zero (q : B.G.toMultipleGroup.IsQuasiSplit)
    (hc : X.full.C.EllipticInputs) : ∀ x, X.full.C.bEll q x ≠ 0 → x ∈ X.full.C.ΔEell := by
  obtain ⟨_, _, _, _, _, _, hsupport⟩ := coefficientRecursion X.full.C
  exact (hsupport hc).1

/-- Every nonzero coefficient in the unit term already has a stable bounded factor. -/
private theorem restrict_unit (q : B.G.toMultipleGroup.IsQuasiSplit) (δ : B.D.ΔE)
    (hc : X.full.C.EllipticInputs) (hg : X.full.C.EllipticComparison)
    (ha : ∀ l, X.full.I.productE δ l ∈ X.full.C.ΔEell →
      X.full.D.admissibleΔE (X.full.I.productE δ l))
    (hs : ∀ l, X.full.I.productE δ l ∈ X.full.D.Δ → l ∈ X.full.I.stableClasses) :
    X.fullStableRow q δ = X.stableUnitRow q δ := by
  unfold fullStableRow GlobalCentralTorus.UnramifiedProduct.Indexed.bEllS stableUnitRow
  rw [finsum_mem_def, finsum_mem_def]
  refine finsum_congr fun l => ?_
  by_cases hz : X.full.C.bEll q (X.full.I.productE δ l) = 0
  · simp [Set.indicator, hz]
  have hm := X.mem_of_bEll_ne_zero q hc _ hz
  have hd : X.full.I.productE δ l ∈ X.full.C.Δell := by
    by_contra hn
    exact hz (hg.2 q _ hm (ha _ hm) hn)
  have he : l ∈ X.full.I.endoscopicStableClasses X.full.C := ⟨δ, hm⟩
  have hl : l ∈ X.full.I.stableEllipticClasses X.full.C := ⟨he, hs _ hd.2⟩
  rw [Set.indicator_of_mem he, Set.indicator_of_mem hl]

/-- Outside the extended domain the preimage condition kills the unit term and
membership in the stable domain fails for every proper Levi term. -/
private theorem outside (q : B.G.toMultipleGroup.IsQuasiSplit) (δ : B.D.ΔE)
    (W : L.WeylOrders) (hM : ∀ j, (L.levi j).M.G.toMultipleGroup.IsQuasiSplit)
    (sM : ∀ j, (X.sub j).I.Stable → ℂ)
    (hc : X.full.C.EllipticInputs) (hp : X.full.I.stablePreimage X.full.C ⊆ L.ΔE)
    (hr : ∀ j, (L.levi j).RestrictionLaws) (hn : δ ∉ L.ΔE) :
    X.stableUnitRow q δ + X.properStableRow W hM sM δ = 0 := by
  have hz (l) : X.full.C.bEll q (X.full.I.productE δ l) = 0 := by
    by_contra h
    exact hn (hp ⟨l, X.mem_of_bEll_ne_zero q hc _ h⟩)
  have hx : δ ∉ L.Δ := by
    rw [(orbitalSupport L).2.2.1 hr]
    exact fun h => hn h.1
  simp [stableUnitRow, hz, properStableRow, stableTerm, hx]

end OrbitalLevis.Level

/-- One level threshold suffices for all coordinates on each semisimple part. -/
theorem ordinaryStableRows : OrdinaryStableRowsStatement := by
  intro F _ _ _ A H U D R Q localInputs closed i hi hV hp hg hs q
  obtain ⟨J, hj, hf, hprime⟩ := ordinaryLevelInduction H R Q localInputs closed i hi
  have h₁ := hprime hp hg
  refine ⟨h₁, ?_⟩
  obtain ⟨_, _, _, _, hpart⟩ := h₁
  intro p
  refine ⟨?_, ((hpart p).2 q).2⟩
  obtain ⟨hsupp, hlevels⟩ := ((ordinaryLevels A H).2.2 U).2 D
  obtain ⟨_, _, _, _, _, _, _, hcriteria⟩ := hlevels i
  have hcover := hcriteria.1.1
  have ha := (productAdmissibility (D.L i) (D.X i) (D.restriction i)
    i.val.D.weylFinite (fun _ => DistributionBasis.weylFinite _)
    (hp.mono fun _ h hv => ⟨(h hv).1, (h hv).2.1⟩)).2
  have hfin := discreteIndices_part (U.problem i) i.val.D.B (D.L i).ΔE J.discrete p
  have hadm : ∀ᶠ S in atTop, ∀ d ∈ {d | (⟨p, d⟩ : i.val.D.ΔE) ∈ (D.L i).ΔE},
      ∀ h : i.val.V ⊆ S, ∀ l,
      (D.X i S h).full.I.productE ⟨p, d⟩ l ∈ (D.X i S h).full.C.ΔEell →
      (D.X i S h).full.D.admissibleΔE ((D.X i S h).full.I.productE ⟨p, d⟩ l) :=
    (eventually_all_finite hfin).mpr fun _ h => ha _ h
  -- The product preimage condition in ComparisonRows is independent of the test.
  obtain ⟨_, _, hrows⟩ := (localInputs i hi).data 0
  filter_upwards [hf.2 p, hadm, hsupp i, hg, hs, hrows] with S hfor had he ho hstable hrows'
  intro h d
  by_cases hm : (⟨p, d⟩ : i.val.D.ΔE) ∈ (D.L i).ΔE
  · have heq := ((hfor h).2 q d hm).1
    unfold OrbitalLevis.Level.StableFormulaAt at heq
    rw [hj, (D.X i S h).restrict_unit q _ (he h).1.1 (ho h).1 (had d hm h)
      (hstable h _)] at heq
    exact heq
  · obtain ⟨rows⟩ := hrows' h fun v hv => by
      have hv' := (Finset.mem_sdiff.mp hv).2
      exact Or.inl ⟨fun hr => hv' (hV (Finset.mem_union_left _ hr)),
        fun ht => hv' (hV (Finset.mem_union_right _ ht))⟩
    refine Eq.trans ?_ ((D.X i S h).outside q ⟨p, d⟩ (D.W i) (R.quasi i q) (R.sM i S h)
      (he h).1.1 rows.domains.fullΔ (D.restriction i) hm).symm
    by_contra hn
    exact hm (hcover.2.2 q ⟨p, d⟩ hn)

end Langlands.Stabilization.Geometric
