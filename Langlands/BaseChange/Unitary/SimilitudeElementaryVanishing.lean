import Langlands.BaseChange.Unitary.SimilitudeSatakeExpansion
import Langlands.BaseChange.Unitary.SimilitudeIwahoriJacquetEquiv
import Langlands.Representation.Jacquet.ElementaryTraceProof

/-! # Vanishing of regular elementary traces without Iwahori invariants -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open PrincipalSeries MeasureTheory HarmonicAnalysis Shimura
open PrincipalSeries.CyclicBorelAction.NormComparison

namespace PrincipalSeries.BorelData

variable {G : Type*} [Group G] [TopologicalSpace G] (B : BorelData G)
  {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

/-- The compact torus has no nonzero fixed vector on the Jacquet module. -/
def HasZeroJacquetLevel : Prop :=
  Subsingleton (fixedVectors (Jacquet.action ρ B.borel.U B.borel.M B.borel.normalizes)
    B.torusLevel.subgroup)

variable [NonarchimedeanGroup G] [LocallyCompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  (hρ : IsAdmissible ρ) (hv : B.HasZeroJacquetLevel ρ)
  (hcomm : ∀ a ∈ B.borel.M, ∀ b ∈ B.borel.M, a * b = b * a)

private local instance vanishingHaar : B.levelHaar.IsHaarMeasure := by
  unfold levelHaar compactOpenHaar
  infer_instance

include hv hcomm in
theorem ordinaryTest_zero (t : B.borel.M)
    (hlevel : ∃ (L : CompactOpenLevel G) (Nbar : Subgroup G),
      Jacquet.IsElementaryTraceLevel B.level L B.borel.U B.borel.M Nbar t 1) :
    testValues B 1 (Character.distribution B.levelHaar ρ hρ) t = 0 := by
  obtain ⟨L, Nbar, hlev⟩ := hlevel
  have hopen := hlev.isOpen_elementarySupport
  have hsupp : IsElementarySupport B 1 t := by
    rw [IsElementarySupport, elementarySupport_eq_baseChange B hcomm]
    exact ⟨hopen, BaseChange.isCompact_elementarySupport _ _ _ _ B.borel.closed_M continuous_id⟩
  let tc : Subgroup.center B.borel.M := ⟨t, Subgroup.mem_center_iff.mpr fun g =>
    Subtype.ext (hcomm _ g.property _ t.property)⟩
  have he := Jacquet.elementaryTraceStatement B.levelHaar ρ hρ B.level L B.borel.U B.borel.M
    Nbar B.borel.closed_U B.borel.closed_M B.borel.normalizes tc hlev hopen
  let : Subsingleton (fixedVectors (Jacquet.action ρ B.borel.U B.borel.M B.borel.normalizes)
      (B.level.subgroup.comap B.borel.M.subtype)) := hv
  rw [testValues, dite_eq_left hsupp, elementaryTest_eq_baseChange B hcomm hsupp hopen, he.2,
    Subsingleton.elim (Jacquet.elementaryJacquetAction ρ B.borel.U B.borel.M B.borel.normalizes
      B.level.subgroup tc) 0, map_zero, mul_zero]

include hv hcomm in
theorem twistedTest_zero (σ : CyclicBorelAction B) (A : σ.Generator ρ)
    (hc : Continuous σ.automorphism) (t : B.borel.M)
    (hlevel : ∃ (L : CompactOpenLevel G) (Nbar : Subgroup G),
      Jacquet.IsElementaryTraceLevel B.level L B.borel.U B.borel.M Nbar t σ.automorphism ∧
      (∀ g, σ.automorphism g ∈ L.subgroup ↔ g ∈ L.subgroup) ∧
      (∀ g, σ.automorphism g ∈ Nbar ↔ g ∈ Nbar)) :
    testValues B σ.automorphism (twistedDistribution B.levelHaar ρ hρ A.op.toLinearMap) t = 0 := by
  obtain ⟨L, Nbar, hlev, hL, hNb⟩ := hlevel
  have hopen := hlev.isOpen_elementarySupport
  have hsupp : IsElementarySupport B σ.automorphism t := by
    rw [IsElementarySupport, elementarySupport_eq_baseChange B hcomm]
    exact ⟨hopen, BaseChange.isCompact_elementarySupport _ _ _ _ B.borel.closed_M hc⟩
  let tc : Subgroup.center B.borel.M := ⟨t, Subgroup.mem_center_iff.mpr fun g =>
    Subtype.ext (hcomm _ g.property _ t.property)⟩
  let E : ρ.Equiv (ρ.comp σ.automorphism.toMonoidHom) :=
    Representation.Equiv.mk A.op fun g => LinearMap.ext (A.intertwine g)
  have he := Jacquet.twistedElementaryTraceStatement B.levelHaar ρ hρ B.level L
    B.borel.U B.borel.M Nbar B.borel.closed_U B.borel.closed_M B.borel.normalizes tc σ.degree
    σ.automorphism E σ.degree_pos σ.period A.period hlev hL hNb hc σ.preserves_radical
    σ.preserves_torus σ.preserves_level hopen
  let : Subsingleton (fixedVectors (Jacquet.action ρ B.borel.U B.borel.M B.borel.normalizes)
      (B.level.subgroup.comap B.borel.M.subtype)) := hv
  rw [testValues, dite_eq_left hsupp, CyclicBorelAction.twistedElementaryTest_eq_baseChange hcomm hc hsupp hopen]
  exact he.2.trans (by rw [Subsingleton.elim (Jacquet.twistedElementaryJacquetAction ρ B.borel.U
    B.borel.M B.borel.normalizes B.level.subgroup E σ.preserves_radical σ.preserves_torus
      σ.preserves_level tc) 0, map_zero, mul_zero])

end PrincipalSeries.BorelData

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)
  {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem SimilitudeModel.zeroJacquetLevel_of_no_iwahori (ρ : Representation ℂ C.G V)
    (hρ : IsAdmissible ρ) (hv : fixedVectors ρ C.iwahori = ⊥) :
    C.principalSeriesBorel.HasZeroJacquetLevel ρ := by
  let : Subsingleton (fixedVectors ρ C.iwahori) := Submodule.subsingleton_iff_eq_bot.mpr hv
  exact (C.iwahoriJacquetEquiv ρ hρ).symm.injective.subsingleton

theorem SimilitudeModel.ordinaryTest_zero_of_no_iwahori (ρ : Representation ℂ C.G V)
    (hρ : IsAdmissible ρ) (hv : fixedVectors ρ C.iwahori = ⊥)
    {T : TorusCoordinates C.principalSeriesBorel} {R : RootData T}
    (hR : C.HasMatrixRootData T R (MonoidHom.id C.T) none)
    (t : C.principalSeriesBorel.borel.M) (ht : IsRegularTorusPoint R t) :
    testValues C.principalSeriesBorel 1 (Character.distribution C.normalizedHaar ρ hρ) t = 0 := by
  refine C.principalSeriesBorel.ordinaryTest_zero ρ hρ (C.zeroJacquetLevel_of_no_iwahori ρ hρ hv)
    (fun a ha b hb => (C.torus_commute ⟨a, ha⟩ ⟨b, hb⟩).eq) t ?_
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ r => exact C.exists_elementaryTraceLevel hR t ht

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] (D : UnramifiedSimilitudeDatum F n)

theorem UnramifiedSimilitudeDatum.twistedTest_zero_of_no_iwahori (ρ : Representation ℂ D.upper.G V)
    (hρ : IsAdmissible ρ) (hv : fixedVectors ρ D.upper.iwahori = ⊥) (A : D.cyclicBorelAction.Generator ρ)
    {T₀ : TorusCoordinates D.base.principalSeriesBorel} {R₀ : RootData T₀}
    {T : TorusCoordinates D.upper.principalSeriesBorel} {R : RootData T}
    (hR : D.upper.HasMatrixRootData T R (MonoidHom.id D.upper.T) none)
    (hR₀ : D.base.HasMatrixRootData T₀ R₀ (MonoidHom.id D.base.T) none)
    (t : D.upper.principalSeriesBorel.borel.M) (ht : IsRegularTorusPoint R t)
    (hn : IsRegularTorusPoint R₀ (D.normComparison.norm t)) :
    testValues D.upper.principalSeriesBorel D.action
      (twistedDistribution D.upper.normalizedHaar ρ hρ A.op.toLinearMap) t = 0 := by
  refine D.upper.principalSeriesBorel.twistedTest_zero ρ hρ
    (D.upper.zeroJacquetLevel_of_no_iwahori ρ hρ hv)
    (fun a ha b hb => (D.upper.torus_commute ⟨a, ha⟩ ⟨b, hb⟩).eq) D.cyclicBorelAction A
    D.continuous_action t ?_
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ r => exact D.exists_twistedElementaryTraceLevel hR hR₀ t ht hn

end Langlands.BaseChange.Unitary
