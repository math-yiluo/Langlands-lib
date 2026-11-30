import Langlands.JacquetLanglands.LocalCharacter
import Langlands.Representation.Jacquet.IwahoriContractionTrace
import Langlands.Representation.Hecke.NormalQuotientBalance
import Langlands.Topology.Nonarchimedean.Subgroup

/-! # Comparison of local character values under Iwahori contraction -/

noncomputable section

namespace Langlands.Jacquet

open HarmonicAnalysis JacquetLanglands MeasureTheory

universe uG uV

section LocalTests

variable {G : Type uG} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V}

private theorem trace_compressedAction_eq_of_local_tests (hρ : IsAdmissible ρ)
    (μ : Measure G) [μ.IsHaarMeasure] {K : OpenSubgroup G} (hK : IsCompact (K : Set G))
    {g : G} {U : Set G} (hKU : ∀ k ∈ K, g * k ∈ U) {c : ℂ}
    (hval : ∀ f : SchwartzBruhat G, Function.support f ⊆ U →
      Character.distribution μ ρ hρ f = c * ∫ x, f x ∂μ) :
    LinearMap.trace ℂ _ (compressedAction ρ hρ.1 K hK g) = c := by
  let ε : SchwartzBruhat G := Hecke.HeckeAlgebra.normalizedIndicator μ K hK
  let f := Hecke.TestFunction.leftTranslate g ε
  let E := fixedVectors ρ K.toSubgroup
  let : FiniteDimensional ℂ E := hρ.2 K
  let p := Hecke.fixedProjection μ ρ hρ.1 K hK
  let j := (ρ g).comp E.subtype
  have hfactor : (Character.finiteRankIntegratedAction μ ρ hρ f).val = j.comp p := by
    rw [Character.finiteRankIntegratedAction_coe]
    exact LinearMap.ext fun v => Hecke.integratedAction_leftTranslate μ ρ hρ.1 g ε v
  have hp (v : V) : (p v : V) = Compact.averageMap ρ hρ.1 K hK v := by
    let A := Hecke.heckeAction μ ρ hρ.1 (Hecke.HeckeAlgebra.normalizedIndicator μ K hK)
    change A v = _
    have hA := map_averageMap_of_forall_eq ρ hρ.1 K hK A v (A v)
      (fun k => Hecke.Homomorphism.heckeAction_normalizedIndicator_translate μ ρ hρ.1 K hK
        k.property v)
    change Hecke.heckeAction μ ρ hρ.1 (Hecke.HeckeAlgebra.normalizedIndicator μ K hK)
      (Compact.averageMap ρ hρ.1 K hK v) = A v at hA
    rw [Hecke.heckeAction_normalizedIndicator_of_fixed μ ρ hρ.1 K hK
      (Compact.averageMap_mem_fixedVectors ρ hρ.1 K hK v)] at hA
    exact hA.symm
  have hcomp : p.comp j = compressedAction ρ hρ.1 K hK g :=
    LinearMap.ext fun v => Subtype.ext (hp (ρ g (v : V)))
  have hs : Function.support f ⊆ U := by
    intro x hx
    have hk : g⁻¹ * x ∈ K := by
      by_contra h
      apply hx
      change Hecke.HeckeAlgebra.normalizedIndicator μ K hK (g⁻¹ * x) = 0
      rw [Hecke.HeckeAlgebra.normalizedIndicator_apply, Set.indicator_of_notMem h, mul_zero]
    simpa using hKU (g⁻¹ * x) hk
  have hmass : (∫ x, f x ∂μ) = 1 := by
    rw [← integral_mul_left_eq_self (fun x => f x) g]
    simp only [f, Hecke.TestFunction.leftTranslate_apply, inv_mul_cancel_left]
    exact Hecke.Homomorphism.integral_normalizedIndicator μ K hK
  have htrace := hval f hs
  rw [Character.distribution_apply, FiniteRankEnd.trace_eq_of_factorization _ p j hfactor,
    hcomp, hmass, mul_one] at htrace
  exact htrace

end LocalTests

section Comparison

variable {G : Type uG} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V}

/-- If compact open subgroups adapted to the fixed element `m` are arbitrarily
small, the local character values at `m` of an admissible representation and
its admissible unnormalized Jacquet module agree. -/
def LocalCharacterComparisonStatement (ρ : Representation ℂ G V) : Prop :=
  ∀ (hρ : IsAdmissible ρ) {N M Nbar : Subgroup G} (hM : IsClosed (M : Set G))
    (hMN : M ≤ Subgroup.normalizer N) (hJ : IsAdmissible (action ρ N M hMN)) (m : M),
    (∀ O : Set G, IsOpen O → (1 : G) ∈ O →
      ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ (K : Set G) ⊆ O ∧
        IsIwahoriContraction K N M Nbar (m : G)) →
    ∀ {c d : ℂ}, HasCharacterValue ρ hρ (m : G) c →
    (letI : LocallyCompactSpace M := hM.locallyCompactSpace;
      HasCharacterValue (action ρ N M hMN) hJ m d) →
    c = d

theorem characterValue_eq_of_iwahoriContractions :
    LocalCharacterComparisonStatement ρ := by
  intro hρ N M Nbar hM hMN hJ m hbasis c d hc hd
  let : LocallyCompactSpace M := hM.locallyCompactSpace
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  let ν : Measure M := Measure.haar
  obtain ⟨U, hU, hmU, hc'⟩ := hc μ
  obtain ⟨W, hW, hmW, hd'⟩ := hd ν
  obtain ⟨S, hS, hSW⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp hW
  have hmS : (m : G) ∈ S := Eq.mpr (congrArg (m ∈ ·) hSW) hmW
  obtain ⟨K, hK, hKO, h⟩ := hbasis ((fun k : G => (m : G) * k) ⁻¹' (U ∩ S))
    ((hU.inter hS).preimage (continuous_const.mul continuous_id))
    (by simpa only [Set.mem_preimage, mul_one, Set.mem_inter_iff] using And.intro hmU hmS)
  let KM := K.comap M.subtype continuous_subtype_val
  have hKM : IsCompact (KM : Set M) := hM.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  let σ := action ρ N M hMN
  let Z : Module.End ℂ (fixedVectors (action ρ N M hMN) (K.toSubgroup.comap M.subtype)) :=
    compressedAction σ hJ.1 KM hKM m
  have hcTrace := trace_compressedAction_eq_of_local_tests hρ μ hK
    (fun k hk => (hKO hk).1) hc'
  have hdTrace := trace_compressedAction_eq_of_local_tests hJ ν hKM
    (fun (k : M) hk => by
      rw [← hSW]
      exact (hKO hk).2) hd'
  have hpres (v : fixedVectors σ KM.toSubgroup) :
      σ m (v : Coinvariants ρ N) ∈ fixedVectors σ KM.toSubgroup := by
    intro k
    have hk : m⁻¹ * (k : M) * m ∈ KM :=
      (h.levi (k : M) ⟨k.property, (k : M).property⟩).1
    change σ (k : M) (σ m (v : Coinvariants ρ N)) = σ m (v : Coinvariants ρ N)
    have heq : (k : M) * m = m * (m⁻¹ * (k : M) * m) := by group
    rw [← Module.End.mul_apply, ← map_mul, heq, map_mul, Module.End.mul_apply,
      show σ (m⁻¹ * (k : M) * m) v = v from v.property ⟨_, hk⟩]
  have hdesc (v : fixedVectors ρ K.toSubgroup) :
      fixedJacquetMap ρ N M hMN K.toSubgroup (compressedAction ρ hρ.1 K hK (m : G) v) =
        Z (fixedJacquetMap ρ N M hMN K.toSubgroup v) := by
    apply Subtype.ext
    let w : fixedVectors σ KM.toSubgroup := fixedJacquetMap ρ N M hMN K.toSubgroup v
    change mk ρ N (compressedAction ρ hρ.1 K hK (m : G) v : V) =
      Compact.averageMap σ hJ.1 KM hKM (σ m (w : Coinvariants ρ N))
    exact (mk_compressedAction_of_iwahoriContraction ρ hρ.1 hK h hMN v).trans
      (Compact.averageMap_id σ hJ.1 KM hKM _ (hpres w)).symm
  have htrace := trace_compressedAction_mul_of_iwahoriContraction ρ hρ.1 hK h hMN (hρ.2 K)
    1 (Commute.one_right _) Z (fun v => hdesc v)
  rw [mul_one] at htrace
  exact hcTrace.symm.trans (htrace.trans hdTrace)

end Comparison

end Langlands.Jacquet
