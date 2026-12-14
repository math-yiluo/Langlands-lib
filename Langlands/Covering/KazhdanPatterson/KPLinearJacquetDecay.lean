import Langlands.Covering.KazhdanPatterson.KPHeadJacquetLinearData
import Langlands.Covering.KazhdanPatterson.KPJacquetLinearValues
import Langlands.Covering.KazhdanPatterson.KPCasselmanSufficiencyStatement
import Langlands.AllFieldBZ.Representation.Classification.SegmentHeadSquareIntegrableProof
import Langlands.AllFieldBZ.Representation.Classification.EndpointNecessary
import Langlands.Group.GL.RankReindex

/-! # Decay of normalized Jacquet characters of linear discrete series -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open JacquetLanglands (HasCharacterValue IsRegularSemisimple IsSquareIntegrable)
open LocalFieldTopology AllFieldBZ.Endpoint

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

/-- Along the first-block uniformizer ray the normalized Jacquet character of
an irreducible discrete series has a single multiplier of norm below one. -/
def KPLinearJacquetDecayStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (r : ℕ), 0 < r →
    ∀ (B : BlockShape r), 1 < B.length →
    ∀ (π : SmoothRep.{0,0,0} ℂ (GeneralLinear r F)), π.representation.IsIrreducible →
    IsSquareIntegrable π.representation →
    let T : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData := LocalFieldData.ofInstances F
    let J : SmoothRep.{0,0,0} ℂ (B.Levi F) := (T.normalizedJacquetFunctor B).obj π
    haveI : ∀ i, T2Space (GeneralLinear (B.size i) F) := fun _ => generalLinear_t2Space F _
    haveI : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) F) := fun _ =>
      generalLinear_locallyCompactSpace F _
    haveI : ∀ i, TotallyDisconnectedSpace (GeneralLinear (B.size i) F) := fun _ =>
      generalLinear_totallyDisconnectedSpace F _
    ∃ (hJ : IsAdmissible J.representation) (u : ℂ) (d : B.Levi F → ℂ), ‖u‖ < 1 ∧
      ∀ t : B.Levi F, (∀ i, IsRegularSemisimple (t i)) → ∀ j : ℕ,
        HasCharacterValue J.representation hJ (kpPrefixUniformizerBlocks (F := F) B 1 ^ j * t)
          (u ^ j * d t)

theorem kpLinearJacquetDecay : KPLinearJacquetDecayStatement := by
  classical
  intro F _ _ _ _ _ r hr B hB π hi hs T J
  have : ∀ i, T2Space (GeneralLinear (B.size i) F) := fun _ => generalLinear_t2Space F _
  have : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) F) := fun _ =>
    generalLinear_locallyCompactSpace F _
  have : ∀ i, TotallyDisconnectedSpace (GeneralLinear (B.size i) F) := fun _ =>
    generalLinear_totallyDisconnectedSpace F _
  by_cases hz : Subsingleton J
  · obtain ⟨hJ,hv⟩ := kpLinearValues_zero (G := B.Levi F) J
    exact ⟨hJ, 0, fun _ => 0, by simp, fun t _ j => by rw [mul_zero]; exact hv _⟩
  have := not_subsingleton_iff_nontrivial.mp hz
  have hSQ := AllFieldBZ.segmentHeadSquareIntegrable
  obtain ⟨Δ, h, π', hp, ⟨e⟩⟩ := (hSQ F).1 r hr _ π.representation hi hs.isEssentiallySquareIntegrable
  subst r
  rw [GeneralLinear.reindex_finCongr_rfl] at e
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let eJ := SmoothRep.equivOfIso ((T.normalizedJacquetFunctor B).mapIso
    (SmoothRep.mkIso (A := π) (B := π') e))
  have hdiv : ∀ i, Δ.rank ∣ B.size i := by
    intro i
    by_contra hd
    have := HeadJacquet.zero_of_not_dvd T Δ π' hp B i hd
    exact hz (eJ.toLinearEquiv.injective.subsingleton)
  obtain ⟨Γ,hΓ,τ,hcut,⟨eτ⟩⟩ :=
    (AllFieldBZ.Classification.divisibleBlockSegmentJacquet _ T Δ π' B hdiv).2 hp
  obtain ⟨A,hA,_⟩ := hp
  obtain ⟨ω,hω⟩ := AllFieldBZ.Classification.SegmentFullJacquet.exists_hasScalarCharacter T A
  choose χ hχ using fun i => HeadJacquet.factor_scalars hSQ Δ A hA ω hω (Γ i) _ _
    (hcut i).2.1 (hΓ i) (τ i) (hcut i).2.2
  let a := cut T B 1
  let u : ℂˣ := ∏ i, χ i (a i)
  let E := eJ.trans eτ
  let q := E.toIntertwiningMap
  have hq : q ≠ 0 := by
    obtain ⟨v,hv⟩ := exists_ne (0 : J)
    exact fun h => hv (E.toLinearEquiv.injective (show q v = q 0 by rw [h]; rfl))
  have hscalar := fun i => (hχ i).1.2.2
  have hu : ‖(u : ℂ)‖ < 1 := by
    let := JacquetLanglands.centralQuotientMeasurableSpace (AllFieldBZ.LocalFieldPackage.ofField F).Carrier Δ.degree
    have := JacquetLanglands.centralQuotientBorelSpace (AllFieldBZ.LocalFieldPackage.ofField F).Carrier Δ.degree
    obtain ⟨μ,hμ⟩ := JacquetLanglands.exists_isHaarMeasure_centralQuotient (AllFieldBZ.LocalFieldPackage.ofField F).Carrier Δ.degree
    obtain ⟨x,hx⟩ := exists_nonzero_mk T B (ρ := π.representation)
      (σ := fun i => (τ i).representation) q hq
    exact strict_cut T B (ρ := π.representation) hscalar q x hx 1 Nat.one_pos hB μ (@hs μ hμ)
  obtain ⟨hJ,_,hv⟩ := kpLinearValues_external (F := F) (B := B) J τ E
    (fun i => (hχ i).1.1) a
  refine ⟨hJ, u, fun t => ∏ i, kpLinearCharacter (τ i) (t i), hu, ?_⟩
  intro t ht j
  have hv0 := hv t ht 0
  rw [pow_zero, one_mul, pow_zero, one_mul] at hv0
  apply BaseChange.hasCharacterValue_mul_left_of_scalar hv0
  intro v
  apply E.toLinearEquiv.injective
  change q (J.representation (B.blockScalarLevi F a ^ j) v) = q (((u : ℂ) ^ j) • v)
  refine (Representation.IntertwiningMap.isIntertwining _ _ q (B.blockScalarLevi F a ^ j) v).trans ?_
  rw [map_smul]
  have he : B.blockScalarLevi F a ^ j = B.blockScalarLevi F (a ^ j) := (map_pow _ _ _).symm
  rw [he]
  have h := tensor_scalar B (F := AllFieldBZ.LocalFieldPackage.ofField F) hscalar (a ^ j) (q v)
  have heq : ∏ i, χ i ((a ^ j) i) = u ^ j := by
    unfold u
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => map_pow (χ i) (a i) j
  exact h.trans (congrArg (fun z : ℂ => z • q v)
    ((congrArg (fun z : ℂˣ => (z : ℂ)) heq).trans (Units.val_pow_eq_pow_val _ _)))

end Langlands.KazhdanPatterson
