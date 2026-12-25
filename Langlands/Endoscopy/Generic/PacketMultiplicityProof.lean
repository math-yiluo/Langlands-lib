import Langlands.Endoscopy.Generic.PacketMultiplicity
import Langlands.Endoscopy.Generic.QuotientOrbitsProof
import Langlands.Endoscopy.Tempered.OrdinaryCoefficientProof

/-! # Bounding Whittaker multiplicity by compact projection ranks -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter Whittaker

universe g i v o k r
open scoped _root_.Topology Classical
open MulAction Set

private theorem compactRank
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
    (U : Subgroup G) (χ : U →* ℂˣ) (C : ℕ → CompactType μ)
    (c : ℂ) (ha : CompactType.Approximates C U χ) (hs : CompactType.Stable C)
    (hc : ∀ᶠ n in atTop, Character.distribution μ ρ hρ (C n).f = c) :
    ∃ d : ℕ, c = d ∧ (d ≤ 1 → ∀ Ω ℓ : functionals U χ ρ,
      Ω.val ≠ 0 → ∃ b : ℂ, ℓ = b • Ω) := by
  obtain ⟨hrange, hfix, _, hrec⟩ := compactApproximation μ ρ hρ.1 U χ C ha hs
  let T (n : ℕ) := Character.finiteRankIntegratedAction μ ρ hρ (C n).f
  have ht (n) : Character.distribution μ ρ hρ (C n).f =
      (Module.finrank ℂ (T n).val.range : ℂ) := by
    change FiniteRankEnd.trace (T n) = _
    rw [FiniteRankEnd.trace_eq_subspace (T n) (T n).val.range le_rfl]
    have hid : FiniteRankEnd.onSubspace (T n).val (T n).val.range le_rfl = LinearMap.id := by
      apply LinearMap.ext
      rintro ⟨_, w, rfl⟩
      exact Subtype.ext (hfix n _ (hrange n w))
    rw [hid, LinearMap.trace_id]
  obtain ⟨m, hm⟩ := hc.exists
  let d := Module.finrank ℂ (T m).val.range
  have hd : c = d := hm.symm.trans (ht m)
  refine ⟨d, hd, ?_⟩
  intro hle Ω ℓ hΩ
  obtain ⟨w, hw⟩ : ∃ w, Ω.val w ≠ 0 := by
    by_contra! hz
    exact hΩ (LinearMap.ext hz)
  refine ⟨ℓ.val w / Ω.val w, Subtype.ext (LinearMap.ext fun v => ?_)⟩
  obtain ⟨n, hn, hnw, hnv⟩ := (hc.and ((hrec w).and (hrec v))).exists
  have hn' : Module.finrank ℂ (T n).val.range = d :=
    Nat.cast_injective (R := ℂ) ((ht n).symm.trans (hn.trans hd))
  let u := (T n).val.rangeRestrict w
  have hu : u ≠ 0 := by
    intro hz
    have he : (T n).val w = 0 := congrArg Subtype.val hz
    exact hw ((hnw Ω).symm.trans ((congrArg Ω.val he).trans (map_zero _)))
  have : Nontrivial (T n).val.range := ⟨u, 0, hu⟩
  have hp : 0 < Module.finrank ℂ (T n).val.range := Module.finrank_pos
  have hr : Module.finrank ℂ (T n).val.range = 1 := by omega
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' u hu).mp hr ((T n).val.rangeRestrict v)
  have he : a • (T n).val w = (T n).val v := congrArg Subtype.val ha
  have eval (L : functionals U χ ρ) : L.val v = a * L.val w := by
    rw [← hnv L, ← hnw L]
    change L.val ((T n).val v) = a * L.val ((T n).val w)
    rw [← he, map_smul, smul_eq_mul]
  change ℓ.val v = ℓ.val w / Ω.val w * Ω.val v
  rw [eval ℓ, eval Ω, mul_left_comm, div_mul_cancel₀ _ hw]

/-- The isolated regular coefficient is the eventual rank of the compact test. -/
private theorem coefficientRank.{y,u} :
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type y} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y]
    {β : LinearMap.BilinForm F Y} (hs : β.IsSymm) (hn : β.Nondegenerate)
    (dY : AdditiveHaarMeasure Y)
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (_ : μ.Regular) [μ.IsMulRightInvariant] [MulAction G Y]
    {I : Type i} (π : CharacterFamily.{g,i,v} G I) {O : Type o} [Fintype O]
    (D : CharacterGerm.{i,y,o,k} I Y O) (e : OpenPartialHomeomorph Y G)
    (r₀ : O) (x : Y) (U : Subgroup G) (χ : U →* ℂˣ),
    letI := t2Space_of_finiteDimensional F Y
    0 ∈ e.source →
    D.AtOne μ π e (pairingFourierSB ψ hs hn dY) →
    (∀ r, SquareHomogeneous F (D.regular r) D.dim) →
    (∀ j, SquareHomogeneous F (D.lower j) (D.lowerDim j)) →
    (∀ r, r ≠ r₀ → x ∉ (D.regular r).support) → (∀ j, x ∉ (D.lower j).support) →
    WhittakerLattices.{g,y,u,r} μ U χ ψ hs hn dY e x (D.regular r₀) D.dim →
    ∀ a, ∃ d : ℕ, D.coeff a r₀ = d ∧ (d ≤ 1 → ∀ Ω ℓ : functionals U χ (π.rep a),
      Ω.val ≠ 0 → ∃ b : ℂ, ℓ = b • Ω) := by
  intro F _ _ _ _ ψ Y _ _ _ _ _ _ _ β hs hn dY G _ _ _ _ _ _ _ _ μ _ hμ _ _ I π O _ D e
    r₀ x U χ h0 hgerm hreg hlow hsr hsl hlatt a
  let := hμ
  have := IsModuleTopology.isTopologicalAddGroup F Y
  have := t2Space_of_finiteDimensional F Y
  obtain ⟨V, hv, hg⟩ := hgerm a
  obtain ⟨C, L, t, ha, hst, ho, hc, ht, hp, hphase⟩ := hlatt

  -- Choose bounds for all the unwanted terms of this finite expansion.
  obtain ⟨hsmall, hone, hzero⟩ := orbitCell ψ hs hn G x (D.regular r₀) D.dim L t
    ho hc ht (hreg r₀) hp
  let hB := isSelfDualBicharacter_pairingCharacter ψ hs hn
  let S (n : ℕ) := dualCell hB (scaledSubgroup L (t n)) ((t n ^ 2)⁻¹ • x)
  have hother : ∀ᶠ n in atTop, ∀ b : {r : O // r ≠ r₀}, ∀ φ : SchwartzBruhat Y,
      (∀ y, φ y = ActionOrbital.unitTest (S n) y) → D.regular b.val φ = 0 :=
    eventually_all.mpr fun b => hzero _ _ (hreg b.val) (hsr _ b.property)
  have hlower : ∀ᶠ n in atTop, ∀ j, ∀ φ : SchwartzBruhat Y,
      (∀ y, φ y = ActionOrbital.unitTest (S n) y) → D.lower j φ = 0 :=
    eventually_all.mpr fun j => hzero _ _ (hlow j) (hsl j)
  apply compactRank μ (π.rep a) (π.adm a) U χ C _ ha hst
  filter_upwards [hsmall _ (inter_mem hv (e.open_source.mem_nhds h0)),
    hphase, hone, hother, hlower] with n hsub hph hselected hrest hlowZero
  obtain ⟨hopen, hcomp, hsub⟩ := hsub
  obtain ⟨g, hph⟩ := hph
  have hsrc := hsub.trans Set.inter_subset_right
  obtain ⟨φ, b, hφ, hb, hbe, hft, heq⟩ := latticeTest.{g,y,r} dY.measure hB e
    (scaledSubgroup L (t n)) ((t n ^ 2)⁻¹ • x) _ hopen hcomp hsrc hph
  have hchart : InChart e φ b := by
    refine ⟨hφ.trans hsrc, ?_, hbe⟩
    intro u hu
    obtain ⟨y, hy, rfl⟩ := hb hu
    exact e.map_source (hsrc hy)

  -- Compare the compact trace with the expansion on the transported test.
  have hinv := Character.distribution_isConjugationInvariant μ (π.rep a) (π.adm a)
  have htst := heq _ hinv
  rw [(Distribution.isConjugationInvariant_iff _).mp hinv,
    hg φ b (hφ.trans (hsub.trans Set.inter_subset_left)) hchart] at htst
  let T := pairingFourierSB ψ hs hn dY
  have hf : ∀ y, T φ y = ActionOrbital.unitTest (S n) y := hft
  have hr : (∑ r, D.coeff a r * D.regular r (T φ)) = D.coeff a r₀ := by
    rw [Finset.sum_eq_single_of_mem r₀ (Finset.mem_univ _), hselected _ hf, mul_one]
    intro r _ hr
    rw [hrest ⟨r, hr⟩ _ hf, mul_zero]
  have hl : (∑ j, D.lowerCoeff a j * D.lower j (T φ)) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hlowZero j _ hf, mul_zero]
  rw [hr, hl, add_zero] at htst
  exact htst

private theorem unique_of_total {I : Type i} [Fintype I] (P : I → Prop)
    (h : ∑ i, indicator (P i) = 1) : ∃! i, P i := by
  have hcard : (Finset.univ.filter P).card = 1 := by
    simpa [indicator, ← Finset.sum_filter] using h
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
  have iffP (j) : P j ↔ j = i := by
    simpa using (show j ∈ Finset.univ.filter P ↔ j ∈ ({i} : Finset I) by rw [hi])
  exact ⟨i, (iffP i).mpr rfl, fun j => (iffP j).mp⟩

theorem packetMultiplicity : PacketMultiplicityStatement.{g,i,v,o,k,r} := by
  intro F _ _ _ _ _ ψ G _ _ _ _ _ _ _ _ μ _ _ _ I _ π O _ A _ b f a U χ hf hlatt
  classical
  let := t2Space_of_finiteDimensional F A.Y
  let := locallyCompactSpace_of_finiteDimensional F A.Y
  have := A.totallyDisconnectedSpace
  obtain ⟨hc, _, z, hN, hopen, hdist, hsep, hq, hl⟩ := hf
  let N := f ⁻¹' {f 0}
  have hclosed : IsClosed N := isClosed_singleton.preimage hc
  have hr (a) : orbit G (A.x a) ⊆ N := by
    rw [show N = _ from hN]
    exact (subset_iUnion (fun a => orbit G (A.x a)) a).trans subset_union_left
  have hk (j) : orbit G (z j) ⊆ N := by
    rw [show N = _ from hN]
    exact (subset_iUnion (fun j => orbit G (z j)) j).trans subset_union_right
  obtain ⟨_, _, _, _, havoid⟩ :=
    quotientOrbits A z N hclosed hr hk hopen hdist hsep hq hl
  obtain ⟨hsr, hsl⟩ := havoid a
  choose d hd hm using coefficientRank ψ A.symm A.nondeg A.dY μ inferInstance π
    A.D A.e a (A.x a) U χ A.zero A.germ A.reg A.lower hsr hsl hlatt
  refine ⟨d, hd, fun htotal => ?_⟩
  have hsum : ∑ i, d i = 1 := by
    simp only [hd, ← Nat.cast_sum, Complex.norm_natCast] at htotal
    exact_mod_cast htotal
  have hle (i : I) : d i ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := d) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have hone := fun i => hm i (hle i)
  have he := ordinaryCoefficient.{g,i,v,0,o,k,0,r} ψ A.symm A.nondeg A.dY μ π A.D A.e a (A.x a)
    U χ A.zero A.one A.germ A.reg A.lower hsr hsl hlatt hone
  refine ⟨⟨hsr, hsl, hlatt, hone⟩, he, unique_of_total _ ?_⟩
  simp only [← he, hd, ← Nat.cast_sum, hsum, Nat.cast_one]

end Langlands.Endoscopy.Generic
