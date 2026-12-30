import Langlands.Stabilization.Local.WeightedPadic.TwistedRegularConull
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProper
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower
import Langlands.Topology.LocallyProfiniteProof
import Langlands.Analysis.Local.ModularCharacterTriviality
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalXiSquareIntegrable
import Langlands.Analysis.Local.QuotientNormalizingFunction
import Langlands.Analysis.Local.QuotientCompactOpenOrbitProof

/-! # Weyl vanishing by compact open orbits and Fubini -/

noncomputable section
open CategoryTheory AlgebraicGeometry Classical MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped ENNReal

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
open Endoscopy Endoscopy.SimultaneousTransfer QuotientIntegration
open Endoscopy.SimultaneousTransfer.TwistedSpace

namespace OrbitCut

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

private def first (P : ℕ → Prop) : ℕ :=
  Nat.find (p := fun n => P n ∨ ¬ ∃ m, P m) (by
    by_cases h : ∃ m, P m
    · exact ⟨_, Or.inl h.choose_spec⟩
    · exact ⟨0, Or.inr h⟩)

private theorem first_spec {P : ℕ → Prop} (h : ∃ m, P m) : P (first P) :=
  (Nat.find_spec (p := fun n => P n ∨ ¬ ∃ m, P m)
    (show ∃ n, P n ∨ ¬ ∃ m, P m from ⟨_, Or.inl h.choose_spec⟩)).resolve_right (not_not.mpr h)

private theorem measurable_first {X : Type} [MeasurableSpace X] (P : X → ℕ → Prop)
    (h : ∀ i, MeasurableSet {x | P x i}) : Measurable fun x => first (P x) := by
  unfold first
  apply measurable_find
  intro i
  have hex : MeasurableSet {x | ∃ m, P x m} := by
    rw [ofPred_exists]
    exact MeasurableSet.iUnion h
  exact (h i).union hex.compl

variable (B : Endoscopy.TwistedSpace G G) (K : OpenSubgroup G)

private def good (U : Set G) (p : G) : Prop :=
  (∃ g, B.conj g p ∈ U) ∧
  ∀ x y, B.conj x p ∈ U → B.conj y p ∈ U → ∃ k : K, B.conj k (B.conj x p) = B.conj y p

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
private theorem good_conj (U : Set G) (p a : G) : good B K U (B.conj a p) ↔ good B K U p := by
  have step (q g : G) (h : good B K U (B.conj g q)) : good B K U q := by
    obtain ⟨⟨x,hx⟩,hr⟩ := h
    refine ⟨⟨g*x, by rwa [B.conj_mul]⟩, fun s t hs ht => ?_⟩
    simpa only [← B.conj_mul, mul_inv_cancel_left] using
      hr (g⁻¹*s) (g⁻¹*t) (by rwa [← B.conj_mul, mul_inv_cancel_left])
        (by rwa [← B.conj_mul, mul_inv_cancel_left])
  exact ⟨step p a, fun h => step _ a⁻¹ (by rwa [conj_inv_conj])⟩

omit [LocallyCompactSpace G] [SecondCountableTopology G] in
private theorem good_measurable (hB : B.IsTopological) (hK : IsCompact (K : Set G))
    {U : Set G} (ho : IsOpen U) : MeasurableSet {p | good B K U p} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc (x : G) : Continuous (B.conj x) :=
    (continuous_conj B hB).comp (continuous_const.prodMk continuous_id)
  have hall (x y : G) : IsClosed {p | ∃ k : K, B.conj k (B.conj x p) = B.conj y p} := by
    have hh : IsClosed {z : G × K | B.conj z.2 (B.conj x z.1) = B.conj y z.1} :=
      isClosed_eq ((continuous_conj B hB).comp
        ((continuous_subtype_val.comp continuous_snd).prodMk ((hc x).comp continuous_fst)))
        ((hc y).comp continuous_fst)
    convert isClosedMap_fst_of_compactSpace _ hh using 1
    ext p
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨(p,k),hk,rfl⟩
    · rintro ⟨⟨q,k⟩,hk,rfl⟩
      exact ⟨k,hk⟩
  have hm : IsOpen {p | ∃ g, B.conj g p ∈ U} := by
    rw [ofPred_exists]
    exact isOpen_iUnion fun g => ho.preimage (hc g)
  unfold good
  rw [Set.ofPred_and]
  refine hm.measurableSet.inter (IsClosed.measurableSet ?_)
  rw [ofPred_forall]
  refine isClosed_iInter fun x => ?_
  rw [ofPred_forall]
  refine isClosed_iInter fun y => ?_
  convert ((ho.preimage (hc x)).isClosed_compl.union
    ((ho.preimage (hc y)).isClosed_compl.union (hall x y))) using 1
  ext p
  simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, imp_iff_not_or]

omit [MeasurableSpace G] [BorelSpace G] in
private theorem exists_good (hB : B.IsTopological) (p : G)
    (hp : IsClosed (range fun x => B.conj x p)) {U : ℕ → Set G}
    (hU : TopologicalSpace.IsTopologicalBasis (range U)) : ∃ n, good B K (U n) p := by
  let f := rangeFactorization (fun x => B.conj x p)
  have ho : IsOpen (f '' (K : Set G)) := isOpenMap_conj_rangeFactorization B hB p hp _ K.isOpen
  obtain ⟨V, hV, he⟩ := isOpen_induced_iff.mp ho
  have hm : B.conj 1 p ∈ V := by
    change f 1 ∈ Subtype.val ⁻¹' V
    rw [he]
    exact ⟨1, K.one_mem, rfl⟩
  obtain ⟨_, ⟨n, rfl⟩, hn, hv⟩ := hU.exists_subset_of_mem_open hm hV
  have key (g : G) (hg : B.conj g p ∈ U n) : ∃ k : K, B.conj k p = B.conj g p := by
    have h : f g ∈ Subtype.val ⁻¹' V := hv hg
    rw [he] at h
    obtain ⟨k,hk,h⟩ := h
    exact ⟨⟨k,hk⟩, congrArg Subtype.val h⟩
  refine ⟨n, ⟨1,hn⟩, fun x y hx hy => ?_⟩
  obtain ⟨k,hk⟩ := key x hx
  obtain ⟨l,hl⟩ := key y hy
  refine ⟨k⁻¹*l, ?_⟩
  rw [← hk, ← hl, ← B.conj_mul]
  simp

theorem selector (hB : B.IsTopological) (hK : IsCompact (K : Set G)) :
    ∃ σ : G → G, Measurable σ ∧ ∀ p, IsClosed (range fun x => B.conj x p) →
      ∀ a, ∃ k : K, B.conj k (B.conj (σ p) p) = B.conj (σ (B.conj a p)) (B.conj a p) := by
  obtain ⟨U,hU⟩ := TopologicalSpace.exists_seq_basis G
  have ho (i : ℕ) := hU.isOpen (mem_range_self (f := U) i)
  let n := fun p => first (fun i => good B K (U i) p)
  have hn : Measurable n := measurable_first _ fun i => good_measurable B K hB hK (ho i)
  let d := TopologicalSpace.denseSeq G
  let P (p : G) (j : ℕ) := B.conj (d j) p ∈ U (n p)
  have hP (j : ℕ) : MeasurableSet {p | P p j} := by
    have he : {p | P p j} = ⋃ i, {p | n p = i} ∩ (B.conj (d j)) ⁻¹' U i := by
      ext p
      simp [P]
    rw [he]
    apply MeasurableSet.iUnion
    intro i
    exact (measurableSet_eq_fun hn measurable_const).inter ((ho i).preimage
      ((continuous_conj B hB).comp (continuous_const.prodMk continuous_id))).measurableSet
  let σ := fun p => d (first (P p))
  have hs (p : G) (h : good B K (U (n p)) p) : B.conj (σ p) p ∈ U (n p) := by
    apply first_spec (P := P p)
    have hop : IsOpen ((fun x => B.conj x p) ⁻¹' U (n p)) :=
      (ho _).preimage ((continuous_conj B hB).comp (continuous_id.prodMk continuous_const))
    exact (TopologicalSpace.denseRange_denseSeq G).exists_mem_open hop h.1
  refine ⟨σ, (measurable_of_countable d).comp (measurable_first _ hP), fun p hp a => ?_⟩
  have h : good B K (U (n p)) p := first_spec (exists_good B K hB p hp hU)
  have he : n (B.conj a p) = n p := congrArg first (funext fun i => propext (good_conj B K (U i) p a))
  have ha := hs (B.conj a p) (by rw [he, good_conj]; exact h)
  rw [he, ← B.conj_mul] at ha
  rw [← B.conj_mul]
  exact h.2 _ _ (hs p h) ha

attribute [local instance high] Endoscopy.TwistedSpace.quotientMeasurableSpace
attribute [local instance] Endoscopy.TwistedSpace.quotientBorelSpace

variable {dg : Measure G} [dg.IsHaarMeasure]

omit [T2Space G] [LocallyCompactSpace G] [dg.IsHaarMeasure] in
private theorem normalized_cut (p : G) (m : OrbitMeasure dg (B.centralizer p))
    (hK : IsCompact (K : Set G)) (σ : G → G) (hs : Measurable σ) (hB : B.IsTopological)
    (ht : ∀ g, ∃ z : B.centralizer p, z.val * (g * σ (B.conj g p)) ∈ K) :
    ∃ c : ℝ≥0∞, 0 < c.toReal ∧ IsNormalizingFunction (B.centralizer p) m.dh
      (fun g => (K : Set G).indicator (fun _ => c) (g * σ (B.conj g p))) := by
  let H := B.centralizer p
  let S := {z : H | z.val ∈ K}
  have ho : IsOpen S := K.isOpen.preimage continuous_subtype_val
  have hc : IsCompact S := by
    simpa [S, H] using isCompact_compactOpenOrbitStabilizer _ m.closed K hK 1
  have hpos : m.dh S ≠ 0 := (ho.measure_pos m.dh ⟨1,K.one_mem⟩).ne'
  have hfin := hc.measure_lt_top (μ := m.dh)
  let c := (m.dh S)⁻¹
  refine ⟨c, by rw [ENNReal.toReal_inv]; exact inv_pos.mpr (ENNReal.toReal_pos hpos hfin.ne), ?_, ?_⟩
  · have hq : Continuous (fun g => B.conj g p) :=
      (continuous_conj B hB).comp (continuous_id.prodMk continuous_const)
    exact (measurable_const.indicator K.isOpen.measurableSet).comp
      (measurable_id.mul (hs.comp hq.measurable))
  intro g
  obtain ⟨z,hz⟩ := ht g
  have he (a : H) : (K : Set G).indicator (fun _ => c)
      (a.val * g * σ (B.conj (a.val * g) p)) = S.indicator (fun _ => c) (a * z⁻¹) := by
    have ha : B.conj a.val p = p := a.property
    rw [B.conj_mul, ha, mul_assoc]
    have iff : a.val * (g * σ (B.conj g p)) ∈ K ↔ a * z⁻¹ ∈ S := by
      change _ ↔ a.val * z.val⁻¹ ∈ K
      constructor
      · intro h
        have hh := K.mul_mem h (K.inv_mem hz)
        simp only [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right] at hh
        exact hh
      · intro h
        have hh := K.mul_mem h hz
        simp only [mul_assoc, inv_mul_cancel_left] at hh
        exact hh
    simp only [indicator_apply, SetLike.mem_coe, iff]
  simp_rw [he]
  rw [lintegral_mul_right_eq_self, lintegral_indicator ho.measurableSet, setLIntegral_const]
  exact ENNReal.inv_mul_cancel hpos hfin.ne

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
private theorem transport_cut (p : G) (σ : G → G)
    (hk : ∀ a, ∃ k : K, B.conj k (B.conj (σ p) p) = B.conj (σ (B.conj a p)) (B.conj a p))
    (x : G) (hx : x * σ (B.conj x p) ∈ K) (g : G) :
    ∃ z : B.centralizer p, z.val * (g * σ (B.conj g p)) ∈ K := by
  obtain ⟨k,hk'⟩ := hk x
  obtain ⟨l,hl⟩ := hk g
  let y := x * σ (B.conj x p) * (k.val⁻¹ * l.val)
  let t := g * σ (B.conj g p)
  have he : B.conj y p = B.conj t p := by
    dsimp [y,t]
    rw [B.conj_mul, B.conj_mul, B.conj_mul x, ← hk', conj_inv_conj, hl, B.conj_mul g]
  refine ⟨⟨y * t⁻¹, (conj_eq_conj_iff B p _ _).mp he⟩, ?_⟩
  change y * t⁻¹ * t ∈ K
  rw [inv_mul_cancel_right]
  exact K.mul_mem hx (K.mul_mem (K.inv_mem k.property) l.property)

private theorem orbit_zero (p : G) (m : OrbitMeasure dg (B.centralizer p))
    (hK : IsCompact (K : Set G)) (σ : G → G) (hs : Measurable σ) (hB : B.IsTopological)
    (hk : ∀ a, ∃ k : K, B.conj k (B.conj (σ p) p) = B.conj (σ (B.conj a p)) (B.conj a p))
    (h v : G → ℂ) (hv : Measurable v) (N : Set G) (hN : MeasurableSet N)
    (he : ∀ y ∉ N, h y = v y) (ha : ∀ᵐ g ∂dg, B.conj g p ∉ N)
    (hz : orbital B p le_rfl m 1 h = 0) :
    ∫ g, v (B.conj g p) * (K : Set G).indicator (fun _ => (1 : ℂ)) (g * σ (B.conj g p)) ∂dg = 0 := by
  by_cases hex : ∃ x, x * σ (B.conj x p) ∈ K
  case neg =>
    push Not at hex
    simp [hex]
  obtain ⟨x,hx⟩ := hex
  obtain ⟨c,hc,hρ⟩ := normalized_cut B K p m hK σ hs hB (transport_cut B K p σ hk x hx)
  let H := B.centralizer p
  let q := cosetOrbit B p (le_refl H)
  have hq : Measurable q := measurable_descend m.closed (fun g => B.conj g p)
    ((continuous_conj B hB).comp (continuous_id.prodMk continuous_const)).measurable _
  have ha' : ∀ᵐ u ∂m.ν, q u ∉ N := by
    rw [m.compat.eq_map_withDensity m.closed hρ]
    have hπ : Measurable (leftQuotientMap H) := continuous_quotient_mk'.measurable
    apply (ae_map_iff hπ.aemeasurable (hq hN).compl).mpr
    exact (withDensity_absolutelyContinuous _ _).ae_le ha
  have hqz : (∫ u, v (q u) ∂m.ν) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) hz
    filter_upwards [ha'] with u hu
    rw [← he _ hu]
    induction u using Quotient.inductionOn with
    | h g =>
      have hk1 : H ≤ (1 : G →* ℂˣ).ker := fun _ _ => rfl
      rw [weightedOrbit, dite_eq_left hk1]
      change h (B.conj g p) = ((1 : ℂˣ) : ℂ) * h (B.conj g p)
      simp
  rw [m.compat.integral_eq_integral_smul_comp m.closed hρ (φ := fun u => v (q u))
    (hv.comp hq).aestronglyMeasurable] at hqz
  apply (smul_eq_zero.mp (show c.toReal • (∫ g, v (B.conj g p) *
      (K : Set G).indicator (fun _ => (1 : ℂ)) (g * σ (B.conj g p)) ∂dg) = 0 from ?_)).resolve_left hc.ne'
  rw [← integral_smul]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun g => ?_)) hqz
  change _ = ((K : Set G).indicator (fun _ => c) (g * σ (B.conj g p))).toReal • v (B.conj g p)
  by_cases hg : g * σ (B.conj g p) ∈ K <;> simp [hg]

omit [T2Space G] in
private theorem shear [dg.IsMulRightInvariant] (hB : B.IsTopological)
    (hpres : ∀ g, MeasurePreserving (B.conj g) dg dg) (σ : G → G) (hs : Measurable σ) :
    MeasurePreserving (fun z : G × G => (B.conj z.2 z.1, z.2 * σ (B.conj z.2 z.1)))
      (dg.prod dg) (dg.prod dg) := by
  have h₁ : MeasurePreserving (fun z : G × G => (B.conj z.2 z.1, z.2)) (dg.prod dg) (dg.prod dg) := by
    have hm : Measurable (fun z : G × G => (B.conj z.2 z.1, z.2)) :=
      ((continuous_conj B hB).comp continuous_swap).measurable.prodMk measurable_snd
    refine ⟨hm, ?_⟩
    ext s h
    rw [Measure.map_apply hm h, prod_apply_symm (hm h), prod_apply_symm h]
    refine lintegral_congr fun g => ?_
    exact (hpres g).measure_preimage ((measurable_id.prodMk measurable_const) h).nullMeasurableSet
  have h₂ : MeasurePreserving (fun z : G × G => (z.1, z.2 * σ z.1)) (dg.prod dg) (dg.prod dg) := by
    have hm : Measurable (fun z : G × G => (z.1, z.2 * σ z.1)) :=
      measurable_fst.prodMk (measurable_snd.mul (hs.comp measurable_fst))
    refine ⟨hm, ?_⟩
    ext s h
    rw [Measure.map_apply hm h, prod_apply (hm h), prod_apply h]
    refine lintegral_congr fun p => ?_
    exact (measurePreserving_mul_right dg (σ p)).measure_preimage (measurable_prodMk_left h).nullMeasurableSet
  exact h₂.comp h₁

/-- Vanishing on almost all closed twisted orbits implies vanishing of the ambient integral. -/
theorem integral_zero [dg.IsMulRightInvariant] (hB : B.IsTopological)
    (hpres : ∀ g, MeasurePreserving (B.conj g) dg dg) (hK : IsCompact (K : Set G))
    {h : G → ℂ} (hi : Integrable h dg)
    (ho : ∀ᵐ p ∂dg, IsClosed (range fun g => B.conj g p) ∧
      ∃ m : OrbitMeasure dg (B.centralizer p), orbital B p le_rfl m 1 h = 0) :
    ∫ y, h y ∂dg = 0 := by
  obtain ⟨σ,hs,hk⟩ := selector B K hB hK
  let v := hi.aemeasurable.mk h
  have hv : Measurable v := hi.aemeasurable.measurable_mk
  have hvh : h =ᵐ[dg] v := hi.aemeasurable.ae_eq_mk
  obtain ⟨N,he,hN,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp hvh)
  let T := fun z : G × G => (B.conj z.2 z.1, z.2 * σ (B.conj z.2 z.1))
  have ht : MeasurePreserving T (dg.prod dg) (dg.prod dg) := shear B hB hpres σ hs
  have ha : ∀ᵐ p ∂dg, ∀ᵐ g ∂dg, B.conj g p ∉ N := by
    have haN : ∀ᵐ y ∂dg, y ∉ N := ae_iff.mpr (by simpa using hn)
    have hao : ∀ᵐ z ∂dg.prod dg, z.1 ∉ N :=
      (quasiMeasurePreserving_fst (μ := dg) (ν := dg)).ae haN
    exact ae_ae_of_ae_prod (ht.quasiMeasurePreserving.ae hao)
  let w := (K : Set G).indicator (fun _ => (1 : ℂ))
  have hw : Integrable w dg := (integrable_indicator_iff K.isOpen.measurableSet).mpr
    (integrableOn_const (C := (1 : ℂ)) hK.measure_lt_top.ne)
  let F := fun z : G × G => v z.1 * w z.2
  have hF : Integrable F (dg.prod dg) := (hi.congr hvh).mul_prod hw
  have hm : AEStronglyMeasurable F ((dg.prod dg).map T) := ht.map_eq.symm ▸ hF.aestronglyMeasurable
  have hz : (∫ z, F z ∂dg.prod dg) = 0 := by
    have hT := integral_map ht.measurable.aemeasurable hm
    rw [ht.map_eq] at hT
    rw [hT, integral_prod (fun z => F (T z)) (ht.integrable_comp_of_integrable hF)]
    apply integral_eq_zero_of_ae
    filter_upwards [ho,ha] with p hp hpa
    obtain ⟨hc,m,hz⟩ := hp
    exact orbit_zero B K p m hK σ hs hB (hk p hc) h v hv N hN
      (fun y hy => Classical.byContradiction fun hne => hy (he hne)) hpa hz
  change (∫ z : G × G, v z.1 * w z.2 ∂dg.prod dg) = 0 at hz
  rw [integral_prod_mul, ← integral_congr_ae hvh] at hz
  apply (mul_eq_zero.mp hz).resolve_right
  have hpos := K.isOpen.measure_pos dg ⟨1,K.one_mem⟩
  have hvol : 0 < (dg (K : Set G)).toReal := ENNReal.toReal_pos hpos.ne' hK.measure_lt_top.ne
  simp [w, integral_indicator K.isOpen.measurableSet, measureReal_def, hvol.ne']

end OrbitCut

open GroupScheme HarmonicAnalysis
open scoped CategoryTheory.MonObj Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

/-- Only conullness is needed beyond the closed orbit and discriminant theorems. -/
theorem weylOfRegularConull : WeylOfRegularConull := by
  intro reg F _ _ _ _ _ M h hi ho
  let B := rationalTwist M.α
  let dg := M.D.dg
  let : dg.IsMulRightInvariant := ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
    (HarishChandraSchwartz.rationalPoints_modularCharacter_eq_one M.D.reductive) dg
  have hp (g : rationalPoints M.G) : MeasurePreserving (B.conj g) dg dg :=
    (measurePreserving_mul_right dg (rationalPoints.mapEquiv M.α g)).comp
      (measurePreserving_mul_left dg g⁻¹)
  obtain ⟨K,hK,_⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig (rationalPoints M.G)).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib).2 univ univ_mem
  apply OrbitCut.integral_zero B K (rationalTwist_isTopological M.α) hp hK hi
  filter_upwards [reg M] with p hreg
  let r : Regular M.α := ⟨p,hreg⟩
  refine ⟨?_, M.D.full r, (mul_eq_zero.mp (ho r)).resolve_left (M.D.discriminant_ne_zero r)⟩
  have hc := semisimpleOrbitProper M.G M.D.reductive M.α M.D.finiteOrder p
    (M.D.model r).toSemisimpleModel (M.D.le r)
  have hr : range (fun g => B.conj g p) = range (cosetOrbit B p (M.D.le r)) := by
    ext y
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨Quotient.mk _ g,rfl⟩
    · rintro ⟨q,rfl⟩
      induction q using Quotient.inductionOn with
      | h g => exact ⟨g,rfl⟩
  rw [hr]
  exact hc.isClosedMap.isClosed_range

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
