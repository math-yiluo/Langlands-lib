import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitTransfer
import Langlands.Covering.KazhdanPatterson.KPRankTwoNonsplitTransfer
import Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.OppositeUnipotentDisplacement

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis Filter
open NormalizedTwoCocycle.Extension (projection inl sectionMap)
open scoped _root_.Topology

attribute [local instance] trivialCoefficientAction

namespace OrbitalPatching

variable {F : Type} [Field F]
local notation "Mat" => Matrix (Fin 2) (Fin 2) F

private theorem recurrence (x : Mat) (k : ℕ) :
    (x ^ (k+2)).trace = x.trace * (x ^ (k+1)).trace - x.det * (x ^ k).trace := by
  have h : x ^ 2 = x.trace • x - x.det • (1 : Mat) := by
    ext i j
    simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
      Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [pow_add, h, Matrix.mul_sub, mul_smul_comm, mul_smul_comm, mul_one, ← pow_succ,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]

private theorem trace_power {x y : Mat} (ht : x.trace = y.trace) (hd : x.det = y.det)
    (n : ℕ) : (x ^ n).trace = (y ^ n).trace := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa only [pow_one] using ht
  | more n h0 h1 => rw [recurrence, recurrence y, ht, hd, h0, h1]

private theorem projected (n : ℕ) (x : Mat) (t : F) :
    ((!![t * x.trace, 1; -(t * (t * x.det)), 0] : Mat) ^ n).trace = t ^ n * (x ^ n).trace := by
  rw [← smul_eq_mul (t ^ n), ← Matrix.trace_smul, ← _root_.smul_pow]
  apply trace_power
  · simp [Matrix.trace_fin_two]
  · simp [Matrix.det_fin_two]
    ring

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
local notation "abv" => LocalField.residueNormalizedAbsoluteValue F

private theorem normalize (x y : F) :
    ∃ t : F, t ≠ 0 ∧ abv t ≤ 1 ∧ abv (t*x) ≤ 1 ∧ abv (t*y) ≤ 1 ∧
      (t = 1 ∨ t*x = 1 ∨ t*y = 1) := by
  have aux {a b : F} (h : 1 < abv a) (h' : abv b ≤ abv a) :
      a⁻¹ ≠ 0 ∧ abv a⁻¹ ≤ 1 ∧ abv (a⁻¹*b) ≤ 1 ∧ a⁻¹*a = 1 := by
    have ha := (AbsoluteValue.pos_iff (abv)).mp (zero_lt_one.trans h)
    refine ⟨inv_ne_zero ha, ?_, ?_, inv_mul_cancel₀ ha⟩
    · rw [map_inv₀]; exact inv_le_one_of_one_le₀ h.le
    · rw [map_mul, map_inv₀, inv_mul_le_iff₀ (zero_lt_one.trans h), mul_one]; exact h'
  by_cases hx : abv x ≤ 1 ∧ abv y ≤ 1
  · exact ⟨1, one_ne_zero, by simp, by simpa using hx.1, by simpa using hx.2, Or.inl rfl⟩
  rcases le_total (abv y) (abv x) with h | h
  · obtain ⟨h0,h1,h2,h3⟩ := aux (lt_of_not_ge fun h' => hx ⟨h', h.trans h'⟩) h
    exact ⟨x⁻¹,h0,h1,by simp [h3],h2,Or.inr (Or.inl h3)⟩
  · obtain ⟨h0,h1,h2,h3⟩ := aux (lt_of_not_ge fun h' => hx ⟨h.trans h', h'⟩) h
    exact ⟨y⁻¹,h0,h1,h2,by simp [h3],Or.inr (Or.inr h3)⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem at_infinity {n : ℕ} (hn : n ≠ 0) :
    ((!![1, 1; 0, 0] : Mat) ^ n).trace = 1 := by
  let x : Mat := !![1, 1; 0, 0]
  have he : x * x = x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [x, Matrix.mul_apply, Fin.sum_univ_two]
  have hp : x ^ n = x := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    induction k with
    | zero => exact pow_one x
    | succ k ih => rw [pow_succ, ih (Nat.succ_ne_zero _), he]
  change (x ^ n).trace = 1
  rw [hp]
  simp [x, Matrix.trace_fin_two]

private theorem compact_parameters {n : ℕ} (hn : n ≠ 0)
    {C : Set (GeneralLinear 2 F)} (hC : IsCompact C) :
    ∃ S : Set (F × F), IsCompact S ∧ (∀ p ∈ S, p.1 ^ 2 - p.2 ≠ 0) ∧
      ∀ x g : GeneralLinear 2 F, g⁻¹ * x ^ n * g ∈ C → kpRankTwoParameters x ∈ S := by
  have := LocalFieldTopology.t2Space F
  let B : Set F := {t | abv t ≤ 1}
  have hB : IsCompact B := LocalField.isCompact_residueNormalizedAbsoluteValue_le F 1
  let E := F × F × F × GeneralLinear 2 F
  let M : E → Mat := fun z => !![z.2.1, 1; -(z.1 * z.2.2.1), 0]
  let S : Set E := (B ×ˢ B ×ˢ B ×ˢ C) ∩
    ({z | z.1 = 1} ∪ {z | z.2.1 = 1} ∪ {z | z.2.2.1 = 1}) ∩
    {z | z.2.2.1 ^ n = z.1 ^ n * z.2.2.2.val.det} ∩
    {z | ((M z) ^ n).trace = z.1 ^ n * z.2.2.2.val.trace}
  have hM : Continuous M := by
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [M] <;> fun_prop
  have hY : Continuous (fun z : E => z.2.2.2.val) :=
    Units.continuous_val.comp continuous_snd.snd.snd
  have hS : IsCompact S := by
    refine (((hB.prod (hB.prod (hB.prod hC))).inter_right ?_).inter_right
      (isClosed_eq (continuous_snd.snd.fst.pow n) ((continuous_fst.pow n).mul hY.matrix_det))).inter_right
      (isClosed_eq (hM.pow n).matrix_trace ((continuous_fst.pow n).mul hY.matrix_trace))
    exact ((isClosed_eq continuous_fst continuous_const).union
      (isClosed_eq continuous_snd.fst continuous_const)).union
      (isClosed_eq continuous_snd.snd.fst continuous_const)
  have ht (z) (hz : z ∈ S) : z.1 ≠ 0 := by
    intro h0
    obtain ⟨⟨⟨-, hu⟩, hd⟩, he⟩ := hz
    change z.2.2.1 ^ n = z.1 ^ n * z.2.2.2.val.det at hd
    rw [h0, zero_pow hn, zero_mul] at hd
    have hd0 := eq_zero_of_pow_eq_zero hd
    rcases hu with (h|h)|h
    · exact zero_ne_one (h0.symm.trans h)
    · change z.2.1 = 1 at h
      change ((M z) ^ n).trace = z.1 ^ n * z.2.2.2.val.trace at he
      simp only [M, h0, h, zero_mul, neg_zero, zero_pow hn, at_infinity hn] at he
      exact one_ne_zero he
    · exact zero_ne_one (hd0.symm.trans h)
  let a : E → F := fun z => z.1⁻¹ * z.2.1 / 2
  let P : E → F × F := fun z => (a z, (a z)^2 - z.1⁻¹ * z.2.2.1)
  have hi : ContinuousOn (fun z : E => z.1⁻¹) S := continuous_fst.continuousOn.inv₀ ht
  have ha : ContinuousOn a S := (hi.mul continuous_snd.fst.continuousOn).div_const _
  refine ⟨P '' S, hS.image_of_continuousOn (ha.prodMk ((ha.pow 2).sub
    (hi.mul continuous_snd.snd.fst.continuousOn))), ?_, ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    simp only [P, sub_sub_cancel]
    refine mul_ne_zero (inv_ne_zero (ht z hz)) fun h => ?_
    have he : z.2.2.1 ^ n = z.1 ^ n * z.2.2.2.val.det := hz.1.2
    rw [h, zero_pow hn] at he
    exact mul_ne_zero (pow_ne_zero n (ht z hz)) ((Matrix.isUnit_iff_isUnit_det _).mp
      z.2.2.2.isUnit).ne_zero he.symm
  · intro x g hg
    obtain ⟨t,ht0,hb,hr,hd,hu⟩ := normalize x.val.trace x.val.det
    refine ⟨(t,t*x.val.trace,t*x.val.det,g⁻¹*x^n*g),
      ⟨⟨⟨⟨hb,hr,hd,hg⟩,or_assoc.mpr hu⟩,?_⟩,?_⟩,?_⟩
    · change (t * x.val.det) ^ n = t ^ n * (g⁻¹ * x ^ n * g).val.det
      rw [mul_pow, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul,
        mul_comm _ (g.val.det), ← mul_assoc g.val.det, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one,
        one_mul, Units.val_pow_eq_pow_val, Matrix.det_pow]
    · change ((!![t * x.val.trace, 1; -(t * (t * x.val.det)), 0] : Mat) ^ n).trace =
        t ^ n * (g⁻¹ * x ^ n * g).val.trace
      rw [projected, Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, Units.mul_inv,
        one_mul, Units.val_pow_eq_pow_val]
    · simp [P, a, ht0, kpRankTwoParameters]
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem parameters_conj (x g : GeneralLinear 2 F) :
    kpRankTwoParameters (g⁻¹*x*g) = kpRankTwoParameters x := by
  unfold kpRankTwoParameters
  rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, Units.mul_inv, one_mul,
    Matrix.det_mul, Matrix.det_mul, mul_comm _ (g.val.det), ← mul_assoc g.val.det,
    ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, one_mul]

private theorem patch {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ZeroDimensionalSpace Y] {π : X → Y} (hπ : Continuous π)
    (R : Y → (X → ℂ) → Prop)
    (hcongr : ∀ p f g, (∀ x, π x = p → f x = g x) → R p f → R p g)
    {S : Set Y} (hS : IsCompact S) (h0 : ∀ p ∉ S, R p 0)
    (hl : ∀ p ∈ S, ∃ f : SchwartzBruhat X, ∀ᶠ q in 𝓝 p, R q f) :
    ∃ f : SchwartzBruhat X, ∀ p, R p f := by
  classical
  have h (p : S) : ∃ (V : Set Y) (f : SchwartzBruhat X),
      IsClopen V ∧ p.val ∈ V ∧ ∀ q ∈ V, R q f := by
    obtain ⟨f,hf⟩ := hl p p.property
    obtain ⟨U,hU,ho,hp⟩ := mem_nhds_iff.mp hf
    obtain ⟨V,hV,hpV,hVU⟩ := exists_isClopen_mem_of_isOpen ho hp
    exact ⟨V,f,hV,hpV,fun _ hq => hU (hVU hq)⟩
  choose V f hV hp hf using h
  obtain ⟨I,hI⟩ := hS.elim_finite_subcover V (fun i => (hV i).isOpen)
    (fun p h => Set.mem_iUnion.mpr ⟨⟨p,h⟩,hp ⟨p,h⟩⟩)
  suffices ∀ J : Finset S, ∃ g : SchwartzBruhat X, ∀ p, (p ∈ S → p ∈ ⋃ i ∈ J, V i) → R p g by
    obtain ⟨g,hg⟩ := this I
    exact ⟨g,fun p => hg p (fun h => hI h)⟩
  intro J
  induction J using Finset.induction_on with
  | empty => exact ⟨0,fun p h => h0 p (fun hp => by simpa using h hp)⟩
  | @insert i J _ ih =>
    obtain ⟨g,hg⟩ := ih
    have hv := (hV i).preimage hπ
    refine ⟨SchwartzBruhat.cutoff hv (f i) + SchwartzBruhat.cutoff hv.compl g, ?_⟩
    intro p h
    by_cases hpi : p ∈ V i
    · refine hcongr p _ _ ?_ (hf i p hpi)
      intro x hx
      change f i x = SchwartzBruhat.cutoff hv (f i) x + SchwartzBruhat.cutoff hv.compl g x
      simp [Set.indicator, hx, hpi]
    · have hJ : p ∈ S → p ∈ ⋃ j ∈ J, V j := by
        intro hps
        simpa [hpi] using h hps
      refine hcongr p _ _ ?_ (hg p hJ)
      intro x hx
      change g x = SchwartzBruhat.cutoff hv (f i) x + SchwartzBruhat.cutoff hv.compl g x
      simp [Set.indicator, hx, hpi]

theorem match_of_local {n : ℕ} (hn : n ≠ 0)
    (σ : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F))
    (s : GeneralLinear 2 F → σ.Extension) (hs : ∀ x, projection σ (s x) = x ^ n)
    (φ : σ.Extension → ℂ) {C : Set (GeneralLinear 2 F)} (hC : IsCompact C)
    (hφ : ∀ y, projection σ y ∉ C → φ y = 0)
    (hl : ∀ p : F × F, p.1 ^ 2 - p.2 ≠ 0 →
      ∃ f : SchwartzBruhat (GeneralLinear 2 F), ∀ᶠ q in 𝓝 p,
        ∀ x : GeneralLinear 2 F, kpRankTwoParameters x = q →
          JacquetLanglands.IsRegularSemisimple (x ^ n) → KPHeckeIntegralIdentity σ f φ x (s x)) :
    ∃ f : SchwartzBruhat (GeneralLinear 2 F), ∀ x : GeneralLinear 2 F,
      JacquetLanglands.IsRegularSemisimple (x ^ n) → KPHeckeIntegralIdentity σ f φ x (s x) := by
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.totallyDisconnectedSpace F
  obtain ⟨S,hS,hdet,hmem⟩ := compact_parameters hn hC
  let R (p : F × F) (f : GeneralLinear 2 F → ℂ) :=
    ∀ x : GeneralLinear 2 F, kpRankTwoParameters x = p →
      JacquetLanglands.IsRegularSemisimple (x ^ n) → KPHeckeIntegralIdentity σ f φ x (s x)
  have hp : Continuous (kpRankTwoParameters (F := F)) := by
    have hv : Continuous (fun x : GeneralLinear 2 F => x.val) := Units.continuous_val
    exact (hv.matrix_trace.div_const _).prodMk
      (((hv.matrix_trace.div_const _).pow 2).sub hv.matrix_det)
  suffices ∃ f : SchwartzBruhat (GeneralLinear 2 F), ∀ p, R p f by
    obtain ⟨f,hf⟩ := this
    exact ⟨f,fun x => hf _ x rfl⟩
  refine patch hp R ?_ hS ?_ (fun p h => hl p (hdet p h))
  · intro p f g hfg hf x hx hreg ν hν hr
    rw [hf x hx hreg ν hν hr]
    congr 1
    unfold TraceFormula.orbitalIntegral TraceFormula.twistedOrbitalIntegral
    apply integral_congr_ae
    filter_upwards with q
    induction q using Quotient.inductionOn with
    | _ y => exact hfg (y⁻¹ * x * y) ((parameters_conj x y).trans hx)
  · intro p hp x hx _ ν _ _
    have he (y : GeneralLinear 2 F) : φ ((sectionMap σ y)⁻¹ * s x * sectionMap σ y) = 0 := by
      apply hφ
      rw [map_mul, map_mul, map_inv, hs, NormalizedTwoCocycle.Extension.projection_sectionMap]
      exact fun h => hp (hx ▸ hmem x y h)
    simp [coverOrbitalIntegral, he, TraceFormula.orbitalIntegral, TraceFormula.twistedOrbitalIntegral,
      show TraceFormula.twistedOrbitFunction (MonoidHom.id _) x (0 : GeneralLinear 2 F → ℂ) =
        fun _ => (0 : ℂ) by funext q; induction q using Quotient.inductionOn; rfl]

end OrbitalPatching

/-- The three local transfer problems suffice for full orbital transfer. -/
def KPRankTwoOrbitalPatchingStatement : Prop :=
  KPRankTwoAffineTransferStatement → KPRankTwoSplitTransferStatement →
    KPRankTwoNonsplitTransferStatement → KPRankTwoOrbitalTransferStatement

set_option maxHeartbeats 1500000 in
theorem kpRankTwoOrbitalPatching : KPRankTwoOrbitalPatchingStatement := by
  intro ha hb hc F _ _ _ _ _ n hne heven hζ hn hA H hH hker ψ hψ K G D ε
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F 2
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F 2
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  intro ft
  let φ : G.Extension → ℂ := fun y => (n : ℂ)⁻¹ * ∑ᶠ z : rootsOfUnity n F,
    (ε.val z : ℂ) * ft (inl G z * y)
  have hC : IsCompact (projection G '' tsupport ft) :=
    ft.hasCompactSupport.image D.continuous_projection
  refine OrbitalPatching.match_of_local (NeZero.ne n) G (kpTwistedStarMap hn K H 0)
    (projection_kpTwistedStarMap hn K H 0) φ hC ?_ ?_
  · intro y hy
    have hv (z : rootsOfUnity n F) : ft (inl G z * y) = 0 := by
      by_contra h
      apply hy
      exact ⟨_, subset_tsupport ft h, by simp⟩
    simp [φ, hv]
  · intro p hp
    by_cases h : p.2 = 0 ∨ kpRankTwoSlope n p ≠ 0
    · exact ha F n heven hζ hn hA H hH hker ψ hψ D ε ft p hp h
    push Not at h
    by_cases hd : IsSquare p.2
    · exact hb F n heven hζ hn hA H hH hker ψ hψ D ε ft p hp ⟨h.1,hd,h.2⟩
    · exact hc F n heven hζ hn hA H hH hker ψ hψ D ε ft p hp ⟨hd,h.2⟩

end Langlands.KazhdanPatterson
