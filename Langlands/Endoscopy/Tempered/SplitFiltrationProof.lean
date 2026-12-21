import Langlands.Endoscopy.Tempered.SplitFiltrationStatement
import Langlands.Endoscopy.Tempered.SplitDirectionsProof
import Langlands.Endoscopy.Tempered.SplitContractionProof
import Langlands.Endoscopy.Tempered.SplitProjectionProof
import Langlands.Endoscopy.Tempered.SplitTraceProof
import Langlands.Endoscopy.Tempered.SplitExponentialProof
import Langlands.Endoscopy.Tempered.AdaptedLatticeProof
import Langlands.Endoscopy.Tempered.WhittakerFiltrationProof
import Langlands.Endoscopy.Tempered.BracketProductProof
import Langlands.Endoscopy.Tempered.ExponentialFactorProof

/-! # Compact Whittaker types in split matrix groups -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.SplitBC
open Filter NormedSpace MeasureTheory Tempered HarmonicAnalysis HarmonicAnalysis.UnitConjugation

namespace Filtration

variable {b : Family} {n : ℕ} {F : Type}

private theorem trace_form [Field F] {Y : Type} [AddCommGroup Y] [Module F Y]
    (β : LinearMap.BilinForm F Y) (C : CartanLines F) (h : TraceCartan.Realizes β C) :
    β.IsSymm ∧ β.Nondegenerate := by
  cases h with
  | blocks _ _ _ _ _ _ hs hn => exact ⟨hs, hs.isRefl.nondegenerate_iff_separatingLeft.mpr hn⟩

private theorem choose_seq {Y : Type} {R : ℕ → Y → Prop}
    (h : ∀ᶠ k in atTop, ∃ y, R k y) : ∃ f : ℕ → Y, ∀ᶠ k in atTop, R k (f k) := by
  obtain ⟨N, hn⟩ := eventually_atTop.mp h
  choose f hf using (fun k => hn (max N k) (le_max_left _ _))
  exact ⟨f, eventually_atTop.mpr ⟨N, fun k hk => by simpa only [max_eq_right hk] using hf k⟩⟩

variable [NontriviallyNormedField F]

private theorem small {Y : Type} [NormedAddCommGroup Y] {p : Y → Prop}
    (hp : ∀ᶠ x in 𝓝 0, p x) {t : ℕ → Fˣ}
    (ht : Tendsto (fun k => (t k : F)) atTop (𝓝 0)) (A : ℝ) :
    ∀ᶠ k in atTop, ∀ y : Y, ‖y‖ ≤ A * ‖(t k : F)‖ → p y := by
  obtain ⟨δ, hδ, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hp
  have ha := ht.norm.const_mul A
  rw [norm_zero, mul_zero] at ha
  filter_upwards [ha.eventually (gt_mem_nhds hδ)] with k hk
  intro M hm
  apply h
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hm.trans (le_of_lt hk)

private theorem half [CharZero F] (x : lieSpace b n F) :
    (2 : F)⁻¹ • x + (2 : F)⁻¹ • x = x := by
  rw [← add_smul, ← two_mul, mul_inv_cancel₀ two_ne_zero, one_smul]

variable [IsUltrametricDist F]

open scoped Matrix.Norms.Elementwise in
private theorem ball_mem {x : lieSpace b n F} {r : ℝ} (hr : 0 ≤ r) :
    x ∈ lieBall b n F r ↔ ‖x‖ ≤ r := by
  change ‖x‖ ≤ max r 0 ↔ _
  rw [max_eq_left hr]

variable [CharZero F] [CompleteSpace F] [LocallyCompactSpace F]

open scoped Matrix.Norms.Elementwise in
private theorem balls (ψ : UnitaryAdditiveCharacter F) (hψ : IsLocallyConstant ψ.complex)
    (X : lieSpace b n F) {L : AddSubgroup (lieSpace b n F)}
    {t : ℕ → Fˣ} (ht : Tendsto (fun k => (t k : F)) atTop (𝓝 0))
    {δ C D : ℝ} (hδ : 0 < δ) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hi : ∀ (s : Fˣ) m, ‖m‖ ≤ δ * ‖(s : F)‖ → m ∈ scaledSubgroup L s)
    (ho : ∀ (s : Fˣ) m, m ∈ scaledSubgroup L s → ‖m‖ ≤ C * ‖(s : F)‖)
    {e : OpenPartialHomeomorph (lieSpace b n F) (points b n F)}
    {c : lieSpace b n F →+ lieSpace b n F →+ lieSpace b n F}
    (hq : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      QuadraticChart e (lieBall b n F r) (lieBall b n F (D * r ^ 2))
        (lieBall b n F (D ^ 2 * r ^ 3)) c) :
    ∀ᶠ k in atTop,
      ∃ M S J : AddSubgroup (lieSpace b n F), QuadraticChart e M S J c ∧
        IsCompact (M : Set (lieSpace b n F)) ∧
        (∀ x ∈ scaledSubgroup L (t k), ∃ m ∈ M, m + m = x) ∧
        (∀ y ∈ S, ∃ l ∈ scaledSubgroup L (t k), l + l = y) ∧
        (∀ j ∈ J, inversePhase ψ (lieTrace b n F) X (t k) j = 1) ∧
        ∀ x, ‖x‖ ≤ C * ‖(t k : F)‖ → x ∈ M := by
  let A := max C (‖(2 : F)⁻¹‖ * C)
  have hA : 0 < A := (zero_lt_one.trans_le hC).trans_le (le_max_left _ _)
  have hD' : 0 ≤ D := zero_le_one.trans hD
  have hr : Tendsto (fun k => A * ‖(t k : F)‖) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k =>
      mul_pos hA (norm_pos_iff.mpr (t k).ne_zero)⟩
    simpa using ht.norm.const_mul A
  have hlim := ht.norm.const_mul (‖(2 : F)⁻¹‖ * D * A ^ 2)
  rw [norm_zero, mul_zero] at hlim
  have hv : ∀ᶠ y in 𝓝 (0 : lieSpace b n F), ψ.complex (lieTrace b n F X y) = 1 := by
    have h := (hψ.comp_continuous (lieTrace b n F X).continuous_of_finiteDimensional).eventually_eq 0
    simpa [Function.comp_def] using h
  let := FiniteDimensional.proper F (lieSpace b n F)
  filter_upwards [hr.eventually hq, hlim.eventually (gt_mem_nhds hδ),
      small hv ht (D ^ 2 * A ^ 3)] with k hchart hsmall hphase
  let r := A * ‖(t k : F)‖
  have hr₀ : 0 ≤ r := by unfold r; positivity
  refine ⟨_, _, _, hchart, ?_, ?_, ?_, ?_, ?_⟩
  · have hball : (lieBall b n F r : Set (lieSpace b n F)) = Metric.closedBall 0 r := by
      ext x
      rw [SetLike.mem_coe, ball_mem hr₀, Metric.mem_closedBall, dist_zero_right]
    rw [hball]
    exact isCompact_closedBall _ _
  · intro x hx
    refine ⟨(2 : F)⁻¹ • x, (ball_mem hr₀).mpr ?_, half x⟩
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left (ho _ x hx) (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · intro y hy
    refine ⟨(2 : F)⁻¹ • y, hi _ _ ?_, half y⟩
    rw [norm_smul]
    have hle := (ball_mem (show 0 ≤ D * r ^ 2 by positivity)).mp hy
    refine (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans ?_
    calc
      _ = (‖(2 : F)⁻¹‖ * D * A ^ 2 * ‖(t k : F)‖) * ‖(t k : F)‖ := by unfold r; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_lt hsmall) (norm_nonneg _)
  · intro j hj
    have hle := (ball_mem (show 0 ≤ D ^ 2 * r ^ 3 by positivity)).mp hj
    let z := -((((t k) ^ 2)⁻¹ : Fˣ) : F)
    have hz : ‖z • j‖ ≤ D ^ 2 * A ^ 3 * ‖(t k : F)‖ := by
      unfold z
      rw [norm_smul, norm_neg, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
        norm_inv, norm_pow, inv_mul_le_iff₀ (pow_pos (norm_pos_iff.mpr (t k).ne_zero) 2)]
      refine hle.trans_eq ?_
      unfold r
      ring
    apply Units.ext
    change ψ.complex (lieTrace b n F (-((t k ^ 2)⁻¹ • X)) j) = 1
    have h := hphase _ hz
    simp only [z, map_smul, smul_eq_mul, neg_mul] at h
    rwa [map_neg, LinearMap.neg_apply, Units.smul_def, map_smul, LinearMap.smul_apply,
      smul_eq_mul]
  · intro x hx
    exact (ball_mem hr₀).mpr (hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))

omit [IsUltrametricDist F] [CharZero F] [LocallyCompactSpace F] in
private theorem finite_complete (F Y : Type) [NontriviallyNormedField F] [CompleteSpace F]
    [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y] : CompleteSpace Y :=
  FiniteDimensional.complete F Y

-- Only a topological factorization is needed here. The operator norm supplies
-- the Banach algebra structure without changing the matrix topology.
open scoped Matrix.Norms.Operator in
omit [LocallyCompactSpace F] in
private theorem factor (e : OpenPartialHomeomorph (lieSpace b n F) (points b n F))
    (h₀ : 0 ∈ e.source) (h₁ : e 0 = 1) (he : ∀ x ∈ e.source, (e x).val.val = exp x.val)
    (L : AddSubgroup (lieSpace b n F)) (q : lieSpace b n F →L[F] lieSpace b n F)
    (hlo : IsOpen (L : Set (lieSpace b n F))) (hlc : IsCompact (L : Set (lieSpace b n F)))
    (hqq : ∀ x, q (q x) = q x)
    (hql : ∀ x ∈ scaledSubgroup L (1 : Fˣ), q x ∈ scaledSubgroup L (1 : Fˣ)) :
    ∃ V ∈ 𝓝 (0 : lieSpace b n F), ∀ s : Fˣ, let N := scaledSubgroup L s
      (N : Set (lieSpace b n F)) ⊆ V →
      ∀ x ∈ N, ∃ r ∈ N, ∃ y ∈ N, q r = r ∧ q y = 0 ∧ e x = e r * e y := by
  have := finite_complete F (Mat b n F)
  let i := (lieSpace b n F).subtypeL
  let ρ : points b n F →* Mat b n F := (Units.coeHom _).comp (points b n F).subtype
  have hi : Topology.IsEmbedding i := Topology.IsEmbedding.subtypeVal
  have hl : ∀ x ∈ L, q x ∈ L := by
    simpa [scaledSubgroup] using hql
  have := finite_complete F (lieSpace b n F)
  obtain ⟨V, hv, _, h⟩ := exponentialFactor i ρ e L q hi h₀ h₁ he hlo hlc hqq hl
  exact ⟨V, hv, fun s hs => (h s hs).2⟩

omit [IsUltrametricDist F] [CharZero F] [CompleteSpace F] [LocallyCompactSpace F] in
private theorem scaled (L : AddSubgroup (lieSpace b n F))
    (hlo : IsOpen (L : Set (lieSpace b n F))) (hlc : IsCompact (L : Set (lieSpace b n F)))
    (s : Fˣ) :
    IsOpen (scaledSubgroup L s : Set (lieSpace b n F)) ∧
    IsCompact (scaledSubgroup L s : Set (lieSpace b n F)) := by
  have h : (scaledSubgroup L s : Set (lieSpace b n F)) =
      Homeomorph.smul s '' (L : Set (lieSpace b n F)) := by
    ext m
    constructor
    · intro hm
      exact ⟨s⁻¹ • m, hm, smul_inv_smul s m⟩
    · rintro ⟨y, hy, rfl⟩
      change s⁻¹ • s • y ∈ L
      rwa [inv_smul_smul]
  rw [h]
  exact ⟨(Homeomorph.smul s).isOpenMap _ hlo, hlc.image (Homeomorph.smul s).continuous⟩

omit [IsUltrametricDist F] [CharZero F] [CompleteSpace F] [LocallyCompactSpace F] in
private theorem projection (q : lieSpace b n F →L[F] lieSpace b n F)
    (hq : ∀ m i j, (q m).val i j = if i < j then m.val i j else 0)
    (m : lieSpace b n F) :
    (q m = m ↔ ∀ i j, j ≤ i → m.val i j = 0) ∧
    (q m = 0 ↔ ∀ i j, i < j → m.val i j = 0) := by
  constructor
  · constructor
    · intro h i j hji
      simpa only [h, ite_eq_right (not_lt_of_ge hji)] using hq m i j
    · intro hm
      apply Subtype.ext
      ext i j
      rw [hq]
      split
      · rfl
      · exact (hm i j (le_of_not_gt ‹_›)).symm
  · constructor
    · intro h i j hij
      simpa only [h, ite_eq_left hij, Submodule.coe_zero, Matrix.zero_apply] using (hq m i j).symm
    · intro hm
      apply Subtype.ext
      ext i j
      rw [hq]
      split
      · exact hm i j ‹_›
      · rfl

omit [IsUltrametricDist F] [CompleteSpace F] [LocallyCompactSpace F] in
private theorem trace_bracket (X : lieSpace b n F) (d : Module.End F (lieSpace b n F))
    (c : lieSpace b n F →+ lieSpace b n F →+ lieSpace b n F)
    (hc : ∀ m y, (c m y).val = (2 : F)⁻¹ • (m.val * y.val - y.val * m.val))
    (htr : ∀ m y, lieTrace b n F (d m) y =
      Matrix.trace (X.val * (m.val * y.val - y.val * m.val))) (m y : lieSpace b n F) :
    lieTrace b n F (d m) y = lieTrace b n F X ((c + c) m y) := by
  rw [htr]
  change _ = Matrix.trace (X.val * ((c m y).val + (c m y).val))
  rw [hc, ← add_smul, ← two_mul, mul_inv_cancel₀ two_ne_zero, one_smul]

private theorem conjugated_image {G Y : Type} [Group G] (K : Set G) (a : G)
    (e : Y → G) (N : Set Y) (h : ∀ g, a * g * a⁻¹ ∈ K ↔ g ∈ e '' N) :
    K = (fun y => a * e y * a⁻¹) '' N := by
  ext g
  constructor
  · intro hg
    have h' : a⁻¹ * g * a ∈ e '' N := (h _).mp (by simpa [mul_assoc] using hg)
    obtain ⟨y, hy, he⟩ := h'
    exact ⟨y, hy, by simp [he, mul_assoc]⟩
  · rintro ⟨y, hy, rfl⟩
    exact (h _).mpr ⟨y, hy, rfl⟩

end Filtration

open scoped Matrix.Norms.Elementwise in
open Filtration in
set_option maxHeartbeats 1600000 in
theorem splitFiltration : SplitFiltrationStatement := by
  intro F _ _ _ _ _ b n ψ _ G Y β
  let _ := adjointAction b n F
  let _ := LocalGalois.localNormedField F
  let _ := LocalGalois.localNormedField_ultrametric F
  let _ := LocalGalois.localNormedField_complete F
  obtain ⟨hs, hn⟩ := trace_form _ _ (splitTrace F b n)
  obtain ⟨e, c, h₀, h₁, he, hc, D, hD, hq⟩ := splitExponential b n F
  obtain ⟨hU, hP, hχ, X, coeffs, a, hnz, hX, hpin, ha, hdir⟩ :=
    splitDirections F b n ψ e h₀ he
  obtain ⟨q, d, hentry, hd, hqq, htr, hskew, hcomp, hker, _⟩ :=
    splitProjection F b n coeffs hnz X hX
  -- One lattice gives both the scaled annihilator formula and the inverse phase test.
  obtain ⟨L, hlo, hlc, hmatch⟩ := adaptedLattice ψ hs hn d q hqq hskew hcomp
  obtain ⟨s, δ, C, hδ, hC, _, ht, hi, ho, hcontrol⟩ :=
    splitContraction F b n e a L h₀ h₁ he ha hlo hlc
      (hdir.mono fun m h t => ⟨(h t).1, (h t).2.1⟩)
  let t : ℕ → Fˣ := fun k => s ^ k
  refine ⟨e, X, coeffs, d, L, t, hs, hn, h₀, h₁, he, hnz, hX, hpin, hd, hlo, hlc,
    fun z => (hmatch z).2.1, ht, ?_⟩
  intro _ _ _ _ μ _ _ dY Δ m hvol hpatch
  obtain ⟨W, hw, hvol⟩ := hvol
  obtain ⟨V, hv, hf⟩ := factor e h₀ h₁ he L q hlo hlc hqq (hmatch 1).1
  have hball := balls ψ (isLocallyConstant_of_continuous_addChar _ ψ.continuous_complex)
    X (t := t) ht hδ hC hD hi ho hq
  have hV := small (p := fun y => y ∈ V) hv (t := t) ht C
  have hW := small (p := fun y => y ∈ W) hw (t := t) ht C
  have hgood := small hdir (t := t) ht C
  let U := unipotent b n F
  let P := oppositeBorel b n F
  let χ := whittaker b n ψ.complex
  let N (k : ℕ) := scaledSubgroup L (t k)
  let Z := (LinearMap.ker d).toAddSubgroup
  let B := c + c
  have hqZ : ∀ z ∈ Z, q z = 0 := fun z hz => hker z hz
  -- Keep the enlarged ball in the conclusion to lift the next upper factor.
  have hcoords : ∀ᶠ k in atTop, ∃ K : OpenSubgroup G, ∃ M J : AddSubgroup Y,
      WhittakerCoordinates U χ P K (a (t k)) e (N k) M Z J B (inversePhase ψ β X (t k)) ∧
      ∀ x, ‖x‖ ≤ C * ‖(t k : F)‖ → x ∈ M := by
    filter_upwards [hball, hgood, hV] with k hk hlocal hin
    obtain ⟨M, S, J, hchart, hmc, hhalf, hS, hJ, hM⟩ := hk
    have hsplit := hf (t k) (fun x hx => hin _ (ho _ x hx))
    have hlocal' := fun x (hx : x ∈ N k) => hlocal x (ho _ x hx) (t k)
    have hdual := (hmatch (t k)).2.2 X B (trace_bracket X d c hc htr)
    have hprod := bracketProduct U χ P (a (t k)) e (N k) M Z S J B c
      q.toLinearMap.toAddMonoidHom (inversePhase ψ β X (t k)) hchart (fun _ _ => rfl)
      (scaled L hlo hlc _).1 hmc hhalf hS hdual hJ (hmatch (t k)).1 hqZ
    suffices hh : ∃ K : OpenSubgroup G,
        WhittakerCoordinates U χ P K (a (t k)) e (N k) M Z J B (inversePhase ψ β X (t k)) by
      obtain ⟨K, hK⟩ := hh
      exact ⟨K, M, J, hK, hM⟩
    apply hprod
    · intro x hx
      obtain ⟨r, hr, y, hy, hqr, hqy, hxy⟩ := hsplit x hx
      exact ⟨r, hr, y, hy, (hlocal' r hr).1.mpr ((projection q hentry r).1.mp hqr),
        (hlocal' y hy).2.1.mpr ((projection q hentry y).2.mp hqy), hxy⟩
    · intro r hr u hu
      have h := hlocal' r hr
      exact ⟨(projection q hentry r).1.mpr (h.1.mp (hu.symm ▸ u.property)), h.2.2.1 u hu⟩
    · intro y hy hp
      have h := hlocal' y hy
      exact ⟨(projection q hentry y).2.mpr (h.2.1.mp hp), h.2.2.2 hp⟩
  obtain ⟨K, hK⟩ := choose_seq hcoords
  obtain ⟨hex, hcof, hstep⟩ := hcontrol K (hK.mono fun k hk => by
    obtain ⟨M, J, h, _⟩ := hk
    exact h.image)
  refine whittakerFiltration μ U χ P K ψ hs hn dY e X Δ m L t hU hP hχ hlo hlc ht
    hpatch hex hcof ?_
  filter_upwards [hK, hstep, hW] with k hk hstepk hWk
  obtain ⟨M, J, h, hM⟩ := hk
  refine ⟨hstepk.1, hstepk.2.1, ?_, a (t k), M, Z, J, B, q.toLinearMap.toAddMonoidHom,
    h, (hmatch (t k)).1, hqZ, ?_⟩
  · rw [conjugated_image _ _ _ _ h.image]
    exact hvol _ (fun x hx => hWk _ (ho _ x hx)) (scaled L hlo hlc _).1 (scaled L hlo hlc _).2 _
  · intro u hu
    obtain ⟨x, hx, hxu, hu'⟩ := hstepk.2.2 u hu
    exact ⟨x, hM x hx, (projection q hentry x).1.mpr hxu, hu'⟩

end Langlands.Endoscopy.SplitBC
