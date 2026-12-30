import Langlands.Endoscopy.Tempered.GradedIncidenceStatement
import Langlands.Analysis.UltrametricMatrixPower
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! # Transversality and contraction along a grading -/

noncomputable section
open scoped Topology Matrix.Norms.Elementwise
namespace Langlands.Endoscopy.Tempered
open Filter NormedSpace HarmonicAnalysis.UnitConjugation Module

namespace GradedIncidence

section
variable {F E ι : Type} [NontriviallyNormedField F] [NontriviallyNormedField E]
  [NormedAlgebra F E] [Fintype ι] [DecidableEq ι]
  {Y : Submodule F (Matrix ι ι E)} {G : Type} [Group G] [MulAction G Y]
  {l : ι → ℕ} {a : Fˣ →* G}

private def upper (Y : Submodule F (Matrix ι ι E)) (l : ι → ℕ) : Submodule F Y where
  carrier := {z | ∀ i j, l j < l i → z.val i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {z w} hz hw i j h := by
    change z.val i j + w.val i j = 0
    rw [hz i j h, hw i j h, add_zero]
  smul_mem' c z hz i j h := by
    change c • z.val i j = 0
    rw [hz i j h, smul_zero]

private def wt (l : ι → ℕ) (s : Fˣ) (i j : ι) : F :=
  (↑(s ^ (2 * l i) / s ^ (2 * l j)) : F)

omit [Fintype ι] [DecidableEq ι] in
private theorem wt_eq (s : Fˣ) {i j : ι} (h : l j ≤ l i) :
    wt l s i j = (s : F) ^ (2 * l i - 2 * l j) := by
  rw [wt, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    div_eq_mul_inv, pow_sub₀ _ s.ne_zero (Nat.mul_le_mul_left 2 h)]

variable (ha : ∀ t y i j, (a t • y : Y).val i j = wt l t i j • y.val i j)
include ha

omit [Fintype ι] [DecidableEq ι] in
/-- On the lower triangular subspace the inverse grading has no eigenvalue
of norm less than one. -/
private theorem noEigen {s : Fˣ} (hs : ‖(s : F)‖ < 1) {c : F} (hc : ‖c‖ < 1) (v : Y)
    (hv : ∀ i j, l i < l j → v.val i j = 0) (he : a s⁻¹ • v = c • v) : v = 0 := by
  have he' : a s • (c • v) = v := by rw [← he, map_inv, smul_inv_smul]
  apply Subtype.ext
  ext i j
  change v.val i j = 0
  by_cases h : l i < l j
  · exact hv i j h
  have hwt : ‖wt l s i j‖ ≤ 1 := by
    rw [wt_eq s (le_of_not_gt h), norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hs.le
  have hn : wt l s i j * c ≠ 1 := by
    apply ne_of_apply_ne norm
    rw [norm_one, norm_mul]
    exact ne_of_lt ((mul_le_of_le_one_left (norm_nonneg _) hwt).trans_lt hc)
  have hij := congrArg (fun z : Y => z.val i j) he'
  change (a s • (c • v) : Y).val i j = v.val i j at hij
  rw [ha] at hij
  change wt l s i j • c • v.val i j = v.val i j at hij
  have hz : (wt l s i j * c - 1) • v.val i j = 0 := by
    rw [sub_smul, mul_smul, one_smul, hij, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn)

omit [Fintype ι] in
private theorem separates (β : LinearMap.BilinForm F Y) (hnd : ∀ z, (∀ y, β z y = 0) → z = 0)
    (hinv : ∀ (g : G) y z, β (g • y) (g • z) = β y z)
    {s : Fˣ} (hs : ‖(s : F)‖ < 1) (S : Finset (ι × ι))
    (hS : ∀ p ∈ S, l p.2 < l p.1) (v : Y)
    (hv : ∀ i j, l i < l j → v.val i j = 0)
    (hz : ∀ y : Y, (∀ p ∈ S, y.val p.1 p.2 = 0) → β v y = 0) : v = 0 := by
  induction S using Finset.induction_on generalizing v with
  | empty => exact hnd v fun y => hz y (by simp)
  | @insert p S _ ih =>
    have hp := hS p (Finset.mem_insert_self p S)
    let c := wt l s p.1 p.2
    have hc : ‖c‖ < 1 := by
      rw [show c = _ from wt_eq s hp.le, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hs (by omega)
    apply noEigen ha hs hc v hv
    apply sub_eq_zero.mp
    apply ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
    · intro i j hij
      change (a s⁻¹ • v : Y).val i j - c • v.val i j = 0
      rw [ha, hv i j hij, smul_zero, smul_zero, sub_self]
    intro y hy
    have hzero : β v (a s • y - c • y) = 0 := by
      apply hz
      intro q hq
      change (a s • y : Y).val q.1 q.2 - c • y.val q.1 q.2 = 0
      rw [ha]
      rcases Finset.mem_insert.mp hq with rfl | h
      · exact sub_self _
      · rw [hy q h, smul_zero, smul_zero, sub_self]
    have hvy : β (a s⁻¹ • v) y = β v (a s • y) := by
      rw [← hinv (a s) (a s⁻¹ • v) y, map_inv, smul_inv_smul]
    rw [map_sub, LinearMap.sub_apply, map_smul β c, LinearMap.smul_apply, hvy]
    rwa [map_sub, map_smul (β v) c] at hzero

private theorem span [FiniteDimensional F E] (β : LinearMap.BilinForm F Y) (d : Module.End F Y)
    (hnd : ∀ z, (∀ y, β z y = 0) → z = 0)
    (hinv : ∀ (g : G) y z, β (g • y) (g • z) = β y z)
    (hsk : ∀ y z, β y (d z) = -β (d y) z)
    (hker : ∀ z, d z = 0 → ∀ i j, l i < l j → z.val i j = 0)
    {s : Fˣ} (hs : ‖(s : F)‖ < 1) : d.range ⊔ upper Y l = ⊤ := by
  let W := d.range ⊔ upper Y l
  let T : LinearMap.BilinForm F Y := β.flip
  have horth : T.orthogonal W = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    have h : ∀ y ∈ W, β v y = 0 := hv
    have hd : d v = 0 := by
      apply hnd
      intro y
      have hy := h (d y) (Submodule.mem_sup_left (show d y ∈ d.range from ⟨y,rfl⟩))
      rwa [hsk, neg_eq_zero] at hy
    let S : Finset (ι × ι) := Finset.univ.filter (fun p => l p.2 < l p.1)
    apply (Submodule.mem_bot F).mpr
    refine separates ha β hnd hinv hs S (fun _ h => (Finset.mem_filter.mp h).2)
      v (hker v hd) ?_
    intro y hy
    apply h y
    exact Submodule.mem_sup_right (show y ∈ upper Y l from fun i j hij =>
      hy (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩))
  have hdim := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := T) W
  rw [horth, finrank_bot, add_zero] at hdim
  change W = ⊤
  exact Submodule.eq_top_of_finrank_eq (le_antisymm W.finrank_le (by omega))

omit [Fintype ι] [DecidableEq ι] in
private theorem degreeOne (x : Y) (hx : ∀ i j, x.val i j ≠ 0 → l i = l j + 1)
    (t : Fˣ) : a t • x = t ^ 2 • x := by
  apply Subtype.ext
  ext i j
  change (a t • x : Y).val i j = (t ^ 2 : Fˣ) • x.val i j
  rw [ha, Units.smul_def, Units.val_pow_eq_pow_val]
  by_cases h : x.val i j = 0
  · rw [h, smul_zero, smul_zero]
  have hij := hx i j h
  rw [wt_eq t (show l j ≤ l i by omega), show 2 * l i - 2 * l j = 2 by omega]

omit [Fintype ι] [DecidableEq ι] in
private theorem contract {s : Fˣ} (hs : ‖(s : F)‖ < 1) (z : Y) (hz : z ∈ upper Y l) :
    Tendsto (fun n : ℕ => (s ^ n) ^ 2 • (a ((s ^ n)⁻¹) • z)) atTop (𝓝 (0 : Y)) := by
  have ht : Tendsto (fun n : ℕ => ((s ^ n : Fˣ) : F)) atTop (𝓝 0) := by
    simp only [Units.val_pow_eq_pow_val]
    exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one hs
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  change Tendsto (fun n : ℕ => (s ^ n) ^ 2 • (a ((s ^ n)⁻¹) • z : Y).val i j) atTop (𝓝 (0 : E))
  by_cases h : l j < l i
  · simp only [ha, hz i j h, smul_zero]
    exact tendsto_const_nhds
  have hw (t : Fˣ) : wt l t⁻¹ i j = (t : F) ^ (2 * l j - 2 * l i) := by
    rw [wt, inv_pow, inv_pow, inv_div_inv]
    exact wt_eq t (le_of_not_gt h)
  have hp := (ht.pow (2 + (2 * l j - 2 * l i))).smul_const (z.val i j)
  rw [zero_pow (by omega), zero_smul] at hp
  refine hp.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [ha, hw, Units.smul_def, Units.val_pow_eq_pow_val (s ^ n) 2, ← mul_smul, ← pow_add]

variable [SMulCommClass G F Y]

omit [Fintype ι] [DecidableEq ι] in
private theorem criterion {s : Fˣ} (hs : ‖(s : F)‖ < 1) (x X : Y)
    (hx : ∀ i j, x.val i j ≠ 0 → l i = l j + 1)
    (hopen : ∀ᶠ y in 𝓝 x, ∃ g : G, g • y - x ∈ upper Y l) :
    x ∈ closure (Set.range (fun p : ℕ × G => (s ^ 2) ^ p.1 • (p.2⁻¹ • X))) ↔
      ∃ g : G, ∀ i j, l j < l i → (g • X).val i j = x.val i j := by
  have hdeg := degreeOne ha x hx
  constructor
  · intro h
    obtain ⟨y, hy, ⟨n, g⟩, rfl⟩ := mem_closure_iff_nhds.mp h _ hopen
    obtain ⟨k,hk⟩ := hy
    let t := s ^ n
    have he : k • (t ^ 2 • (g⁻¹ • X)) - x ∈ upper Y l := by
      change k • ((s ^ 2) ^ n • (g⁻¹ • X)) - x ∈ upper Y l at hk
      rwa [pow_right_comm] at hk
    rw [smul_comm k, ← mul_smul] at he
    refine ⟨a t * (k * g⁻¹), ?_⟩
    intro i j hij
    rw [mul_smul, ha]
    have he' : (t ^ 2 : Fˣ) • ((k * g⁻¹) • X : Y).val i j = x.val i j :=
      sub_eq_zero.mp (he i j hij)
    by_cases h0 : x.val i j = 0
    · rw [Units.smul_def] at he'
      rw [h0, (smul_eq_zero.mp (he'.trans h0)).resolve_left (t ^ 2).ne_zero, smul_zero]
    have hij' := hx i j h0
    rw [wt_eq t hij.le, show 2 * l i - 2 * l j = 2 by omega]
    rwa [Units.smul_def, Units.val_pow_eq_pow_val] at he'
  · rintro ⟨g,hg⟩
    let z := g • X - x
    have hz : z ∈ upper Y l := fun i j hij => sub_eq_zero.mpr (hg i j hij)
    have ht := (contract ha hs z hz).add_const x
    rw [zero_add] at ht
    refine mem_closure_of_tendsto ht (Eventually.of_forall fun n => ?_)
    let t := s ^ n
    refine ⟨(n, (a t⁻¹ * g)⁻¹), ?_⟩
    change (s ^ 2) ^ n • ((a t⁻¹ * g)⁻¹⁻¹ • X) = t ^ 2 • (a t⁻¹ • z) + x
    rw [pow_right_comm, inv_inv, mul_smul]
    have hz' : a t⁻¹ • z = a t⁻¹ • (g • X) - a t⁻¹ • x := by
      apply Subtype.ext
      ext i j
      change (a t⁻¹ • z : Y).val i j =
        (a t⁻¹ • (g • X) : Y).val i j - (a t⁻¹ • x : Y).val i j
      rw [ha, ha, ha, ← smul_sub]
      rfl
    rw [hz', hdeg, inv_pow, smul_sub, smul_inv_smul, sub_add_cancel]
end

section
variable {F : Type} [NontriviallyNormedField F]
    {A : Type} [NormedRing A] [NormedAlgebra F A]
    {G : Type} [Group G] [TopologicalSpace G]
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace F Y] [MulAction G Y]
    {B : Type} [NormedAddCommGroup B] [NormedSpace F B]

/-- Vary the conjugator and the affine coordinate at the same time. -/
private theorem differential [IsUltrametricDist F] [CharZero F] [CompleteSpace A]
    (i : Y →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G)
    (x : Y) (d : Y →L[F] Y) (r : B →L[F] Y) (hi : Topology.IsEmbedding i)
    (he : 0 ∈ e.source) (hρ : ∀ m ∈ e.source, ρ (e m) = exp (i m))
    (ha : ∀ (g : G) z, i (g • z) = ρ g * i z * ρ g⁻¹)
    (hd : ∀ m, i (d m) = i x * i m - i m * i x) :
    HasStrictFDerivAt (fun p : Y × B => (e p.1)⁻¹ • (x + r p.2)) (d.coprod r) 0 := by
  let j := i ∘L ContinuousLinearMap.fst F Y B
  let l := i ∘L r ∘L ContinuousLinearMap.snd F Y B
  have hE (a : Y × B →L[F] A) : HasStrictFDerivAt (fun p => exp (a p)) a 0 := by
    have h : HasStrictFDerivAt exp (1 : A →L[F] A) (a 0) := by
      rw [map_zero]
      exact hasStrictFDerivAt_exp_zero_of_radius_pos (exponentialPositiveRadius F A)
    exact h.comp 0 a.hasStrictFDerivAt
  let H := fun p => exp (-j p) * (i x + l p) * exp (j p)
  have hH : HasStrictFDerivAt H (i ∘L (d.coprod r)) 0 := by
    refine (((hE (-j)).mul' (l.hasStrictFDerivAt.const_add (i x))).mul' (hE j)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro p
    simp [j,l,hd,sub_eq_add_neg]
    abel
  have h' : (i ∘ fun p : Y × B => (e p.1)⁻¹ • (x + r p.2)) =ᶠ[𝓝 0] H := by
    have hball : ∀ᶠ p in 𝓝 (0 : Y × B), j p ∈ Metric.eball 0 (expSeries F A).radius := by
      apply (j.continuous.tendsto 0).eventually
      rw [map_zero]
      exact Metric.eball_mem_nhds _ (exponentialPositiveRadius F A)
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds he),
      hball] with p hp hb
    have hn : -j p ∈ Metric.eball 0 (expSeries F A).radius := by
      simpa [Metric.mem_eball] using hb
    have hinv : ρ (e p.1)⁻¹ = exp (-j p) := by
      have h₁ : exp (-j p) * ρ (e p.1) = 1 := by
        rw [hρ p.1 hp]
        change exp (-j p) * exp (j p) = 1
        rw [← exp_add_of_commute_of_mem_ball (Commute.refl _).neg_left hn hb, neg_add_cancel, exp_zero]
      calc
        _ = exp (-j p) * ρ (e p.1) * ρ (e p.1)⁻¹ := by rw [h₁, one_mul]
        _ = _ := by rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    change i ((e p.1)⁻¹ • (x + r p.2)) = _
    rw [ha, inv_inv, hinv, hρ p.1 hp, map_add]
    rfl
  refine HasStrictFDerivAt.of_comp_of_isEmbedding (f := i)
    (g := fun p : Y × B => (e p.1)⁻¹ • (x + r p.2)) ?_ i.hasStrictFDerivAt hi hH h'
  exact hi.isInducing.continuousAt_iff.mpr (hH.continuousAt.congr h'.symm)

private theorem near [IsUltrametricDist F] [CharZero F] [CompleteSpace F] [CompleteSpace A]
    [FiniteDimensional F Y] (i : Y →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G)
    (x : Y) (d : Module.End F Y) (U : Submodule F Y) (hi : Topology.IsEmbedding i)
    (he : 0 ∈ e.source) (he0 : e 0 = 1) (hρ : ∀ m ∈ e.source, ρ (e m) = exp (i m))
    (ha : ∀ (g : G) z, i (g • z) = ρ g * i z * ρ g⁻¹)
    (hd : ∀ m, i (d m) = i x * i m - i m * i x) (hspan : d.range ⊔ U = ⊤) :
    ∀ᶠ y in 𝓝 x, ∃ g : G, g • y - x ∈ U := by
  let _ : CompleteSpace Y := FiniteDimensional.complete F Y
  let _ : CompleteSpace U := FiniteDimensional.complete F U
  let L := LinearMap.toContinuousLinearMap d
  have hf := differential i ρ e x L U.subtypeL hi he hρ ha hd
  have hsurj : (L.coprod U.subtypeL).range = ⊤ := by
    rw [ContinuousLinearMap.range_coprod]
    change d.range ⊔ U.subtype.range = ⊤
    rwa [Submodule.range_subtype]
  have hm := hf.map_nhds_eq_of_surj hsurj
  have hzero : (e (0 : Y × U).1)⁻¹ • (x + U.subtypeL (0 : Y × U).2) = x := by
    simp [he0]
  rw [hzero] at hm
  rw [← hm, eventually_map]
  exact Eventually.of_forall fun p => ⟨e p.1, by
    rw [smul_inv_smul, add_sub_cancel_left]
    exact p.2.property⟩
end

section
variable {ι E : Type} [Fintype ι] [DecidableEq ι] [NontriviallyNormedField E]
  [IsUltrametricDist E]

private local instance supRing : NormedRing (Matrix ι ι E) :=
  { (Matrix.normedAddCommGroup : NormedAddCommGroup (Matrix ι ι E)),
    (inferInstance : Ring (Matrix ι ι E)) with norm_mul_le := UltrametricMatrix.norm_mul_le }

private local instance supAlgebra {F : Type} [NontriviallyNormedField F] [NormedAlgebra F E] :
    NormedAlgebra F (Matrix ι ι E) :=
  { (inferInstance : Algebra F (Matrix ι ι E)) with norm_smul_le := fun c X => (norm_smul c X).le }

private local instance supComplete [CompleteSpace E] :
    @CompleteSpace (Matrix ι ι E) supRing.toUniformSpace :=
  inferInstanceAs (CompleteSpace (ι → ι → E))
end
end GradedIncidence

open GradedIncidence
attribute [local instance] supRing supAlgebra supComplete

set_option maxHeartbeats 1200000 in
theorem gradedIncidence : GradedIncidenceStatement := by
  intro F E ι _ _ _ _ _ _ _ _ _ _ G Y _ _ e x d β l a s he he0 hexp hact hd
    hnd hinv hsk ha hx hker hs X
  let _ : CompleteSpace E := FiniteDimensional.complete F E
  let ρ : G →* Matrix ι ι E := (Units.coeHom _).comp G.subtype
  refine criterion (a := a) (l := l) ha hs x X hx ?_
  refine near Y.subtypeL ρ e x d _ Topology.IsEmbedding.subtypeVal he he0 hexp hact hd ?_
  exact GradedIncidence.span (a := a) (l := l) ha β d hnd hinv hsk hker hs

end Langlands.Endoscopy.Tempered
