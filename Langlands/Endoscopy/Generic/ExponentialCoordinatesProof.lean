import Langlands.Endoscopy.Generic.ExponentialCoordinates
import Langlands.Endoscopy.Generic.TwistedLatticeProof
import Langlands.Endoscopy.Tempered.ExponentialFactorProof
import Langlands.Endoscopy.Tempered.ExponentialProductProof
import Langlands.Endoscopy.Tempered.BracketProductProof

/-! # Uniform error bounds for exponential Whittaker coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Filter NormedSpace Tempered Tempered.ExponentialProduct Set
open scoped Pointwise _root_.Topology
universe g v
namespace ExponentialCoordinates

variable {F : Type} [NontriviallyNormedField F]
    {A : Type v} [NormedRing A] [NormedAlgebra F A] [IsUltrametricDist A]
    {E : Type} [NormedAddCommGroup E] [NormedSpace F E]
    {i : E →L[F] A} {t : ℕ → Fˣ}

omit [IsUltrametricDist A] in
private theorem small (hi : Topology.IsEmbedding i)
    (ht : Tendsto (fun n => (t n : F)) atTop (𝓝 0))
    {V : Set E} (hv : V ∈ 𝓝 (0 : E)) (D : ℝ) :
    ∀ᶠ n in atTop, ∀ x, ‖i x‖ ≤ D * ‖(t n : F)‖ → x ∈ V := by
  rw [hi.isInducing.nhds_eq_comap, map_zero, mem_comap] at hv
  obtain ⟨s, hs, hsub⟩ := hv
  obtain ⟨δ, hδ, hδs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  have hlim := ht.norm.const_mul D
  rw [norm_zero, mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with n hn x hx
  apply hsub
  apply hδs
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hx.trans (le_of_lt hn)

private theorem half [CharZero F] (x : E) : (2 : F)⁻¹ • x + (2 : F)⁻¹ • x = x := by
  rw [← add_smul, ← two_mul, mul_inv_cancel₀ two_ne_zero, one_smul]

private theorem balls [CharZero F] (hi : Topology.IsEmbedding i)
    (ht : Tendsto (fun n => (t n : F)) atTop (𝓝 0))
    {L : AddSubgroup E} (ho : IsOpen (L : Set E)) (hc : IsCompact (L : Set E))
    {W S : Set E} (hw : W ∈ 𝓝 (0 : E)) (hs : IsCompact S)
    {G : Type g} [Group G] [TopologicalSpace G] {e : OpenPartialHomeomorph E G}
    {c : E →+ E →+ E} {D : ℝ} (hD : 1 ≤ D)
    (hprod : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      QuadraticChart e (chartBall i.toLinearMap.toAddMonoidHom r)
        (chartBall i.toLinearMap.toAddMonoidHom (D * r ^ 2))
        (chartBall i.toLinearMap.toAddMonoidHom (D ^ 2 * r ^ 3)) c) :
    ∀ᶠ n in atTop, let B := scaledSubgroup L (t n)
      ∃ M P J : AddSubgroup E, QuadraticChart e M P J c ∧ IsCompact (M : Set E) ∧
        (∀ x ∈ B, ∃ y ∈ M, y + y = x) ∧ (∀ x ∈ P, ∃ y ∈ B, y + y = x) ∧
        (∀ x ∈ J, ∃ y ∈ W, (t n : F) ^ 2 • y = x) ∧ t n • S ⊆ (M : Set E) := by
  let j := i.toLinearMap.toAddMonoidHom
  let T := S ∪ (fun y => (2 : F)⁻¹ • y) '' (L : Set E)
  have hT : IsCompact T := hs.union (hc.image (continuous_const.smul continuous_id))
  obtain ⟨c₀, hc₀⟩ := hT.exists_bound_of_continuousOn i.continuous.continuousOn
  let C := max 1 c₀
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hD' := zero_lt_one.trans_le hD
  have hr : Tendsto (fun n => C * ‖(t n : F)‖) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n =>
      mul_pos hC (norm_pos_iff.mpr (t n).ne_zero)⟩
    simpa using ht.norm.const_mul C
  have hL := ho.mem_nhds (L.zero_mem)
  filter_upwards [hr.eventually hprod, hr.eventually (eventually_subset (i := j) hi hL),
      small hi ht hL (‖(2 : F)⁻¹‖ * D * C ^ 2), small hi ht hw (D ^ 2 * C ^ 3)]
    with n hchart hsub hquad hcub
  let r := C * ‖(t n : F)‖
  have hr₀ : 0 ≤ r := mul_nonneg hC.le (norm_nonneg _)
  have hin (v : E) (hv : v ∈ T) : t n • v ∈ chartBall j r := by
    apply (mem_chartBall hr₀).mpr
    change ‖i ((t n : F) • v)‖ ≤ C * ‖(t n : F)‖
    rw [map_smul, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hc₀ v hv).trans (le_max_right _ _)) (norm_nonneg _)
  refine ⟨_, _, _, hchart, hc.of_isClosed_subset ?_ hsub, ?_, ?_, ?_, ?_⟩
  · change IsClosed {y | ‖i y‖ ≤ max r 0}
    exact isClosed_le i.continuous.norm continuous_const
  · intro x hx
    have h : (t n)⁻¹ • x ∈ L := hx
    refine ⟨t n • ((2 : F)⁻¹ • ((t n)⁻¹ • x)), hin _ (Or.inr ⟨_, h, rfl⟩), ?_⟩
    rw [← smul_add, half, smul_inv_smul]
  · intro x hx
    refine ⟨(2 : F)⁻¹ • x, ?_, half _⟩
    have hx' : ‖i x‖ ≤ D * r ^ 2 := (mem_chartBall (by positivity : 0 ≤ D * r ^ 2)).mp hx
    apply hquad ((t n)⁻¹ • ((2 : F)⁻¹ • x))
    rw [Units.smul_def, map_smul, map_smul, norm_smul, norm_smul, Units.val_inv_eq_inv_val,
      norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr (t n).ne_zero)]
    refine (mul_le_mul_of_nonneg_left hx' (norm_nonneg _)).trans_eq ?_
    unfold r
    ring
  · intro x hx
    refine ⟨((t n : F) ^ 2)⁻¹ • x, hcub _ ?_, smul_inv_smul₀ (pow_ne_zero 2 (t n).ne_zero) _⟩
    have hx' : ‖i x‖ ≤ D ^ 2 * r ^ 3 :=
      (mem_chartBall (by positivity : 0 ≤ D ^ 2 * r ^ 3)).mp hx
    rw [map_smul, norm_smul, norm_inv, norm_pow,
      inv_mul_le_iff₀ (pow_pos (norm_pos_iff.mpr (t n).ne_zero) 2)]
    refine hx'.trans_eq ?_
    unfold r
    ring
  · rintro _ ⟨v, hv, rfl⟩
    exact hin _ (Or.inl hv)

end ExponentialCoordinates

open ExponentialCoordinates in
set_option maxHeartbeats 850000 in
theorem exponentialCoordinates : ExponentialCoordinatesStatement.{g,v} := by
  intro F _ _ _ A _ _ _ _ G _ _ _ E _ _ _ i ρ e b q L R t W S hi hρ he hexp hb
    ho hc hqq hqL hqR ht hw hs
  have he0 : e 0 = 1 := hρ (by rw [hexp _ he, map_zero, exp_zero, map_one])
  let c : E →+ E →+ E := AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (fun y => (2 : F)⁻¹ • b x y)
      (by intro u v; rw [map_add, smul_add]))
    (by intro x y; ext z; change (2 : F)⁻¹ • b (x + y) z =
          (2 : F)⁻¹ • b x z + (2 : F)⁻¹ • b y z
        rw [map_add, AddMonoidHom.add_apply, smul_add])
  have hc' (x y : E) : i (c x y) = (2 : F)⁻¹ • (i x * i y - i y * i x) := by
    change i ((2 : F)⁻¹ • b x y) = _
    rw [map_smul, hb]
  obtain ⟨D, hD, hprod⟩ := exponentialProduct F i.toLinearMap.toAddMonoidHom ρ e c hi hρ he hexp hc'
  obtain ⟨V, hv, _, hfac⟩ := exponentialFactor i ρ e L q hi he he0 hexp ho hc hqq hqL
  filter_upwards [balls hi ht ho hc hw hs hD hprod, TwistedLattice.shrink hc ht hv]
    with n hballs hsmall
  intro B U Q χ a α x hdual hcond hu hq hχ htriv
  obtain ⟨M,P,J,hchart,hM,hB,hP,hJ,hS⟩ := hballs
  have hsub : (B : Set E) ⊆ V := fun _ hy => hsmall (mem_smul_set_iff_inv_smul_mem.mpr hy)
  have hop : IsOpen (B : Set E) :=
    ho.preimage (continuous_const_smul ((t n)⁻¹ : Fˣ))
  have hqB (y : E) (hy : y ∈ B) : q y ∈ B := by
    change (t n)⁻¹ • q y ∈ L
    rw [Units.smul_def, ← map_smul]
    exact hqL _ hy
  obtain ⟨K, hK⟩ := bracketProduct U χ Q a e B M R P J b c q.toLinearMap.toAddMonoidHom α
    hchart (fun m n => (half (F := F) (b m n)).symm) hop hM hB hP hdual
    (fun j hj => by obtain ⟨y,hy,rfl⟩ := hJ j hj; exact hcond y hy) hqB hqR
    (by
      intro y hy
      obtain ⟨u, huB, p, hpB, hqu, hqp, hyp⟩ := (hfac (t n) hsub).2 y hy
      exact ⟨u, huB, p, hpB, (hu u huB).mpr hqu, (hq p hpB).mpr hqp, hyp⟩)
    (fun y hy u heq => ⟨(hu y hy).mp (by rw [show x (e y) = u.val from heq]; exact u.property),
      hχ y hy u heq⟩)
    (fun y hy hyQ => ⟨(hq y hy).mp hyQ, htriv y hy ((hq y hy).mp hyQ)⟩)
  exact ⟨K, M, J, hK, hS⟩

end Langlands.Endoscopy.Generic
