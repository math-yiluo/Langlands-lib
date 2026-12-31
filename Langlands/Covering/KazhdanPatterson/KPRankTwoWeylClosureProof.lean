import Langlands.Covering.KazhdanPatterson.KPRankTwoWeylClosureStatement

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Filter Topology
namespace Langlands.KazhdanPatterson
open RankTwoMoments
namespace WeylClosure

private def phase (R t : ℝ) := Complex.exp (↑(2 * R * t) * Complex.I)

private def allowed (z : Pair) (s t : ℝ) : ℂ := by
  classical
  exact if RankTwoMoments.trace z ^ 2 * det z ^ (-1 : ℤ) - 4 = (phase s t - phase (-s) t)^2
    then 1 else 0

private def profile (z : Pair) (s t : ℝ) (q : Fin 4 → ℂ) (R : ℝ) :=
  (R : ℂ) * q 0 + q 1 + phase R t * (allowed z s t * q 2) - phase (-R) t * (allowed z s t * q 3)

private theorem continuous_profile (z : Pair) (s t : ℝ) (q : Fin 4 → ℂ) :
    Continuous (profile z s t q) := by
  unfold profile phase
  fun_prop

private def evaluate {X : Type} (z : Pair) (s t : ℝ) (r : X → ℝ) :
    (Fin 4 → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun q x := profile z s t q (r x)
  map_add' q u := by
    funext x
    simp only [profile, Pi.add_apply]
    ring
  map_smul' a q := by
    funext x
    simp only [profile, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Closedness of the evaluation range, first on each finite set and then
in the product topology on the full set of sampling points. -/
private theorem interpolate {X : Type} (z : Pair) (s t : ℝ) (r : X → ℝ) (f : X → ℂ)
    (h : ∀ S : Finset X, ∀ ε : ℝ, 0 < ε → ∃ q : Fin 4 → ℂ,
      ∀ x ∈ S, ‖f x - profile z s t q (r x)‖ < ε) :
    ∃ q : Fin 4 → ℂ, ∀ x, f x = profile z s t q (r x) := by
  classical
  have he (S : Finset X) : ∃ q : Fin 4 → ℂ, ∀ x ∈ S, profile z s t q (r x) = f x := by
    let L := evaluate z s t (fun x : S => r x)
    have hm : (fun x : S => f x) ∈ closure (↑(LinearMap.range L) : Set (S → ℂ)) := by
      refine Metric.mem_closure_iff.mpr fun ε hε => ?_
      obtain ⟨q,hq⟩ := h S ε hε
      refine ⟨L q, ⟨q,rfl⟩, (dist_pi_lt_iff hε).mpr fun x => ?_⟩
      rw [dist_eq_norm]
      exact hq x x.property
    rw [(LinearMap.range L).closed_of_finiteDimensional.closure_eq] at hm
    obtain ⟨q,hq⟩ := hm
    exact ⟨q,fun x hx => congrFun hq ⟨x,hx⟩⟩
  choose q hq using he
  let L := evaluate z s t r
  have ht : Tendsto (fun S => L (q S)) atTop (𝓝 f) := by
    refine tendsto_pi_nhds.mpr fun x => tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop ({x} : Finset X)] with S hS using hq S x (hS (by simp))
  obtain ⟨p,hp⟩ := (LinearMap.range L).closed_of_finiteDimensional.mem_of_tendsto ht
    (Eventually.of_forall fun S => ⟨q S,rfl⟩)
  exact ⟨p,fun x => (congrFun hp x).symm⟩

variable {I : Type} {z : I → ℝ → Pair} {s R₀ : ℝ} {P : ℝ → I → ℝ → ℂ}

private theorem countable_sample (h : KPFiniteWeylApprox z s R₀ P)
    {D : Set ℝ} (hd : D.Countable) (hr : D ⊆ Set.Ioi R₀) :
    ∀ᵐ t ∂volume, ∀ i, ∃ q : Fin 4 → ℂ, ∀ R ∈ D, P R i t = profile (z i t) s t q R := by
  classical
  have := hd.to_subtype
  have he (S : Finset D) : ∀ᵐ t ∂volume, ∀ i, ∀ ε : ℝ, 0 < ε → ∃ q : Fin 4 → ℂ,
      ∀ x ∈ S, ‖P x.val i t - profile (z i t) s t q x.val‖ < ε := by
    have hs : ∀ R ∈ S.image Subtype.val, R₀ < R := by
      intro R hR
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hR
      exact hr x.property
    filter_upwards [h _ hs] with t ht i ε hε
    obtain ⟨a,b,c,d,hc,ha⟩ := ht i ε hε
    have hmul : allowed (z i t) s t * c = c ∧ allowed (z i t) s t * d = d := by
      unfold allowed
      split
      · simp
      · next hn =>
        have hc' : c = 0 := Classical.byContradiction fun hne => hn (hc (.inl hne))
        have hd' : d = 0 := Classical.byContradiction fun hne => hn (hc (.inr hne))
        simp [hc',hd']
    refine ⟨![a,b,c,d],fun x hx => ?_⟩
    change ‖P x.val i t - ((x.val : ℂ) * a + b + phase x.val t * (allowed (z i t) s t * c) -
      phase (-x.val) t * (allowed (z i t) s t * d))‖ < ε
    rw [hmul.1, hmul.2]
    exact ha x.val (Finset.mem_image_of_mem _ hx)
  filter_upwards [ae_all_iff.mpr he] with t ht i
  obtain ⟨q,hq⟩ := interpolate (z i t) s t (fun x : D => x.val) (fun x => P x.val i t)
    (fun S => ht S i)
  exact ⟨q,fun R hR => hq ⟨R,hR⟩⟩

private theorem coefficients (h : KPFiniteWeylApprox z s R₀ P) :
    ∃ q : I → ℝ → Fin 4 → ℂ, ∀ R > R₀, ∀ᵐ t ∂volume, ∀ i,
      P R i t = profile (z i t) s t (q i t) R := by
  classical
  obtain ⟨D,hd,hr,hc⟩ := TopologicalSpace.exists_countable_dense_subset (Set.Ioi R₀)
  let Fits (i : I) (t : ℝ) (q : Fin 4 → ℂ) := ∀ R ∈ D, P R i t = profile (z i t) s t q R
  have chooseFit (i : I) (t : ℝ) : ∃ q, (∃ u, Fits i t u) → Fits i t q := by
    by_cases he : ∃ u, Fits i t u
    · exact ⟨he.choose,fun _ => he.choose_spec⟩
    · exact ⟨0,fun h => (he h).elim⟩
  choose q hq using chooseFit
  refine ⟨q,fun R hR => ?_⟩
  have hs : insert R D ⊆ Set.Ioi R₀ := Set.insert_subset hR hr
  filter_upwards [countable_sample h (hd.insert R) hs] with t ht i
  obtain ⟨p,hp⟩ := ht i
  have hf : Fits i t p := fun x hx => hp x (Set.mem_insert_of_mem _ hx)
  have he : Set.EqOn (profile (z i t) s t p) (profile (z i t) s t (q i t)) D :=
    fun x hx => (hf x hx).symm.trans (hq i t ⟨p,hf⟩ x hx)
  exact (hp R (Set.mem_insert _ _)).trans
    (he.closure (continuous_profile _ _ _ _) (continuous_profile _ _ _ _) (hc hR))

end WeylClosure
open WeylClosure

/-- Common coefficients follow from simultaneous approximation on finite
sets of radii and absolute integrability of the unweighted diagonal. -/
theorem kpRankTwoWeylClosure : KPRankTwoWeylClosureStatement := by
  intro W I w v s R₀ m P F hv ha hp hf
  let z := fun i t => v i t w
  obtain ⟨q,hq⟩ := coefficients ha
  let a := fun i t => m⁻¹ * q i t 0
  let b := fun i t => m⁻¹ * q i t 1
  let c := fun i t => m⁻¹ * (allowed (z i t) s t * q i t 2)
  let d := fun i t => m⁻¹ * (allowed (z i t) s t * q i t 3)
  let Q := fun (R : ℝ) i t => (R : ℂ) * a i t + b i t + phase R t * c i t - phase (-R) t * d i t
  have he (R) (hR : R₀ < R) : ∀ᵐ t ∂volume, ∀ i, m⁻¹ * P R i t = Q R i t := by
    filter_upwards [hq R hR] with t ht i
    rw [ht i]
    unfold profile Q a b c d z
    ring
  refine ⟨I,v,s,a,b,c,d,hv,?_,?_,?_⟩
  · intro i t ht
    by_contra hn
    have hz : allowed (z i t) s t = 0 := ite_eq_right hn
    simp [c,d,hz] at ht
  · filter_upwards [hp, eventually_gt_atTop R₀] with R hP hR using (hP.const_mul _).congr (he R hR)
  · intro l
    apply (hf l).congr'
    filter_upwards [eventually_gt_atTop R₀] with R hR
    rw [div_eq_inv_mul, ← lineSum_const_mul]
    apply congrArg (· - F R l)
    apply lineSum_congr
    filter_upwards [he R hR] with t ht i
    rw [mul_left_comm, ht i]
    rfl

end Langlands.KazhdanPatterson
