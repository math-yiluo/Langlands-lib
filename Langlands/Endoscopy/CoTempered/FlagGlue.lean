import Langlands.Endoscopy.CoTempered.FlagRaw

/-! # Agreement and gluing of meromorphic entries on repeated flag pairs -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.MeromorphicPair
open GenericIntertwining Plancherel.StandardIntertwining MeasureTheory Filter _root_.Topology

universe g r
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type r} [AddCommGroup V] [Module ℂ V]
  {K M : Subgroup G} {b : ℕ+} {k : ℕ} {π : Parameters b k → Representation ℂ M V}
  {P Q : LeviParabolic M}
local notation "Λ" => Parameters b k

variable {I J : ∀ p, (P.toParabolic.ind (π p)).IntertwiningMap (Q.toParabolic.ind (π p))}

/-- Altering entries on the zero set of an entire function does not affect
meromorphy in the compact picture. -/
theorem congr_offZeros (hI : MeromorphicPair K P Q π I)
    (eq : OffZeros (fun p => I p = J p)) : MeromorphicPair K P Q π J := by
  obtain ⟨d,hd,nd,h⟩ := hI
  obtain ⟨c,hc,nc,he⟩ := eq
  have h₁ : OffZeros (fun p => d p ≠ 0) := ⟨d,hd,nd,fun _ => id⟩
  have h₂ : OffZeros (fun p => c p ≠ 0) := ⟨c,hc,nc,fun _ => id⟩
  obtain ⟨_,_,⟨x,hx⟩,hy⟩ := h₂.and h₁
  refine ⟨c * d,hc.mul hd,⟨x,mul_ne_zero (hy x hx).1 (hy x hx).2⟩,?_⟩
  intro f hf
  obtain ⟨n,a,v,ha,hv,hf'⟩ := h f hf
  refine ⟨n,fun i p => c p * a i p,v,fun i => hc.mul (ha i),hv,?_⟩
  intro p hp
  obtain ⟨hp₁,hp₂⟩ := mul_ne_zero_iff.mp hp
  rw [Pi.mul_apply,← he p hp₁,mul_smul,hf' p hp₂,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => (mul_smul _ _ _).symm

private theorem coefficients (hI : MeromorphicPair K P Q π I) :
    ∃ d : Λ → ℂ, AnalyticOnNhd ℂ d Set.univ ∧ (∃ p, d p ≠ 0) ∧
    ∀ f : ∀ p, P.toParabolic.sections (π p), P.Flat K π f →
    ∀ g ∈ K, ∀ ℓ : Module.Dual ℂ V, ∃ a : Λ → ℂ, AnalyticOnNhd ℂ a Set.univ ∧
      ∀ p, d p ≠ 0 → d p * ℓ (Q.toParabolic.eval (π p) (I p (f p)) g) = a p := by
  obtain ⟨d,hd,nd,h⟩ := hI
  refine ⟨d,hd,nd,?_⟩
  intro f hf g hg ℓ
  obtain ⟨n,a,v,ha,hv,hf'⟩ := h f hf
  let L (p : Λ) : Q.toParabolic.sections (π p) →ₗ[ℂ] ℂ :=
    ℓ.comp ({ toFun := fun y => Q.toParabolic.eval (π p) y g
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl } : Q.toParabolic.sections (π p) →ₗ[ℂ] _)
  refine ⟨fun p => ∑ i, a i p * L 0 (v i 0),
    Finset.analyticOnNhd_fun_sum _ fun i _ => (ha i).mul analyticOnNhd_const,?_⟩
  intro p hp
  have hl (i : Fin n) : L p (v i p) = L 0 (v i 0) := congrArg ℓ (hv i p 0 g hg)
  have he := congrArg (L p) (hf' p hp)
  simp only [map_smul,map_sum,smul_eq_mul,hl] at he
  exact he

/-- The exceptional set for equality is independent of the input vector,
the evaluation point and the dual functional. -/
theorem agree (hI : MeromorphicPair K P Q π I) (hJ : MeromorphicPair K P Q π J)
    (flat : P.HasFlatExtensions K π)
    (iw : ∀ g : G, ∃ a ∈ Q.P, ∃ t ∈ K, g = a * t)
    {x : Λ} (eq : ∀ᶠ p in 𝓝 x, I p = J p) :
    OffZeros (fun p => I p = J p) := by
  obtain ⟨d,hd,nd,h⟩ := coefficients hI
  obtain ⟨e,he,ne,h'⟩ := coefficients hJ
  have h₁ : OffZeros (fun p => d p ≠ 0) := ⟨d,hd,nd,fun _ => id⟩
  have h₂ : OffZeros (fun p => e p ≠ 0) := ⟨e,he,ne,fun _ => id⟩
  apply (h₁.and h₂).imp
  rintro p ⟨hp,hp'⟩
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  obtain ⟨f,hf,rfl⟩ := flat p v
  apply Q.sections_ext_of_eval_eq iw
  intro g hg
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  rw [map_sub,sub_eq_zero]
  obtain ⟨a,ha,ea⟩ := h f hf g hg ℓ
  obtain ⟨c,hc,ec⟩ := h' f hf g hg ℓ
  have hz : d p * e p * (e p * a p - d p * c p) = 0 := by
    refine ((hd.mul he).mul ((he.mul ha).sub (hd.mul hc))).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ x) ?_ (Set.mem_univ p)
    filter_upwards [eq] with q hq
    change d q * e q * (e q * a q - d q * c q) = 0
    by_cases hq' : d q * e q = 0
    · rw [hq',zero_mul]
    obtain ⟨hdq,heq⟩ := mul_ne_zero_iff.mp hq'
    rw [← ea q hdq,← ec q heq,hq,mul_left_comm (e q),sub_self,mul_zero]
  have hd' := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero hp hp'))
  rw [← ea p hp,← ec p hp',mul_left_comm] at hd'
  exact mul_left_cancel₀ hp' (mul_left_cancel₀ hp hd')

variable [MeasurableSpace (WeylQuotient P.N Q.N 1)] {μ : Measure (WeylQuotient P.N Q.N 1)}

private theorem unique (closed : IsClosed (M : Set G)) (p : Λ) (smooth : IsSmooth (π p))
    (hI : P.Realizes Q (π p) μ (I p)) (hJ : P.Realizes Q (π p) μ (J p)) : I p = J p := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext g
  obtain ⟨F,hF,hv⟩ := hI f g
  exact hv.unique (compactCofinal closed) smooth ((hasWeylIntegral_iff_of_formula F hF).mp (hJ f g))

/-- At each parameter in the union select an occurrence whose initial
formula applies. Elsewhere use the distinguished occurrence. -/
def patch {ι : Type*} (S : Set ι) (i₀ : ι) (U : ι → Set Λ)
    (T : ι → ∀ p, (P.toParabolic.ind (π p)).IntertwiningMap (Q.toParabolic.ind (π p)))
    (p : Λ) : (P.toParabolic.ind (π p)).IntertwiningMap (Q.toParabolic.ind (π p)) := by
  classical
  exact if h : ∃ i ∈ S, p ∈ U i then T h.choose p else T i₀ p

/-- Glue the initial formulas for finitely many occurrences of the same
ordered pair. Each chamber need only overlap one distinguished chamber
on an open set, and all occurrences use one measure. -/
theorem glue {ι : Type*} {S : Set ι} (fin : S.Finite) {i₀ : ι} (h₀ : i₀ ∈ S)
    (closed : IsClosed (M : Set G)) (smooth : ∀ p, IsSmooth (π p))
    (flat : P.HasFlatExtensions K π) (iw : ∀ g : G, ∃ a ∈ Q.P, ∃ t ∈ K, g = a * t)
    (U : ι → Set Λ) (overlap : ∀ i ∈ S, (interior (U i₀ ∩ U i)).Nonempty)
    (T : ι → ∀ p, (P.toParabolic.ind (π p)).IntertwiningMap (Q.toParabolic.ind (π p)))
    (mer : ∀ i ∈ S, MeromorphicPair K P Q π (T i))
    (raw : ∀ i ∈ S, ∀ p ∈ U i, P.Realizes Q (π p) μ (T i p)) :
    ∃ J, MeromorphicPair K P Q π J ∧ ∀ i ∈ S, ∀ p ∈ U i, P.Realizes Q (π p) μ (J p) := by
  classical
  have hall : OffZeros (fun p => ∀ i ∈ S, T i₀ p = T i p) := by
    refine OffZeros.forall_mem fin ?_
    intro i hi
    obtain ⟨x,hx⟩ := overlap i hi
    apply (mer i₀ h₀).agree (mer i hi) flat iw (x := x)
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with p hp
    exact unique (I := T i₀) (J := T i) closed p (smooth p)
      (raw i₀ h₀ p hp.1) (raw i hi p hp.2)
  refine ⟨patch S i₀ U T,(mer i₀ h₀).congr_offZeros (hall.imp ?_),?_⟩
  · intro p hp
    unfold patch
    split
    · rename_i h
      exact hp _ h.choose_spec.1
    · rfl
  · intro i hi p hp
    have h : ∃ j ∈ S, p ∈ U j := ⟨i,hi,hp⟩
    unfold patch
    rw [dite_eq_left h]
    exact raw _ h.choose_spec.1 p h.choose_spec.2

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.MeromorphicPair
