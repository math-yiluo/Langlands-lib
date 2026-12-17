import Langlands.Covering.KazhdanPatterson.KPLeviCoefficientInduction
import Langlands.Covering.KazhdanPatterson.KPDiffuseWordExpansion

/-! # Passing from two limiting trace formulas to the discrete block identity -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

open MeasureTheory Filter Topology
open scoped Classical

namespace Langlands.KazhdanPatterson

open Global KPLeviClass
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {V : Finset (Global.FinitePlace K)} {r : ℕ}
local notation "Word" => List ({v // v ∉ V} × Fin (r+2) × Bool)
local notation "Places" => Finset (KTheory.NumberFieldPlace K)

namespace KPDiffuseWordExpansion

variable {w : {v // v ∉ V}} {F G : List ({v // v ∉ V} × Fin (r+2) × Bool) → ℂ}

theorem mul_left (h : KPDiffuseWordExpansion V r w F) (a : ℂ) :
    KPDiffuseWordExpansion V r w (fun l => a * F l) := by
  obtain ⟨X,m,μ,d,u,hb,ha,hi⟩ := h
  refine ⟨X,m,μ,fun x => a * d x,u,hb,?_,?_⟩
  · intro p
    filter_upwards [ha p] with x hx hd
    exact hx (right_ne_zero_of_mul hd)
  · intro l
    simp only [mul_assoc,integral_const_mul,(hi l).2]
    exact ⟨(hi l).1.const_mul a,trivial⟩

theorem add (h : KPDiffuseWordExpansion V r w F) (h' : KPDiffuseWordExpansion V r w G) :
    KPDiffuseWordExpansion V r w (fun l => F l + G l) := by
  obtain ⟨X,m,μ,d,u,hb,ha,hi⟩ := h
  obtain ⟨Y,n,ν,e,v,hb',ha',hi'⟩ := h'
  have hl : MeasurableEmbedding (Sum.inl : X → X ⊕ Y) :=
    ⟨Sum.inl_injective, measurable_inl, fun _ h => h.inl_image⟩
  have hr : MeasurableEmbedding (Sum.inr : Y → X ⊕ Y) :=
    ⟨Sum.inr_injective, measurable_inr, fun _ h => h.inr_image⟩
  refine ⟨X ⊕ Y, inferInstance, μ.map Sum.inl + ν.map Sum.inr, Sum.elim d e, Sum.elim u v, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨A,hA⟩ := hb j
    obtain ⟨B,hB⟩ := hb' j
    exact ⟨max A B, ae_add_measure_iff.mpr
      ⟨hl.ae_map_iff.mpr (hA.mono fun x hx => hx.trans (le_max_left _ _)),
        hr.ae_map_iff.mpr (hB.mono fun x hx => hx.trans (le_max_right _ _))⟩⟩
  · intro p
    exact ae_add_measure_iff.mpr ⟨hl.ae_map_iff.mpr (ha p),hr.ae_map_iff.mpr (ha' p)⟩
  · intro l
    let f (x : X ⊕ Y) := Sum.elim d e x *
      (l.map (KPSphericalCuspidalFamily.heckeLetters (Sum.elim u v x))).prod
    have h₁ : Integrable f (μ.map Sum.inl) := hl.integrable_map_iff.mpr (hi l).1
    have h₂ : Integrable f (ν.map Sum.inr) := hr.integrable_map_iff.mpr (hi' l).1
    refine ⟨h₁.add_measure h₂, (integral_add_measure h₁ h₂).trans ?_⟩
    rw [hl.integral_map, hr.integral_map]
    exact congrArg₂ (· + ·) (hi l).2 (hi' l).2

theorem sub (h : KPDiffuseWordExpansion V r w F) (h' : KPDiffuseWordExpansion V r w G) :
    KPDiffuseWordExpansion V r w (fun l => F l - G l) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add (h'.mul_left (-1))

end KPDiffuseWordExpansion

variable [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n] {c : ℤ}
  {hζ : (primitiveRoots n K).Nonempty}

/-- A comparison before separation of the discrete spectrum. Both continuous
corrections are diffuse at a common good place. -/
def KPMixedBlockIdentity (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
    (V : Finset (Global.FinitePlace K)) (r : ℕ) (a : ℂ)
    (L T : List ({v // v ∉ V} × Fin (r+2) × Bool) → ℂ) : Prop :=
  ∃ (w : {v // v ∉ V}) (H G P Q : List ({v // v ∉ V} × Fin (r+2) × Bool) → ℂ),
    KPBlockWordExpansion (KPGenuineBlockSystem hζ c) V r H ∧
    KPBlockWordExpansion (KPGenuineBlockSystem hζ c) V r G ∧
    KPDiffuseWordExpansion V r w P ∧ KPDiffuseWordExpansion V r w Q ∧
    ∀ l, T l + G l + Q l = a * (L l + H l + P l)

namespace KPMixedBlockIdentity

variable {a : ℂ} {L T : List ({v // v ∉ V} × Fin (r+2) × Bool) → ℂ}

/-- Discrete comparison by separating the difference of the spectral integrals. -/
theorem discrete (h : KPMixedBlockIdentity hζ c V r a L T)
    (hl : KPAtomicWordExpansion V r L) (ht : KPAtomicWordExpansion V r T) :
    KPGenuineBlockIdentity hζ c V r a L T := by
  obtain ⟨w,H,G,P,Q,hh,hg,hp,hq,he⟩ := h
  refine KPBlockWordExpansion.of_diffuse (w := w) ((hl.mul_left a).sub ht)
    (hg.sub (hh.mul_left a)) ?_
  have heq : (fun l => a * L l - T l - (G l - a * H l)) = fun l => Q l - a * P l := by
    funext l
    linear_combination -he l
  rw [heq]
  exact hq.sub (hp.mul_left a)

/-- A common system of geometric coefficients compares limits of finite
sums of Levi series. The summands, weights and thresholds may depend on the word. -/
theorem of_leviLimits (C : KPTraceCoverData hζ (r+1) c) (hr : 0 < r)
    (h1 : KPMezoAssumptionOne n (r+1) c) (A : C.LeviCoefficientSystem)
    (ha : ∀ B, A.OrbitalIdentities B)
    {w : {v // v ∉ V}} {P Q : Word → ℂ}
    (hp : KPDiffuseWordExpansion V r w P) (hq : KPDiffuseWordExpansion V r w Q)
    {ι κ : Type*} (s : Finset ι) (t : Finset κ) (b : ι → ℂ) (d : κ → ℂ)
    (G : ι → Word → ℂ) (H : κ → Word → ℂ)
    (hg : ∀ i ∈ s, KPLeviTraceTerm (KPGenuineBlockSystem hζ c) V r (G i))
    (hh : ∀ j ∈ t, KPBlockWordExpansion (KPGenuineBlockSystem hζ c) V r (H j))
    (m : Word → ℕ) (u : ∀ l, Places → Fin (m l) → ℂ) (D : ∀ l, Fin (m l) → C.LeviSeries)
    (hc : ∀ l i, A.Compatible (D l i)) (hm : ∀ l i, (D l i).Matches 1)
    (hL : ∀ l, Tendsto (fun S => ∑ k, u l S k * (D l k).linear S) atTop
      (𝓝 (L l + (∑ j ∈ t, d j * H j l) + P l)))
    (hT : ∀ l, Tendsto (fun S => (a * n) * ∑ k, u l S k * (D l k).covered S) atTop
      (𝓝 (T l + (∑ i ∈ s, b i * G i l) + Q l))) :
    KPMixedBlockIdentity hζ c V r a L T := by
  refine ⟨w,_,_,P,Q,KPBlockWordExpansion.sum t d H hh,
    KPBlockWordExpansion.sum s b G (fun i hi => (hg i hi).expansion),hp,hq,fun l => ?_⟩
  refine tendsto_nhds_unique (hT l) (((hL l).const_mul a).congr' ?_)
  filter_upwards [eventually_all.mpr fun i =>
    A.compare_series (by omega) h1 ha (hc l i) (hm l i)] with S hs
  rw [mul_assoc, Finset.mul_sum (a := (n : ℂ))]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hs, pow_one, mul_left_comm]

end KPMixedBlockIdentity
end Langlands.KazhdanPatterson
