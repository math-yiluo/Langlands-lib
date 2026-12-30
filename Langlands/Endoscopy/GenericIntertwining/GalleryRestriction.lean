import Langlands.Endoscopy.GenericIntertwining.GalleryIntegrals

/-! # Restricting gallery products after continuation in the full parameter space -/

noncomputable section
open Filter Topology
open scoped Classical
namespace Langlands.Endoscopy.GenericIntertwining

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {K M : Subgroup G} {P Q R : LeviParabolic M}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]
    {π : Λ → Representation ℂ M V} {γ : ℂ → Λ}

namespace LeviParabolic

/-- A full-parameter expansion whose denominator is regular on a punctured
neighborhood in the chosen curve. It may vanish at the center. -/
def AlongCurve (P Q : LeviParabolic M) (K : Subgroup G) (π : Λ → Representation ℂ M V)
    (γ : ℂ → Λ) (A : ∀ s, (P.toParabolic.ind (π s)).IntertwiningMap (Q.toParabolic.ind (π s))) : Prop :=
  ∃ d : Λ → ℂ, AnalyticOnNhd ℂ d Set.univ ∧ (∀ᶠ z in 𝓝[≠] (0 : ℂ), d (γ z) ≠ 0) ∧
    ∀ f : ∀ s, P.toParabolic.sections (π s), P.Flat K π f →
      ∃ (n : ℕ) (a : Fin n → Λ → ℂ) (h : Fin n → ∀ s, Q.toParabolic.sections (π s)),
        (∀ i, AnalyticOnNhd ℂ (a i) Set.univ) ∧ (∀ i, Q.Flat K π (h i)) ∧
        ∀ s, d s ≠ 0 → d s • A s (f s) = ∑ i, a i s • h i s

namespace AlongCurve
variable {A A' : ∀ s, (P.toParabolic.ind (π s)).IntertwiningMap (Q.toParabolic.ind (π s))}
    {B : ∀ s, (Q.toParabolic.ind (π s)).IntertwiningMap (R.toParabolic.ind (π s))}

theorem identity (P : LeviParabolic M) (K : Subgroup G) (π : Λ → Representation ℂ M V) (γ : ℂ → Λ) :
    P.AlongCurve P K π γ (fun s => Representation.IntertwiningMap.id (P.toParabolic.ind (π s))) := by
  refine ⟨fun _ => 1, analyticOnNhd_const, Eventually.of_forall fun _ => one_ne_zero, ?_⟩
  intro f hf
  refine ⟨1, fun _ _ => 1, fun _ => f, fun _ => analyticOnNhd_const, fun _ => hf, ?_⟩
  intro s _
  simp

theorem comp (hB : Q.AlongCurve R K π γ B) (hA : P.AlongCurve Q K π γ A) :
    P.AlongCurve R K π γ (fun s => (B s).comp (A s)) := by
  obtain ⟨d, hd, h₀, h₁⟩ := hA
  obtain ⟨e, he, he₀, h₂⟩ := hB
  refine ⟨fun z => e z * d z, he.mul hd, (he₀.and h₀).mono fun _ h => mul_ne_zero h.1 h.2, ?_⟩
  intro f hf
  obtain ⟨n, a, g, ha, hg, hA⟩ := h₁ f hf
  choose m b v hb hv hB using fun i => h₂ (g i) (hg i)
  let I := Σ i : Fin n, Fin (m i)
  let u : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let c (j : I) (z : Λ) := a j.1 z * b j.1 j.2 z
  let w (j : I) := v j.1 j.2
  refine ⟨_, fun i => c (u i), fun i => w (u i),
    fun i => (ha _).mul (hb _ _), fun i => hv _ _, ?_⟩
  intro z hz
  obtain ⟨hz₁, hz₂⟩ := mul_ne_zero_iff.mp hz
  change (e z * d z) • B z (A z (f z)) = ∑ i, c (u i) z • w (u i) z
  rw [u.sum_comp (fun j => c j z • w j z), Fintype.sum_sigma,
    mul_smul, ← map_smul, hA z hz₂, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_comm, hB i z hz₁, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => (mul_smul _ _ _).symm

/-- A compact-picture test of the cleared entry is entire on the full space. -/
private theorem tests (h : P.AlongCurve Q K π γ A) :
    ∃ d : Λ → ℂ, AnalyticOnNhd ℂ d Set.univ ∧ (∀ᶠ z in 𝓝[≠] (0 : ℂ), d (γ z) ≠ 0) ∧
      ∀ f : ∀ s, P.toParabolic.sections (π s), P.Flat K π f → ∀ l : Module.Dual ℂ (K → V),
      ∃ n : Λ → ℂ, AnalyticOnNhd ℂ n Set.univ ∧ ∀ s, d s ≠ 0 →
        d s * l (Q.toParabolic.restrictTo K (π s) (A s (f s))) = n s := by
  obtain ⟨d, hd, h₀, h⟩ := h
  refine ⟨d, hd, h₀, ?_⟩
  intro f hf l
  obtain ⟨n, a, g, ha, hg, he⟩ := h f hf
  let v (i : Fin n) := Q.toParabolic.restrictTo K (π 0) (g i 0)
  refine ⟨fun z => ∑ i, a i z * l (v i), ?_, ?_⟩
  · intro z hz
    exact Finset.analyticAt_fun_sum _ fun i _ => (ha i z hz).mul analyticAt_const
  intro z hz
  have eq (i : Fin n) : Q.toParabolic.restrictTo K (π z) (g i z) = v i :=
    funext fun k => hg i z 0 _ k.property
  have hm : d z • Q.toParabolic.restrictTo K (π z) (A z (f z)) = ∑ i, a i z • v i := by
    rw [← map_smul, he z hz, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, eq i]
  simpa only [map_smul, map_sum, smul_eq_mul] using congrArg l hm

/-- Compare on an ambient neighborhood, or even on a dense subset of one.
The curve need not meet that neighborhood. -/
theorem agree (h : P.AlongCurve Q K π γ A) (h' : P.AlongCurve Q K π γ A')
    (hf : P.HasFlatExtensions K π) (hi : ∀ g : G, ∃ (p : Q.P) (k : K), g = p.val * k.val)
    {t : Λ} (ho : ∀ᶠ s in 𝓝 t, s ∈ closure {s | ∀ f, A s f = A' s f}) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f, A (γ z) f = A' (γ z) f := by
  obtain ⟨d, hd, h₀, a⟩ := h.tests
  obtain ⟨e, he, he₀, b⟩ := h'.tests
  filter_upwards [h₀, he₀] with z hz hw
  intro v
  obtain ⟨f, hF, rfl⟩ := hf (γ z) v
  apply Q.toParabolic.restrictTo_injective K hi
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  rw [map_sub, sub_eq_zero]
  obtain ⟨n, hn, hn'⟩ := a f hF l
  obtain ⟨m, hm, hm'⟩ := b f hF l
  have hc : (fun s => d s * e s * (e s * n s)) = (fun s => d s * e s * (d s * m s)) := by
    have hu := (hd.mul he).mul (he.mul hn)
    have hv := (hd.mul he).mul (hd.mul hm)
    apply hu.eq_of_eventuallyEq hv (z₀ := t)
    refine ho.mono fun s hs => ?_
    refine (closure_minimal (t := {x | d x * e x * (e x * n x) = d x * e x * (d x * m x)})
      ?_ (isClosed_eq hu.continuous hv.continuous) hs : _)
    intro x hx
    change d x * e x * (e x * n x) = d x * e x * (d x * m x)
    by_cases hde : d x * e x = 0
    · rw [hde, zero_mul, zero_mul]
    obtain ⟨hx₁, hx₂⟩ := mul_ne_zero_iff.mp hde
    rw [← hn' x hx₁, ← hm' x hx₂, hx (f x), mul_left_comm (e x) (d x)]
  have h₁ := mul_left_cancel₀ (mul_ne_zero hz hw) (congrFun hc (γ z))
  rw [← hn' _ hz, ← hm' _ hw, mul_left_comm (e (γ z)) (d (γ z))] at h₁
  exact mul_left_cancel₀ hw (mul_left_cancel₀ hz h₁)

theorem meromorphic (h : P.AlongCurve Q K π γ A) (hc : AnalyticOnNhd ℂ γ Set.univ)
    (hf : P.HasFlatExtensions K π) (hi : ∀ g : G, ∃ (p : P.P) (k : K), g = p.val * k.val) :
    P.MeromorphicEntry Q K (π ∘ γ) (fun z => A (γ z)) := by
  obtain ⟨d, hd, h₀, h⟩ := h
  refine ⟨d ∘ γ, hd.comp hc (Set.mapsTo_univ _ _), h₀.exists, ?_⟩
  intro f hF
  obtain ⟨g, hg, he⟩ := hf (γ 0) (f 0)
  obtain ⟨n, a, v, ha, hv, hw⟩ := h g hg
  refine ⟨n, fun i => a i ∘ γ, fun i z => v i (γ z),
    fun i => (ha i).comp hc (Set.mapsTo_univ _ _), fun i z t => hv i (γ z) (γ t), ?_⟩
  intro z hz
  have hfg : f z = g (γ z) := by
    apply P.toParabolic.restrictTo_injective K hi
    funext k
    exact (hF z 0 k k.2).trans (by rw [← he]; exact (hg (γ z) (γ 0) k k.2).symm)
  rw [hfg]
  exact hw (γ z) hz

end AlongCurve
end LeviParabolic

namespace SameLeviFamily
variable {S : Set (LeviParabolic M)} {d : LeviParabolic M → LeviParabolic M → ℕ}
    {J : ∀ s, SameLeviFamily M (π s)}

/-- Compact pictures in the full parameter space with denominators meeting
the chosen curve properly, separately for each ordered pair. -/
structure CurveEntries (K : Subgroup G) (S : Set (LeviParabolic M)) (π : Λ → Representation ℂ M V)
    (γ : ℂ → Λ) (J : ∀ s, SameLeviFamily M (π s)) : Prop where
  analytic : AnalyticOnNhd ℂ γ Set.univ
  extensions : ∀ P ∈ S, P.HasFlatExtensions K π
  iwasawa : ∀ P ∈ S, ∀ g : G, ∃ (p : P.P) (k : K), g = p.val * k.val
  entries : ∀ P ∈ S, ∀ Q ∈ S, P.AlongCurve Q K π γ (fun s => J s P Q)

namespace CurveEntries
variable (c : CurveEntries K S π γ J)

include c in
theorem meromorphic : SameLeviFamily.MeromorphicOn K S (π ∘ γ) (fun z => J (γ z)) :=
  fun P hp Q hq => (c.entries P hp Q hq).meromorphic c.analytic (c.extensions P hp) (c.iwasawa P hp)

include c in
private theorem restrictProducts (hd : ChamberDistance S d)
    (h₀ : ∀ P ∈ S, ∃ t : Λ, ∀ᶠ s in 𝓝 t, s ∈ closure {s | ∀ f, J s P P f = f})
    (h₁ : ∀ P ∈ S, ∀ Q ∈ S, ∀ R ∈ S, d P R = d P Q + d Q R →
      ∃ t : Λ, ∀ᶠ s in 𝓝 t, s ∈ closure {s | ∀ f, J s P R f = J s Q R (J s P Q f)}) :
    AccumulatingProducts S d (π ∘ γ) (fun z => J (γ z)) := by
  have step (P : LeviParabolic M) (hp : P ∈ S) (Q : LeviParabolic M) (hq : Q ∈ S)
      (R : LeviParabolic M) (hr : R ∈ S) (he : d P R = d P Q + d Q R) :
      ∃ s : ℂ, ∃ᶠ z in 𝓝[≠] s, ∀ f, J (γ z) P R f = J (γ z) Q R (J (γ z) P Q f) := by
    obtain ⟨t, ht⟩ := h₁ P hp Q hq R hr he
    exact ⟨0, ((c.entries P hp R hr).agree ((c.entries Q hq R hr).comp (c.entries P hp Q hq))
      (c.extensions P hp) (c.iwasawa R hr) (t := t) ht).frequently⟩
  refine ⟨hd, ?_, ?_⟩
  · intro P hp
    obtain ⟨t, ht⟩ := h₀ P hp
    exact ⟨0, ((c.entries P hp P hp).agree (LeviParabolic.AlongCurve.identity P K π γ)
      (c.extensions P hp) (c.iwasawa P hp) (t := t) ht).frequently⟩
  · intro P hp Q hq R hr hPQ hPR
    refine ⟨step P hp Q hq R hr (by rw [hPR, hPQ, add_comm]), step R hr Q hq P hp ?_⟩
    rw [hd.symm R hr P hp, hd.symm R hr Q hq, hd.symm Q hq P hp, hPQ, hPR]

include c in
theorem of_local (h : LocalProducts S d π J) :
    AccumulatingProducts S d (π ∘ γ) (fun z => J (γ z)) := by
  apply c.restrictProducts h.distance
  · intro P hp
    obtain ⟨t, ht⟩ := h.diagonal P hp
    exact ⟨t, ht.mono fun _ hs => subset_closure hs⟩
  · intro P hp Q hq R hr he
    obtain ⟨t, ht⟩ := h.split P hp Q hq R hr he
    exact ⟨t, ht.mono fun _ hs => subset_closure hs⟩

include c in
/-- A dense ambient product law suffices even if its domain misses the curve. -/
theorem of_dense (hd : ChamberDistance S d) {O : Set Λ} (hO : Dense O)
    (h : ∀ s ∈ O, (J s).AdditiveOn S d ∧ ∀ P ∈ S, ∀ f, J s P P f = f) :
    AccumulatingProducts S d (π ∘ γ) (fun z => J (γ z)) := by
  apply c.restrictProducts hd
  · intro P hp
    exact ⟨0, Eventually.of_forall fun s => closure_mono (fun x hx => (h x hx).2 P hp) (hO s)⟩
  · intro P hp Q hq R hr he
    refine ⟨0, Eventually.of_forall fun s => closure_mono ?_ (hO s)⟩
    intro x hx f
    exact DFunLike.congr_fun ((h x hx).1 P hp Q hq R hr he).symm f

end CurveEntries
end SameLeviFamily
end Langlands.Endoscopy.GenericIntertwining
