import Langlands.Endoscopy.GenericIntertwining.SameLeviProductContinuation
import Langlands.Endoscopy.GenericIntertwining.UnramifiedComparison
import Langlands.Endoscopy.GenericIntertwining.SameLeviGallery

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Set Filter

universe g y t

namespace SameLeviFamily

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type y} [AddCommGroup V] [Module ℂ V]
  {X : Type t} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {M K : Subgroup G} {σ : X → Representation ℂ M V}
  {P Q : LeviParabolic M} {k : G}

private theorem entry_numerator
    {J : ∀ z, SameLeviFamily M (σ z)} {D : X → ℂ}
    (h : ∀ f : ∀ z, P.toParabolic.sections (σ z), P.Flat K σ f →
      ∃ (n : ℕ) (a : Fin n → X → ℂ) (v : Fin n → ∀ z, Q.toParabolic.sections (σ z)),
        (∀ i, AnalyticOnNhd ℂ (a i) univ) ∧ (∀ i, Q.Flat K σ (v i)) ∧
        ∀ z, D z ≠ 0 → D z • J z P Q (f z) = ∑ i, a i z • v i z)
    {f : ∀ z, P.toParabolic.sections (σ z)} (hf : P.Flat K σ f)
    (hk : k ∈ K) (ℓ : V →ₗ[ℂ] ℂ) :
    ∃ A : X → ℂ, AnalyticOnNhd ℂ A univ ∧ ∀ z, D z ≠ 0 →
      A z = D z * ℓ (Q.toParabolic.eval (σ z) (J z P Q (f z)) k) := by
  obtain ⟨n, a, v, ha, hv, he⟩ := h f hf
  refine ⟨fun z => ∑ i, a i z * ℓ (Q.toParabolic.eval (σ 0) (v i 0) k), ?_, ?_⟩
  · exact fun z hz => Finset.analyticAt_fun_sum _ fun i _ => (ha i z hz).mul analyticAt_const
  intro z hz
  rw [← smul_eq_mul (D z), ← map_smul]
  change _ = ℓ (Q.toParabolic.eval (σ z) (D z • J z P Q (f z)) k)
  rw [he z hz, Parabolic.eval_sum_smul, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, hv i 0 z k hk]

end SameLeviFamily

open SameLeviFamily

/-- Analytic continuation of a same-Levi product with a common domain of
regularity independent of the section and scalar test. -/
theorem sameLeviProductContinuation : SameLeviProductContinuationStatement.{g,y,t} := by
  intro G _ _ _ _ V _ _ X _ _ M K S σ J P Q R hm hp hq hr hflat hpk h
  obtain ⟨a, ha, ha₀, hA⟩ := hm P hp R hr
  obtain ⟨b, hb, hb₀, hB⟩ := hm P hp Q hq
  obtain ⟨c, hc, hc₀, hC⟩ := hm Q hq R hr
  obtain ⟨z₁, hb₁, hc₁⟩ := (isOpen_dense_ne_zero hb hb₀ hc hc₀).2.nonempty
  obtain ⟨ho, hd⟩ := isOpen_dense_ne_zero ha ha₀ (hb.mul hc) ⟨z₁, mul_ne_zero hb₁ hc₁⟩
  refine ⟨_, ho, hd, ?_⟩
  rintro z₀ ⟨ha', hbc'⟩ u
  obtain ⟨f, hf, rfl⟩ := hflat z₀ u
  apply R.sections_ext_of_eval_eq hpk
  intro k hk
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  rw [map_sub, sub_eq_zero]
  obtain ⟨A, hA', hAeq⟩ := entry_numerator (J := J) hA hf hk ℓ
  obtain ⟨n, d, v, hd', hv, he⟩ := hB f hf
  choose C hC' hCeq using fun i => entry_numerator (J := J) hC (hv i) hk ℓ
  let B (z : X) := ∑ i, d i z * C i z
  have hB' : AnalyticOnNhd ℂ B univ :=
    fun z hz => Finset.analyticAt_fun_sum _ fun i _ => (hd' i z hz).mul (hC' i z hz)
  have hBeq (z : X) (hz : b z * c z ≠ 0) :
      B z = b z * c z * ℓ (R.toParabolic.eval (σ z) (J z Q R (J z P Q (f z))) k) := by
    obtain ⟨hbz, hcz⟩ := mul_ne_zero_iff.mp hz
    rw [mul_comm (b z), mul_assoc, ← smul_eq_mul (b z), ← map_smul]
    change _ = c z * ℓ (R.toParabolic.eval (σ z) (b z • J z Q R (J z P Q (f z))) k)
    rw [← map_smul, he z hbz, map_sum]
    simp only [map_smul, Parabolic.eval_sum_smul, map_sum, smul_eq_mul, Finset.mul_sum, B]
    exact Finset.sum_congr rfl fun i _ => by rw [hCeq i z hcz, mul_left_comm]
  obtain ⟨U, hu, hne, heq⟩ := h f hf k hk ℓ
  obtain ⟨z, hzu, hz⟩ := (dense_iff_inter_open.mp hd) U hu hne
  have heq' := ((hb.mul hc).mul hA').eqOn_of_preconnected_of_eventuallyEq (ha.mul hB')
    isPreconnected_univ (mem_univ z) (by
      filter_upwards [hu.mem_nhds hzu, ho.mem_nhds hz] with w hw hx
      simp only [hAeq w hx.1, hBeq w hx.2, heq w hw, mul_left_comm (b w * c w) (a w)])
    (mem_univ z₀)
  simp only [hAeq z₀ ha', hBeq z₀ hbc', mul_left_comm (b z₀ * c z₀) (a z₀)] at heq'
  exact mul_left_cancel₀ hbc' (mul_left_cancel₀ ha' heq')

namespace SameLeviFamily.MeromorphicOn

open MeasureTheory

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type y} [AddCommGroup V] [Module ℂ V]
  {X : Type t} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {M K : Subgroup G} {S : Set (LeviParabolic M)}
  {σ : X → Representation ℂ M V} {J : ∀ z, SameLeviFamily M (σ z)}
  {P Q R : LeviParabolic M}

/-- In the integral application the whole triple can have a common open
region of convergence. It may be different for every triple. -/
theorem product_of_open (hm : MeromorphicOn K S σ J)
    (hp : P ∈ S) (hq : Q ∈ S) (hr : R ∈ S) (hflat : P.HasFlatExtensions K σ)
    (hpk : ∀ x : G, ∃ a ∈ R.P, ∃ k ∈ K, x = a * k)
    (h : ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∀ z ∈ U, ∀ f, J z P R f = J z Q R (J z P Q f)) :
    ∃ U : Set X, IsOpen U ∧ Dense U ∧ ∀ z ∈ U, ∀ f, J z P R f = J z Q R (J z P Q f) := by
  apply sameLeviProductContinuation hm hp hq hr hflat hpk
  obtain ⟨U, ho, hn, he⟩ := h
  intro f _ k _ ℓ
  exact ⟨U, ho, hn, fun z hz => by rw [he z hz]⟩

private theorem on_diagonal {π : Representation ℂ M V} (hM : IsClosed (M : Set G))
    (hs : IsSmooth π) [MeasurableSpace (WeylQuotient P.N P.N 1)]
    {ν : Measure (WeylQuotient P.N P.N 1)} (hν : ν univ = 1)
    {A : (P.toParabolic.ind π).IntertwiningMap (P.toParabolic.ind π)}
    (hA : P.Realizes P π ν A) (f : P.toParabolic.sections π) : A f = f := by
  have : IsProbabilityMeasure ν := ⟨hν⟩
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change P.toParabolic.eval π (A f) x = P.toParabolic.eval π f x
  obtain ⟨F, hF, hi⟩ := hA f x
  refine hi.unique (Plancherel.StandardIntertwining.compactCofinal hM) hs ?_
  have hf : F = fun _ => P.toParabolic.eval π f x := by
    funext t
    induction t using Quotient.inductionOn with
    | _ n =>
      have hn : (Quotient.mk _ n : WeylQuotient P.N P.N 1) = Quotient.mk _ (1 : P.N) := by
        apply Quotient.sound
        apply QuotientGroup.rightRel_apply.mpr
        simp [Subgroup.mem_subgroupOf, movedRadical]
      rw [hn, hF]
      simp
  rw [hf]
  intro ℓ
  exact ⟨integrable_const _, by rw [integral_const, probReal_univ, one_smul]⟩

variable [∀ U W : LeviParabolic M, MeasurableSpace (WeylQuotient U.N W.N 1)]
  {μ : ∀ U W : LeviParabolic M, Measure (WeylQuotient U.N W.N 1)}

/-- The mass-one measure on the diagonal quotient gives the generic identity
operator. Only this one entry has to be realized by an integral. -/
theorem diagonal_of_realizes (hm : MeromorphicOn K S σ J) (hp : P ∈ S)
    (hflat : P.HasFlatExtensions K σ) (hpk : ∀ x : G, ∃ a ∈ P.P, ∃ k ∈ K, x = a * k)
    (hM : IsClosed (M : Set G)) (hs : ∀ z, IsSmooth (σ z))
    {ν : Measure (WeylQuotient P.N P.N 1)} (hν : ν univ = 1)
    (hi : ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∀ z ∈ U, P.Realizes P (σ z) ν (J z P P)) :
    ∃ U : Set X, IsOpen U ∧ Dense U ∧ ∀ z ∈ U, ∀ f, J z P P f = f := by
  obtain ⟨D, hd, hd₀, h⟩ := hm P hp P hp
  obtain ⟨ho, hden⟩ := isOpen_dense_ne_zero hd hd₀ hd hd₀
  obtain ⟨W, hw, hw₀, hi⟩ := hi
  obtain ⟨w, hww, hwd⟩ := dense_iff_inter_open.mp hden W hw hw₀
  refine ⟨_, ho, hden, ?_⟩
  intro z hz u
  obtain ⟨f, hf, rfl⟩ := hflat z u
  apply P.sections_ext_of_eval_eq hpk
  intro k hk
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  rw [map_sub, sub_eq_zero]
  obtain ⟨A, ha, heq⟩ := entry_numerator (J := J) h hf hk ℓ
  have hc : AnalyticOnNhd ℂ (fun _ : X => ℓ (P.toParabolic.eval (σ z) (f z) k)) univ :=
    analyticOnNhd_const
  have he := ha.eqOn_of_preconnected_of_eventuallyEq (hd.mul hc) isPreconnected_univ
    (mem_univ w) (by
      filter_upwards [hw.mem_nhds hww, ho.mem_nhds hwd] with t ht ht'
      rw [heq t ht'.1, on_diagonal hM (hs t) hν (hi t ht) (f t), hf t z k hk]) (mem_univ z)
  rw [heq z hz.1] at he
  exact mul_left_cancel₀ hz.1 he

omit [NormedSpace ℂ X] in
private theorem finite_family {α : Type*} {T : Set α} (ht : T.Finite) (p : α → X → Prop)
    (h : ∀ a ∈ T, ∃ U, IsOpen U ∧ Dense U ∧ ∀ z ∈ U, p a z) :
    ∃ U, IsOpen U ∧ Dense U ∧ ∀ z ∈ U, ∀ a ∈ T, p a z := by
  induction T, ht using Set.Finite.induction_on with
  | empty => exact ⟨univ, isOpen_univ, dense_univ, by simp⟩
  | @insert a T _ _ ih =>
    obtain ⟨U, hu, hud, ha⟩ := h a (mem_insert _ _)
    obtain ⟨W, hw, hwd, hW⟩ := ih fun b hb => h b (mem_insert_of_mem _ hb)
    refine ⟨U ∩ W, hu.inter hw, hud.inter_of_isOpen_right hwd hw, ?_⟩
    rintro z ⟨hz, hz'⟩ b (rfl | hb)
    · exact ha z hz
    · exact hW z hz' b hb

/-- A single dense open set as in the conclusion of `HasUnramifiedProducts`.
Only additive triples need open comparisons. -/
theorem products_of_open (hm : MeromorphicOn K S σ J)
    (d : LeviParabolic M → LeviParabolic M → ℕ) (hS : S.Finite)
    (hflat : ∀ P ∈ S, P.HasFlatExtensions K σ)
    (hpk : ∀ P ∈ S, ∀ x : G, ∃ a ∈ P.P, ∃ k ∈ K, x = a * k)
    (hM : IsClosed (M : Set G)) (hs : ∀ z, IsSmooth (σ z))
    (hμ : ∀ P ∈ S, μ P P univ = 1) (hi : RealizesOn S σ μ J)
    (h : ∀ P ∈ S, ∀ Q ∈ S, ∀ R ∈ S, d P R = d P Q + d Q R →
      ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∀ z ∈ U, ∀ f, J z P R f = J z Q R (J z P Q f)) :
    ∃ U : Set X, IsOpen U ∧ Dense U ∧ ∀ z ∈ U,
      (J z).AdditiveOn S d ∧ ∀ P ∈ S, ∀ f, J z P P f = f := by
  obtain ⟨D, hD, hd, hdiag⟩ := finite_family hS (fun P z => ∀ f, J z P P f = f)
    fun P hp => hm.diagonal_of_realizes hp (hflat P hp) (hpk P hp) hM hs (hμ P hp) (hi P hp P hp)
  let T := {t : LeviParabolic M × LeviParabolic M × LeviParabolic M | t ∈ S ×ˢ S ×ˢ S ∧
    d t.1 t.2.2 = d t.1 t.2.1 + d t.2.1 t.2.2}
  have ht : T.Finite := (hS.prod (hS.prod hS)).subset fun _ h => h.1
  obtain ⟨U, hu, hd', he⟩ := finite_family ht
    (fun t z => ∀ f, J z t.1 t.2.2 f = J z t.2.1 t.2.2 (J z t.1 t.2.1 f)) (by
      rintro ⟨P, Q, R⟩ ⟨⟨hp, hq, hr⟩, he⟩
      exact hm.product_of_open hp hq hr (hflat P hp) (hpk R hr) (h P hp Q hq R hr he))
  refine ⟨U ∩ D, hu.inter hD, hd'.inter_of_isOpen_right hd hD, ?_⟩
  rintro z ⟨hz, hz'⟩
  refine ⟨?_, hdiag z hz'⟩
  intro P hp Q hq R hr hdist
  exact Representation.IntertwiningMap.ext (LinearMap.ext fun f =>
    (he z hz (P, Q, R) ⟨⟨hp, hq, hr⟩, hdist⟩ f).symm)

end SameLeviFamily.MeromorphicOn

end Langlands.Endoscopy.GenericIntertwining
