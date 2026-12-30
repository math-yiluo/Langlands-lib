import Langlands.Endoscopy.GenericIntertwining.PadicSourceGallery
import Langlands.Endoscopy.GenericIntertwining.AdjacentFrame
import Langlands.Endoscopy.GenericIntertwining.UnramifiedComparison
import Langlands.Endoscopy.GenericIntertwining.ClassicalWeightData
import Langlands.LocalFactor.CommonClosureSpectralAnalyticProof

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure Langlands.LocalFactor.CommonClosureSpectral
open Langlands.LocalFactor.CommonClosureWeilDeligne Langlands.LocalFactor.CommonClosureGammaAnalytic
open Langlands.Endoscopy.LocalFactor
open ClassicalTits ClassicalWeight ArthurNormalization Aubert.General
open Filter _root_.Topology
open scoped Classical

universe u v g y t w l

section
variable {X : Type*} [TopologicalSpace X] {α : Type*} {S : Set α}

private theorem denseOpen_all (P : α → X → Prop) (hS : S.Finite)
    (h : ∀ i ∈ S, ∃ U, IsOpen U ∧ Dense U ∧ ∀ x ∈ U, P i x) :
    ∃ U, IsOpen U ∧ Dense U ∧ ∀ x ∈ U, ∀ i ∈ S, P i x := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨Set.univ, isOpen_univ, dense_univ, by simp⟩
  | @insert i S _ _ ih =>
    obtain ⟨U, ho, hd, hu⟩ := h i (Set.mem_insert _ _)
    obtain ⟨V, ho', hd', hv⟩ := ih (fun j hj => h j (Set.mem_insert_of_mem _ hj))
    refine ⟨U ∩ V, ho.inter ho', hd.inter_of_isOpen_right hd' ho', ?_⟩
    intro x hx j hj
    rcases Set.mem_insert_iff.mp hj with rfl | hj
    · exact hu x hx.1
    · exact hv x hx.2 _ hj
end

section
variable {G : Type g} [Group G] [TopologicalSpace G] {η : Type w}
    {std : η → Parabolic G} {M : Subgroup G}

private theorem onChambers_additive
    (hc : ChamberDistance (parabolicsWithLevi std M) (chamberDistance std M))
    (f : Subgroup G → Subgroup G → Subgroup G → ℂ) :
    ScalarAdditiveOn (parabolicsWithLevi std M) (chamberDistance std M)
      (rootFactorProduct std M f) := by
  intro P hP Q hQ R hR he
  let A := separatingLevis std M P Q
  let B := separatingLevis std M Q R
  let C := separatingLevis std M P R
  have hA : A.Finite := separatingLevis_finite hc hP hQ
  have hB : B.Finite := separatingLevis_finite hc hQ hR
  change C.ncard = A.ncard + B.ncard at he
  have hsub : C ⊆ A ∪ B := by
    intro L h
    by_cases e : P.P ⊓ L = Q.P ⊓ L
    · exact Or.inr ⟨h.1, fun hh => h.2 (e.trans hh)⟩
    · exact Or.inl ⟨h.1, e⟩
  have hu : C = A ∪ B :=
    Set.eq_of_subset_of_ncard_le hsub ((Set.ncard_union_le A B).trans he.ge) (hA.union hB)
  have hd := (Set.ncard_union_eq_iff hA hB).mp (hu ▸ he)
  change (∏ᶠ L ∈ C, f L (P.P ⊓ L) (R.P ⊓ L)) =
    (∏ᶠ L ∈ B, f L (Q.P ⊓ L) (R.P ⊓ L)) * (∏ᶠ L ∈ A, f L (P.P ⊓ L) (Q.P ⊓ L))
  rw [hu, finprod_mem_union hd hA hB, mul_comm]
  congr 1
  · apply finprod_mem_congr rfl
    intro L h
    have e : P.P ⊓ L = Q.P ⊓ L := by
      by_contra hn
      exact Set.disjoint_left.mp hd ⟨h.1, hn⟩ h
    rw [e]
  · apply finprod_mem_congr rfl
    intro L h
    have e : Q.P ⊓ L = R.P ⊓ L := by
      by_contra hn
      exact Set.disjoint_left.mp hd h ⟨h.1, hn⟩
    rw [e]
end

section

variable {ι : Type t} [Fintype ι]
  {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

private theorem nonzero_spectral {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : Module.End ℂ V) (q : ℝ) (hq : 1 < q) {f : (ι → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f Set.univ) (hs : Function.Surjective f) :
    ∃ U, IsOpen U ∧ Dense U ∧ ∀ z ∈ U, spectralL A q hq (f z) ≠ 0 := by
  let D := spectralReciprocal A q hq
  have ha : AnalyticOnNhd ℂ (fun z => D.denominator (f z)) Set.univ :=
    fun z hz => (D.entire.analyticAt _).comp (hf z hz)
  obtain ⟨w, hw⟩ := D.nonzero
  obtain ⟨z, rfl⟩ := hs w
  have hd : ∃ z, D.denominator (f z) ≠ 0 := ⟨z, hw⟩
  obtain ⟨ho, h⟩ := isOpen_dense_ne_zero ha hd ha hd
  exact ⟨_, ho, h, fun _ hz => inv_ne_zero hz.1⟩

private theorem nonzero_rankOne (C : Conventions.{u,v} F E) (A : Pair.{u,v} F E)
    (hA : A.toFiniteRepresentation.IsContinuous) {n : ℕ} {wt : ι → Lattice n}
    {β : Weight n} (hw : ∃ i, β (wt i) ≠ 0) :
    ∃ U, IsOpen U ∧ Dense U ∧ ∀ z ∈ U, rankOneFactor C A hA (blockExponent wt β z) ≠ 0 := by
  have ha : AnalyticOnNhd ℂ (blockExponent wt β) Set.univ := by
    intro z _
    apply Finset.analyticAt_fun_sum
    intro i _
    exact (analyticAt_pi_iff.mp (show AnalyticAt ℂ id z from analyticAt_id) i).mul analyticAt_const
  have hs : Function.Surjective (blockExponent wt β) := by
    obtain ⟨i, hi⟩ := hw
    intro x
    have hn : (β (wt i) : ℂ) ≠ 0 := by exact_mod_cast hi
    refine ⟨fun j => if i = j then x / (β (wt i) : ℂ) else 0, ?_⟩
    simp [blockExponent, ite_mul, div_mul_cancel₀ x hn]
  have hs' : Function.Surjective (fun z => 1 + blockExponent wt β z) := by
    intro x
    obtain ⟨z, hz⟩ := hs (x - 1)
    exact ⟨z, by dsimp only; rw [hz, add_comm, sub_add_cancel]⟩
  have hL (f : (ι → ℂ) → ℂ) (h : AnalyticOnNhd ℂ f Set.univ) (hs : Function.Surjective f) :
      ∃ U, IsOpen U ∧ Dense U ∧ ∀ z ∈ U, pairL F E A C.Φ (f z) ≠ 0 :=
    nonzero_spectral _ _ (card_gt_one F E) h hs
  obtain ⟨U, ho, hd, hu⟩ := hL _ ha hs
  obtain ⟨V, ho', hd', hv⟩ := hL _ (fun z hz => analyticAt_const.add (ha z hz)) hs'
  refine ⟨U ∩ V, ho.inter ho', hd.inter_of_isOpen_right hd' ho', fun z hz => ?_⟩
  exact div_ne_zero (mul_ne_zero (hu z hz.1) (Units.ne_zero _))
    (mul_ne_zero (Units.ne_zero _) (hv z hz.2))

variable {G : Type g} [Group G] [TopologicalSpace G] {η : Type w}
  {std : η → Parabolic G} {M : Subgroup G}
  {k : Kind} {n : ℕ} {B : Type l} [Field B]

private theorem nonzero_onChambers
    (hc : ChamberDistance (parabolicsWithLevi std M) (chamberDistance std M))
    (C : Conventions.{u,v} F E) (A : Frame k n B G) (L : Levi k n) (wt : ι → Lattice n)
    (pair : Weight n → Pair.{u,v} F E)
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
    (hw : ∀ β ∈ (coroots k n).image (restrict L), β ≠ 0 → ∃ i, β (wt i) ≠ 0) :
    ∃ U, IsOpen U ∧ Dense U ∧ ∀ z ∈ U, ∀ P ∈ parabolicsWithLevi std M,
      ∀ Q ∈ parabolicsWithLevi std M,
      normalizingFactor std M C (frameWeightData A L wt pair cont) z P Q ≠ 0 := by
  let D := ((coroots k n).image (restrict L)).erase 0
  obtain ⟨U, ho, hd, hu⟩ := denseOpen_all
    (fun β z => rankOneFactor C (pair β) (cont β) (blockExponent wt β z) ≠ 0) D.finite_toSet
    (fun β hβ => nonzero_rankOne _ _ _ (hw β (Finset.mem_erase.mp hβ).2 (Finset.mem_erase.mp hβ).1))
  refine ⟨U, ho, hd, ?_⟩
  intro z hz P hP Q hQ
  unfold normalizingFactor rootFactorProduct
  rw [finprod_mem_eq_finite_toFinset_prod _ (separatingLevis_finite hc hP hQ)]
  apply Finset.prod_ne_zero_iff.mpr
  intro T _
  unfold leviFactor
  apply Finset.prod_ne_zero_iff.mpr
  intro β hβ
  apply hu z hz β
  change β ∈ leviWeights A L T (P.P ⊓ T) at hβ
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hβ
  obtain ⟨hr, ⟨x, hx, _, hp⟩, _⟩ := Finset.mem_filter.mp hr
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image_of_mem _ hr⟩
  intro he
  have h := congrFun he x
  change (if x ∈ L.splitCenter then dotProduct r x else 0) = 0 at h
  exact hp.ne' ((ite_eq_left hx).symm.trans h)

end

section
variable {G : Type g} [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G] {M K : Subgroup G}
  {V : Type y} [AddCommGroup V] [Module ℂ V]
  {X : Type t} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {S : Set (LeviParabolic M)} {P Q R : LeviParabolic M}
  {σ : X → Representation ℂ M V} {J : ∀ z, SameLeviFamily M (σ z)} {z₀ : X}

private def testedAt (K : Subgroup G) (σ : X → Representation ℂ M V) (z₀ : X)
    (P : LeviParabolic M) (f : ∀ z, P.toParabolic.sections (σ z)) : Prop :=
  ∀ k ∈ K, ∀ ℓ : V →ₗ[ℂ] ℂ,
    AnalyticAt ℂ (fun z => ℓ (P.toParabolic.eval (σ z) (f z) k)) z₀

private theorem tested_flat {f : ∀ z, P.toParabolic.sections (σ z)} (hf : P.Flat K σ f) :
    testedAt K σ z₀ P f := by
  intro k hk ℓ
  apply (analyticAt_const (v := ℓ (P.toParabolic.eval (σ z₀) (f z₀) k))).congr
  exact Eventually.of_forall (fun z => congrArg ℓ (hf z₀ z k hk))

private theorem tested_sum {f : ∀ z, P.toParabolic.sections (σ z)} {m : ℕ}
    {a : Fin m → X → ℂ} {u : Fin m → ∀ z, P.toParabolic.sections (σ z)}
    (ha : ∀ i, AnalyticAt ℂ (a i) z₀) (hu : ∀ i, testedAt K σ z₀ P (u i))
    (he : ∀ᶠ z in 𝓝 z₀, f z = ∑ i, a i z • u i z) :
    testedAt K σ z₀ P f := by
  intro k hk ℓ
  apply (Finset.analyticAt_fun_sum Finset.univ (fun i _ => (ha i).mul (hu i k hk ℓ))).congr
  filter_upwards [he] with z hz
  simp only [hz, Parabolic.eval_sum_smul, map_sum, map_smul, smul_eq_mul, Pi.mul_apply]

private theorem tested_single (hJ : SameLeviFamily.HolomorphicAt K S σ J z₀)
    (hP : P ∈ S) (hQ : Q ∈ S) {f : ∀ z, P.toParabolic.sections (σ z)} (hf : P.Flat K σ f) :
    testedAt K σ z₀ Q (fun z => J z P Q (f z)) := by
  obtain ⟨m, a, u, ha, hu, he⟩ := hJ P hP Q hQ f hf
  exact tested_sum ha (fun i => tested_flat (hu i)) he

private theorem tested_double (hJ : SameLeviFamily.HolomorphicAt K S σ J z₀)
    (hP : P ∈ S) (hQ : Q ∈ S) (hR : R ∈ S)
    {f : ∀ z, P.toParabolic.sections (σ z)} (hf : P.Flat K σ f) :
    testedAt K σ z₀ R (fun z => J z Q R (J z P Q (f z))) := by
  obtain ⟨m, a, u, ha, hu, he⟩ := hJ P hP Q hQ f hf
  refine tested_sum (u := fun i z => J z Q R (u i z)) ha
    (fun i => tested_single hJ hQ hR (hu i)) ?_
  filter_upwards [he] with z hz
  simp only [hz, map_sum, map_smul]

private theorem tested_equal {f g : ∀ z, P.toParabolic.sections (σ z)}
    (hp : ∀ x : G, ∃ a ∈ P.P, ∃ k ∈ K, x = a * k)
    (hf : testedAt K σ z₀ P f) (hg : testedAt K σ z₀ P g)
    (he : ∃ᶠ z in 𝓝 z₀, f z = g z) : f z₀ = g z₀ := by
  apply P.sections_ext_of_eval_eq hp
  intro k hk
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  rw [map_sub, sub_eq_zero]
  exact tendsto_nhds_unique_of_frequently_eq (hf k hk ℓ).continuousAt (hg k hk ℓ).continuousAt
    (he.mono fun z hz => congrArg (fun u => ℓ (P.toParabolic.eval (σ z) u k)) hz)

/-- Transfer each product and Plancherel comparison separately to a regular
value. The set of parabolic decompositions need not be finite. -/
theorem SameLeviFamily.IsNormalizedValue.first_step
    (d : LeviParabolic M → LeviParabolic M → ℕ)
    (r : X → LeviParabolic M → LeviParabolic M → ℂ)
    (hpk : ∀ P ∈ S, ∀ g : G, ∃ a ∈ P.P, ∃ b ∈ K, g = a * b)
    (hflat : ∀ P ∈ S, P.HasFlatExtensions K σ)
    (hs : ∀ P ∈ S, ∀ Q ∈ S, ∀ R ∈ S, d P Q ≤ 1 → d P R = d P Q + d Q R →
      ∃ U : Set X, IsOpen U ∧ Dense U ∧ ∀ z ∈ U,
        ∀ f, J z P R f = J z Q R (J z P Q f))
    (hp : ∀ P ∈ S, ∀ Q ∈ S, d P Q ≤ 1 →
      ∃ U : Set X, IsOpen U ∧ Dense U ∧ ∀ z ∈ U,
        ∀ f, J z Q P (J z P Q f) = (r z Q P * r z P Q) • f)
    (hn : ∃ U, IsOpen U ∧ Dense U ∧ ∀ z ∈ U,
      ScalarAdditiveOn S d (r z) ∧ ∀ P ∈ S, ∀ Q ∈ S, r z P Q ≠ 0)
    {H : SameLeviFamily M (σ z₀)} (hH : SameLeviFamily.IsNormalizedValue K S σ J r z₀ H) :
    (∀ P ∈ S, ∀ Q ∈ S, ∀ R ∈ S, d P Q ≤ 1 → d P R = d P Q + d Q R →
      ∀ f, H P R f = H Q R (H P Q f)) ∧
    (∀ P ∈ S, ∀ Q ∈ S, d P Q ≤ 1 → ∀ f, H Q P (H P Q f) = f) := by
  obtain ⟨T, ht, hv, U, hu, O, ho, _, hcl, hq⟩ := hH
  obtain ⟨D, hd, hden, hr⟩ := hn
  have freq (W : Set X) (hw : Dense W) : ∃ᶠ z in 𝓝 z₀, z ∈ O ∩ W :=
    mem_closure_iff_frequently.mp (mem_closure_inter_of_subset_closure hu
      (univ_mem : Set.univ ∈ 𝓝 z₀) ho hcl (fun x _ => hw x))
  constructor
  · intro P hP Q hQ R hR h1 he f
    obtain ⟨g, hg, rfl⟩ := hflat P hP z₀ f
    obtain ⟨W, _, hw, hsplit⟩ := hs P hP Q hQ R hR h1 he
    rw [← hv P hP R hR, ← hv Q hQ R hR, ← hv P hP Q hQ]
    apply tested_equal (hpk R hR) (tested_single ht hP hR hg) (tested_double ht hP hQ hR hg)
    refine (freq (W ∩ D) (hw.inter_of_isOpen_right hden hd)).mono ?_
    rintro z ⟨hz, hwz, hdz⟩
    simp only [hq z hz P hP R hR, hq z hz P hP Q hQ, hq z hz Q hQ R hR,
      Representation.IntertwiningMap.smul_apply, map_smul, hsplit z hwz,
      (hr z hdz).1 P hP Q hQ R hR he, mul_inv, mul_smul]
    exact smul_comm _ _ _
  · intro P hP Q hQ h1 f
    obtain ⟨g, hg, rfl⟩ := hflat P hP z₀ f
    obtain ⟨W, _, hw, hpl⟩ := hp P hP Q hQ h1
    rw [← hv Q hQ P hP, ← hv P hP Q hQ]
    apply tested_equal (hpk P hP) (tested_double ht hP hQ hP hg) (tested_flat hg)
    refine (freq (W ∩ D) (hw.inter_of_isOpen_right hden hd)).mono ?_
    rintro z ⟨hz, hwz, hdz⟩
    have h₁ := (hr z hdz).2 P hP Q hQ
    have h₂ := (hr z hdz).2 Q hQ P hP
    simp only [hq z hz P hP Q hQ, hq z hz Q hQ P hP, Representation.IntertwiningMap.smul_apply,
      map_smul, hpl z hwz]
    rw [← mul_smul, ← mul_inv, mul_comm (r z P Q), inv_smul_smul₀ (mul_ne_zero h₂ h₁)]

/-- A shortest gallery starting with one wall crossing gives all products
once the two possible orientations of the first crossing are known. -/
theorem SameLeviFamily.of_first_step
    {d : LeviParabolic M → LeviParabolic M → ℕ} (hc : ChamberDistance S d)
    {π : Representation ℂ M V} (H : SameLeviFamily M π)
    (hs : ∀ P ∈ S, ∀ Q ∈ S, ∀ R ∈ S, d P Q ≤ 1 → d P R = d P Q + d Q R →
      ∀ f, H P R f = H Q R (H P Q f))
    (hi : ∀ P ∈ S, ∀ Q ∈ S, d P Q ≤ 1 → ∀ f, H Q P (H P Q f) = f) :
    (∀ P ∈ S, ∀ f, H P P f = f) ∧ H.MultiplicativeOn S := by
  have hid (P) (hP : P ∈ S) (f) : H P P f = f := by
    have hz := hc.self_eq_zero P hP
    exact (hs P hP P hP P hP (by omega) (by omega) f).trans (hi P hP P hP (by omega) f)
  have step (P) (hP : P ∈ S) (Q) (hQ : Q ∈ S) (R) (hR : R ∈ S)
      (h₁ : d P Q = 1) (f) : H Q R (H P Q f) = H P R f := by
    have h₂ := (hc.symm Q hQ P hP).trans h₁
    rcases hc.adjacent R hR P hP Q hQ h₁ with h | h
    · rw [hc.symm R hR Q hQ, hc.symm R hR P hP] at h
      rw [hs Q hQ P hP R hR h₂.le (by omega), hi P hP Q hQ h₁.le]
    · rw [hc.symm R hR Q hQ, hc.symm R hR P hP] at h
      exact (hs P hP Q hQ R hR h₁.le (by omega) f).symm
  refine ⟨hid, ?_⟩
  intro P hP Q hQ R hR
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  change H Q R (H P Q f) = H P R f
  generalize hd : d P Q = m
  induction m generalizing P with
  | zero =>
    obtain rfl := hc.eq_of_eq_zero P hP Q hQ hd
    rw [hid _ hP]
  | succ m ih =>
    obtain ⟨A, hA, h1, h2⟩ := hc.exists_adjacent P hP Q hQ m hd
    rw [hs P hP A hA Q hQ h1.le (by omega), ih A hA _ h2, step P hP A hA R hR h1]
end

theorem padicSourceGallery : PadicSourceGalleryStatement.{u,v,g,y,t,w,l} := by
  intro p _ F E G _ _ _ _ V _ _ ι _ η std M k n B _ C A L wt pair cont K σ I
    S d r hc hw hpk hflat hs hp hex z₀ hz
  have h := hex z₀ hz
  have hv : SameLeviFamily.IsNormalizedValue K S σ I r z₀
      (SameLeviFamily.normalizedValue K S σ I r z₀) := by
    unfold SameLeviFamily.normalizedValue
    rw [dite_eq_left h]
    obtain ⟨T, ha, hb, rest⟩ := h.choose_spec
    refine ⟨T, ha, ?_, rest⟩
    intro Q hQ Q' hQ'
    rw [hb Q hQ Q' hQ', SameLeviFamily.extendByZero, ite_eq_left ⟨hQ, hQ'⟩]
  obtain ⟨U, ho, hd, hn⟩ := nonzero_onChambers hc C A L wt pair cont hw
  obtain ⟨hstep, hinv⟩ := SameLeviFamily.IsNormalizedValue.first_step d r hpk hflat hs hp
    ⟨U, ho, hd, fun z hz =>
      ⟨onChambers_additive hc (leviFactor C (frameWeightData A L wt pair cont) z), hn z hz⟩⟩ hv
  exact SameLeviFamily.of_first_step hc _ hstep hinv

end Langlands.Endoscopy.GenericIntertwining
