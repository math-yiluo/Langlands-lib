import Langlands.Endoscopy.Weighted.WeightedShift
import Langlands.Endoscopy.Weighted.LogGerm.LeviRecursionProof
import Langlands.Endoscopy.Weighted.EquisingularComparisonProof

/-! # Central shift expansions of the ordinary, stable and endoscopic forms: proof -/

noncomputable section
open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Endoscopy.Weighted.LogGerm
open Langlands.LocalField

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w r

section Calculus

variable {F : Type r} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I : Type} [Fintype I] {S : Finset (I → ℤ)}
  {d : Torus F I → ℝ}

/-- An expansion only depends on the function near one. -/
theorem expansion_congr_nhds {f g : Torus F I → ℂ} {c : ℂ} (hf : Expansion S d f c)
    (hfg : f =ᶠ[𝓝 1] g) : Expansion S d g c := by
  obtain ⟨u, hu, e, he, hs⟩ := hf
  refine ⟨u, hu, e, he, fun k hk => ?_⟩
  obtain ⟨C, hC, hev⟩ := hs k hk
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev, hfg] with a ha hfa hdom
  have hb := ha hdom
  rwa [Pi.sub_apply, hfa] at hb

/-- Points of an admissible domain are in general position. -/
theorem general_of_mem_domain (hd : ∀ a, 0 ≤ d a) {k : ℝ} (hk : 0 < k) {a : Torus F I}
    (ha : a ∈ domain S d k) : ∀ α ∈ S, eval α a ≠ 1 := by
  intro α hα h1
  have hlt : k * d a < residueNormalizedAbsoluteValue F ((eval α a : F) - 1) := ha α hα
  rw [h1, Units.val_one, sub_self, map_zero] at hlt
  exact absurd hlt (not_lt.2 (mul_nonneg hk.le (hd a)))

variable [CharZero F]

/-- Finite sums of expansions, with the sum of the constants. -/
theorem expansion_sum (hlin : ExpansionLinearStatement.{r}) (hd : IsRadius d) {ι : Type*}
    (s : Finset ι) {f : ι → Torus F I → ℂ} {c : ι → ℂ}
    (h : ∀ i ∈ s, Expansion S d (f i) (c i)) :
    Expansion S d (∑ i ∈ s, f i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hlin F I S d hd).1
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hlin F I S d hd).2.1 _ _ _ _ (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Finite linear combinations of expansions. -/
theorem expansion_linComb (hlin : ExpansionLinearStatement.{r}) (hd : IsRadius d) {ι : Type*}
    (s : Finset ι) (z : ι → ℂ) {f : ι → Torus F I → ℂ} {c : ι → ℂ}
    (h : ∀ i ∈ s, Expansion S d (f i) (c i)) :
    Expansion S d (fun a => ∑ i ∈ s, z i * f i a) (∑ i ∈ s, z i * c i) := by
  have hs := expansion_sum hlin hd s (f := fun i => z i • f i) (c := fun i => z i * c i)
    fun i hi => (hlin F I S d hd).2.2 _ _ (h i hi) (z i)
  convert hs using 1
  funext a
  simp [Finset.sum_apply]

/-- Differences of expansions. -/
theorem expansion_sub (hlin : ExpansionLinearStatement.{r}) (hd : IsRadius d)
    {f g : Torus F I → ℂ} {c e : ℂ} (hf : Expansion S d f c) (hg : Expansion S d g e) :
    Expansion S d (fun a => f a - g a) (c - e) := by
  have h := (hlin F I S d hd).2.1 _ _ _ _ hf ((hlin F I S d hd).2.2 _ _ hg (-1))
  convert h using 1
  · funext a
    simp [sub_eq_add_neg]
  · ring

end Calculus

section Ordinary

variable {F : Type r} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I : Type} [Fintype I] {S : Finset (I → ℤ)}
  {A : Tests.{u,v}}

/-- A root basis sum of positive rank lies in the positive span. -/
theorem BasisSum.value_mem_positiveSpan {P : Finset (I → ℤ)} (b : BasisSum P)
    (hb : 0 < b.rank) : b.value (F := F) ∈ positiveSpan F P := by
  unfold BasisSum.value
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨b.rank, hb, b.roots k, b.permitted k, rfl⟩

/-- After descent of the induced terms, the deformation sum is the shifted
value plus the correction of the descent rows. -/
theorem WeightedDescent.deformation_eq (D : WeightedDescent A S) (hdesc : D.Descends)
    (shift : Torus F I → Module.End ℂ (Dist A)) (γ : Dist A)
    (hγ : ∀ a, shift a γ ∈ D.space) (h : D.diagram.Ambient) (a : Torus F I) :
    D.deformation shift γ h a = (D.form h).r (shift a γ) +
      D.diagram.correction (fun l => (D.coefficient γ l).value)
        (fun l a => (D.form l).r (shift a γ)) h a := by
  unfold WeightedDescent.deformation LeviDiagram.correction
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hdesc _ (hγ a) h l]

end Ordinary

/-- The ordinary part, from the Levi recursion and the linearity of expansions. -/
theorem ordinaryShift_of (hL : LogarithmicDescentStatement.{r}) :
    OrdinaryShiftStatement.{u,v,r} := by
  intro F _ _ _ _ _ I _ S d hd A R D shift hR
  obtain ⟨-, -, hlin, hrec⟩ := hL
  obtain ⟨htop, hdesc, hest, hspan⟩ := hR
  have key : ∀ γ ∈ D.generators, ∀ (n : ℕ) (h : D.diagram.Ambient),
      (D.diagram.roots h).card ≤ n →
      D.diagram.approximate (fun l => (D.coefficient γ l).value (F := F))
          (fun l => (D.form l).r γ) n h - (fun _ => (D.form h).r γ) ∈
        positiveSpan F (D.diagram.roots h) ∧
      Equivalent S d (fun a => (D.form h).r (shift a γ))
        (D.diagram.approximate (fun l => (D.coefficient γ l).value (F := F))
          (fun l => (D.form l).r γ) n h) ∧
      Expansion S d (fun a => (D.form h).r (shift a γ)) ((D.form h).r γ) := by
    intro γ hγ
    refine (hrec F I S d hd D.diagram (fun l => (D.coefficient γ l).value)
      (fun l a => (D.form l).r (shift a γ)) (fun l => (D.form l).r γ) ?_ ?_).2
    · intro h l
      exact (D.coefficient γ _).value_mem_positiveSpan (D.positive γ hγ h l)
    · intro h
      obtain ⟨e, C, he, hC, hev⟩ := hest γ hγ h
      refine ⟨e, he, fun k hk => ⟨C, hC, ?_⟩⟩
      filter_upwards [hev] with a ha hdom
      have hb := ha (general_of_mem_domain hd.1 hk hdom)
      rw [D.deformation_eq hdesc shift γ
        (fun a => hspan a γ (Submodule.subset_span hγ)) h a] at hb
      exact hb
  refine ⟨fun γ hγ h => ⟨(key γ hγ _ h le_rfl).1, (key γ hγ _ h le_rfl).2.1⟩, ?_⟩
  intro γ hγ
  induction hγ using Submodule.span_induction with
  | mem x hx =>
    have hx' := (key x hx _ D.top le_rfl).2.2
    rwa [htop] at hx'
  | zero =>
    have h0 : (fun a => R.r (shift a 0)) = 0 := by
      funext a
      simp
    rw [h0, map_zero]
    exact (hlin F I S d hd).1
  | add x y _ _ hx hy =>
    have hxy : (fun a => R.r (shift a (x + y))) =
        (fun a => R.r (shift a x)) + fun a => R.r (shift a y) := by
      funext a
      simp
    rw [hxy, map_add]
    exact (hlin F I S d hd).2.1 _ _ _ _ hx hy
  | smul z x _ hx =>
    have hzx : (fun a => R.r (shift a (z • x))) = z • fun a => R.r (shift a x) := by
      funext a
      simp
    rw [hzx, map_smul, smul_eq_mul]
    exact (hlin F I S d hd).2.2 _ _ hx z

/-- The stable and endoscopic parts, from the central sum and the ordinary part. -/
theorem stableShift_of (hL : LogarithmicDescentStatement.{r})
    (hC : CentralSumStatement.{u,v}) : StableShiftStatement.{u,v,w,r} := by
  intro F _ _ _ _ _ I _ S d hd B E shift δ hdata
  have hlin := hL.2.2.1
  have hord := ordinaryShift_of.{u,v,r} hL
  have havg : ∀ n, Expansion S d (fun a => (E.data n).average (shift a δ))
      ((E.data n).average δ) := by
    intro n
    obtain ⟨P, W, liftShift, hdisj, hres, hres', hW, hP⟩ := hdata n
    have hx : ∀ x ∈ P, Expansion S d
        (fun a => (E.data n).ordinary.r (liftShift a ((E.data n).atCenter x δ)))
        ((E.data n).ordinary.r ((E.data n).atCenter x δ)) :=
      fun x hx => (hord F I S d hd _ _ W liftShift hW).2 _ (hP x hx).1
    have hsum := expansion_linComb hlin hd P (fun x => ((E.data n).χ x : ℂ)⁻¹) hx
    rw [hC B (E.data n) P hdisj δ hres]
    refine expansion_congr_nhds hsum ?_
    have hall : ∀ᶠ a in 𝓝 1, ∀ x ∈ P,
        (E.data n).atCenter x (shift a δ) = liftShift a ((E.data n).atCenter x δ) :=
      (eventually_all_finset P).2 fun x hx => (hP x hx).2
    filter_upwards [hres', hall] with a ha hb
    rw [hC B (E.data n) P hdisj _ ha]
    exact Finset.sum_congr rfl fun x hx => by rw [hb x hx]
  have hs : ∀ k n, E.dim n = k →
      Expansion S d (fun a => E.s n (shift a δ)) (E.s n δ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro n hn
      have hchild : ∀ i ∈ (Finset.univ : Finset (E.Proper n)), Expansion S d
          (fun a => E.s (E.child n i) (shift a δ)) (E.s (E.child n i) δ) :=
        fun i _ => ih _ (hn ▸ E.decreases n i) _ rfl
      have hrow : ∀ x, E.s n x = (E.data n).average x -
          ∑ i, (E.weight n i : ℂ) * E.s (E.child n i) x := by
        intro x
        rw [Tower.s]
        simp
      have hfun : (fun a => E.s n (shift a δ)) = fun a => (E.data n).average (shift a δ) -
          ∑ i, (E.weight n i : ℂ) * E.s (E.child n i) (shift a δ) :=
        funext fun a => hrow _
      rw [hfun, hrow δ]
      exact expansion_sub hlin hd (havg n)
        (expansion_linComb hlin hd Finset.univ (fun i => (E.weight n i : ℂ)) hchild)
  refine ⟨havg, fun n => hs _ n rfl, fun Q _ root weight => ?_⟩
  have h := expansion_linComb hlin hd (Finset.univ : Finset Q) (fun i => (weight i : ℂ))
    (fun i _ => hs _ (root i) rfl)
  convert h using 1
  · funext a
    simp [Tower.rE]
  · simp [Tower.rE]

/-- The weighted shift expansions, from the logarithmic descent and the central sum. -/
theorem weightedShift_of (hL : LogarithmicDescentStatement.{r})
    (hC : CentralSumStatement.{u,v}) : WeightedShiftStatement.{u,v,w,r} :=
  ⟨ordinaryShift_of hL, stableShift_of hL hC⟩

/-- The weighted shift expansions. -/
theorem weightedShift : WeightedShiftStatement.{u,v,w,r} :=
  weightedShift_of logarithmicDescent.{r} centralSum.{u,v}

end Langlands.Endoscopy.Weighted.Unramified
