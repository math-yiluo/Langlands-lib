import Langlands.Endoscopy.Tempered.RealLeviSeparationStatement
import Langlands.Analysis.OperatorTraceStrongContinuity

/-! # Separation by compression and invariant test symmetrization -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Langlands.RealReductive Langlands.Archimedean
open Langlands.Analysis.OperatorIdeals
open scoped Topology
namespace Langlands.Endoscopy.Tempered.WeakGlobalization

open private hasGlobalTrace_iff from Langlands.Representation.RealReductive.GlobalCharacterProof

universe a g h c j d
namespace RealPlace.Spectrum
variable {D : RealPlace.{a,g}} {S : D.Spectrum.{a,g,h,c}}

private theorem strong_of_fixes (i : S.C)
    (P : (∀ k, Finset ↥(harishChandraSpace D.R (S.π k).toFrechet)) →
      (S.π i).Space →L[ℂ] (S.π i).Space)
    (hb : ∀ F, ‖P F‖ ≤ 1) (hfix : ∀ F, ∀ x ∈ F i, P F x.val = x.val) :
    StronglyTendsTo P atTop (ContinuousLinearMap.id ℂ _) := by
  classical
  intro x
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hdense : Dense (X := (S.π i).Space)
      (harishChandraSpace D.R (S.π i).toFrechet : Set (S.π i).toFrechet.Space) :=
    dense_harishChandraSpace D.R (S.π i).toFrechet
  obtain ⟨y, hy, hd⟩ := hdense.exists_dist_lt x (half_pos hε)
  let F₀ : ∀ k, Finset ↥(harishChandraSpace D.R (S.π k).toFrechet) :=
    Function.update (fun _ => ∅) i {⟨y, hy⟩}
  filter_upwards [eventually_ge_atTop F₀] with F hF
  have hFy : P F y = y := hfix F ⟨y, hy⟩ (hF i (by simp [F₀]))
  have hle : dist (P F x) y ≤ dist x y := by
    conv_lhs => rw [← hFy, dist_eq_norm, ← map_sub]
    rw [dist_eq_norm]
    exact (P F).le_of_opNorm_le (hb F) _ |>.trans (one_mul _).le
  change dist (P F x) x < ε
  refine (dist_triangle _ y _).trans_lt ?_
  rw [dist_comm y x]
  linarith

private theorem independent_raw (H : S.Regular) : LinearIndependent ℂ S.rawTrace := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun b h =>
    globalCharacter_linearIndependent_of_pairwise_inequivalent D.R D.μ S.π H.unitary
      H.irreducible H.distinct H.characters b ?_
  intro f
  choose t ht using H.compresses f
  have hlim (i : S.C) : Tendsto (fun F => S.rawTrace i (t F)) atTop
      (𝓝 (character (S.π i) D.μ f)) := by
    choose P hb hp _ hfix hact using fun F => ht F i
    have hs := strong_of_fixes (S := S) i P hb hfix
    let T := D.act (S.π i) f
    have htrace (u : GlobalTestFunction D.R) : IsTraceClass (D.act (S.π i) u) ∧
        operatorTrace (D.act (S.π i) u) = character (S.π i) D.μ u :=
      (hasGlobalTrace_iff D.R (S.π i) D.μ u _).mp ((H.characters i).2.1 u)
    have hT : IsTraceClass T := (htrace f).1
    have hconv := operatorTrace_comp_tendsto_of_strong T hT zero_le_one (Eventually.of_forall hb) hs
    rw [ContinuousLinearMap.id_comp, show operatorTrace T = _ from (htrace f).2] at hconv
    refine hconv.congr' (Eventually.of_forall fun F => ?_)
    change operatorTrace ((P F).comp T) = character (S.π i) D.μ (D.full (t F))
    rw [← (htrace _).2, hact, (operatorTraceCyclicity _ _ T (P F) (P F) hT).2.2, hp]
    exact (operatorTraceCyclicity _ _ T (P F) (ContinuousLinearMap.id ℂ _) hT).2.2
  have hsum := tendsto_finsetSum Finset.univ (fun i _ => (hlim i).const_mul (b i))
  apply tendsto_nhds_unique hsum
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun F => ?_)
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
    (congrFun h (t F)).symm

private theorem trace_twist (H : S.Regular) (i : S.C) (f : D.Raw) :
    S.rawTrace i (D.twist f) = S.rawTrace (S.conjugate i) f := by
  obtain ⟨e, he⟩ := H.transport i
  let T := D.act (S.π i) (D.full (D.twist f))
  let B := e.toContinuousLinearMap
  let C := e.symm.toContinuousLinearMap
  have hcomp : C.comp B = ContinuousLinearMap.id ℂ _ := ContinuousLinearMap.ext e.symm_apply_apply
  let θ : D.G ≃ᵐ D.G :=
    { toFun := D.θ, invFun := D.θ, left_inv := D.square, right_inv := D.square,
      measurable_toFun := D.preserves.measurable, measurable_invFun := D.preserves.measurable }
  have hme : MeasurableEmbedding D.θ := θ.measurableEmbedding
  have hconj : (B.comp T).comp C = D.act (S.π (S.conjugate i)) (D.full f) := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    change e (T (e.symm (e x))) = D.act (S.π (S.conjugate i)) (D.full f) (e x)
    rw [e.symm_apply_apply]
    change B (∫ g, f.val (D.θ g) • (S.π i).action g x ∂D.μ) =
      ∫ g, f.val g • (S.π (S.conjugate i)).action g (e x) ∂D.μ
    have hi : Integrable (fun g => f.val (D.θ g) • (S.π i).action g x) D.μ :=
      integrable_compactSupport_action (S.π i).action (S.π i).continuous_action D.μ
        (globalTestWeight D.R (D.full (D.twist f))) x
    rw [← B.integral_comp_comm hi, ← D.preserves.integral_comp hme
      (fun g => f.val g • (S.π (S.conjugate i)).action g (e x))]
    congr 1
    funext g
    rw [map_smul]
    exact congrArg (fun z => f.val (D.θ g) • z) (he g x)
  have htrace (k : S.C) (u : D.Raw) : IsTraceClass (D.act (S.π k) (D.full u)) ∧
      operatorTrace (D.act (S.π k) (D.full u)) = S.rawTrace k u :=
    (hasGlobalTrace_iff D.R (S.π k) D.μ (D.full u) _).mp ((H.characters k).2.1 _)
  have hcyc := (operatorTraceCyclicity _ _ T B C (htrace i (D.twist f)).1).2.2
  rw [hcomp, ContinuousLinearMap.comp_id, hconj, (htrace _ f).2] at hcyc
  exact (htrace i _).2.symm.trans hcyc.symm

private theorem independent_invariant (H : S.Regular) (hi : LinearIndependent ℂ S.rawTrace)
    {M : Type j} [Fintype M] (F : S.Fibres.{a,g,h,c,j,d} M) (w : S.C → ℂ)
    (hw : ∀ i, w i ≠ 0) (hinv : ∀ i, w (S.conjugate i) = w i) :
    LinearIndependent ℂ (F.trace w) := by
  classical
  let symm : D.Raw → D.allowed := fun f => ⟨f + D.twist f, by
    change D.twist (f + D.twist f) = f + D.twist f
    apply Subtype.ext
    funext g
    change f.val (D.θ g) + f.val (D.θ (D.θ g)) = f.val g + f.val (D.θ g)
    rw [D.square, add_comm]⟩
  have hs (i : S.C) (f : D.Raw) :
      S.rawTrace i (symm f).val = S.rawTrace i f + S.rawTrace (S.conjugate i) f := by
    rw [← trace_twist H i f]
    exact (H.characters i).2.2.1 (D.full f) (D.full (D.twist f))
  have hsum (n : M) :
      (fun f => F.trace w n (symm f)) =
        ∑ k : F.J n, w (F.slot n k) •
          (S.rawTrace (F.slot n k) + S.rawTrace (S.conjugate (F.slot n k))) := by
    funext f
    simp only [Fibres.trace, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hs]
  obtain ⟨R,hR⟩ := LinearMap.exists_leftInverse_of_injective _ (linearIndependent_iff_ker.mp hi)
  refine Fintype.linearIndependent_iff.mpr fun b hb m => ?_
  let z (i : S.C) : ℂ := if F.member i = m then (w i)⁻¹ else 0
  let L := (Finsupp.linearCombination ℂ z).comp R
  have hL (i : S.C) : L (S.rawTrace i) = z i := by
    have he := LinearMap.congr_fun hR (Finsupp.single i 1)
    simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
      LinearMap.id_apply] at he
    rw [show L (S.rawTrace i) = _ from LinearMap.comp_apply _ _ _, he,
      Finsupp.linearCombination_single, one_smul]
  have hdiag (n : M) : L (fun f => F.trace w n (symm f)) =
      if n = m then (Fintype.card (F.J n) : ℂ) * 2 else 0 := by
    rw [hsum, map_sum]
    simp only [map_smul, map_add, hL, smul_eq_mul, z, F.invariant, hinv, F.belongs]
    by_cases hn : n = m
    · simp [hn, mul_add, hw, one_add_one_eq_two]
    · simp [hn]
  have he : ∑ n, b n • (fun f => F.trace w n (symm f)) = 0 := by
    funext f
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using congrFun hb (symm f)
  have he' := congrArg L he
  simp only [map_sum, map_smul, map_zero, hdiag, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at he'
  have hc : (Fintype.card (F.J m) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact (mul_eq_zero.mp he').resolve_right (mul_ne_zero hc two_ne_zero)

end RealPlace.Spectrum

theorem realLeviSeparation : RealLeviSeparationStatement.{a,g,h,c,j,d} := by
  intro D S H
  have hi := RealPlace.Spectrum.independent_raw H
  refine ⟨hi, ?_⟩
  intro M _ F w
  exact RealPlace.Spectrum.independent_invariant H hi F w

end Langlands.Endoscopy.Tempered.WeakGlobalization
