import Langlands.Stabilization.Local.WeightedPadic.FaceTransport
import Langlands.Stabilization.Local.WeightedReal.RegularWeightProof
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RootCorrectionProof
import Langlands.LinearAlgebra.GMFamilyFaceRestriction
import Langlands.LinearAlgebra.GMFamilyCoarseFamilies

/-! # Transport of the operator sum for a face

We use the half-shift calculation of `ChangeParabolicReductionProof` before taking
any sum, then restrict its two smooth germs to the Levi arrangement of the face.
-/

noncomputable section
open Classical Filter
open scoped Topology ContDiff

namespace Langlands.Stabilization.Local.WeightedPadic
open Spectral GMFamily WeightedReal TraceFormula.Ordinary.WeightedCharacter BanachWeight

universe v r w w'

namespace FaceTransport
variable {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {a : Submodule ℝ B} {V : Type w} [AddCommGroup V] [Module ℂ V]
  {V' : Type w'} [AddCommGroup V'] [Module ℂ V']
  {D : WeightBlock.{v,w,r,0} Λ V a} {D' : WeightBlock.{v,w',r,0} Λ V' a}
  {s : RealTorus Λ} {α : B} {v : a} {A : StrongDual ℝ a → D.H →L[ℂ] D'.H}
  {U : ℝ → D.H →L[ℂ] D.H}

private theorem half_error {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {U : ℝ → H →L[ℂ] H} (h0 : U 0 = 1) (hU : DifferentiableAt ℝ U 0) :
    Tendsto (fun t : ℝ => t⁻¹ • (U t - U (2⁻¹ * t) * U (2⁻¹ * t))) (𝓝 0) (𝓝 0) := by
  let g : ℝ → ℝ := fun t => 2⁻¹ * t
  have hg : HasDerivAt g (2⁻¹) 0 := by
    simpa [g] using (hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)⁻¹
  have hd : HasDerivAt U (deriv U 0) (g 0) := by simpa [g] using hU.hasDerivAt
  have hh := hd.scomp 0 hg
  have he := hU.hasDerivAt.sub (hh.mul hh)
  have hsum (x : H →L[ℂ] H) : (2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • x = x := by
    rw [← add_smul, show (2 : ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul]
  have hz : HasDerivAt (fun t : ℝ => U t - U (2⁻¹ * t) * U (2⁻¹ * t)) 0 0 := by
    simpa only [Function.comp_apply, g, mul_zero, h0, one_mul, mul_one, hsum, sub_self] using! he
  let e := fun t : ℝ => t⁻¹ • (U t - U (2⁻¹ * t) * U (2⁻¹ * t))
  have hc : ContinuousAt e 0 := by
    rw [continuousAt_iff_punctured_nhds]
    simpa [e, h0] using hz.tendsto_slope_zero
  simpa [e] using hc.tendsto

private def positivePart {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (α : B) (v : a) (c : Finset B → StrongDual ℝ a → H) (Q : Finset B) (ℓ : StrongDual ℝ a) : H :=
  if α ∈ Q then ℓ v • c Q ℓ else 0

private theorem positive_germ {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {c : Finset B → StrongDual ℝ a → H} (hα : α ∈ R) (hv : restrictedRoot a α = v)
    (hc : SmoothGerm R a c) : SmoothGerm R a (positivePart α v c) := by
  filter_upwards [hc] with ℓ hℓ
  constructor
  · intro Q hQ
    change ContDiffAt ℝ ∞ (fun l => positivePart α v c Q l) ℓ
    by_cases hp : α ∈ Q
    · have he : ContDiffAt ℝ ∞ (fun u : StrongDual ℝ a => u v) ℓ :=
        by fun_prop
      simpa only [positivePart, hp, ↓reduceIte] using! he.smul (hℓ.1 Q hQ)
    · simp only [positivePart, hp, ↓reduceIte]
      exact contDiffAt_const
  · intro Q hQ T hT w hqt hw
    unfold positivePart
    rw [hℓ.2 Q hQ T hT w hqt hw]
    by_cases he : ∀ t : ℝ, restrictedRoot a α ≠ t • w
    · simp only [hqt.2.2 α hα he]
    push Not at he
    obtain ⟨t, ht⟩ := he
    simp [← hv, ht, hw]

omit [FiniteDimensional ℝ B] in
private theorem half_tendsto (a : Submodule ℝ B) :
    Tendsto (fun ℓ : StrongDual ℝ a => (2 : ℝ)⁻¹ • ℓ) (𝓝 0) (𝓝 0) := by
  simpa only [smul_zero, id_eq] using
    (tendsto_id (α := StrongDual ℝ a) (x := 𝓝 0)).const_smul (2 : ℝ)⁻¹

private theorem transport_term (h : D.WallTransport D' s R α v A U) :
    ∀ᶠ ℓ in 𝓝 (0 : StrongDual ℝ a), ∀ Q ∈ parabolics R a, ∀ x : D.H,
      let t := ℓ v
      let k := U (2⁻¹ * t)
      RegularWeight.chamber a (D'.J s) (D'.opp s) Q ℓ (A ℓ (k x)) =
        A 0 (RegularWeight.chamber a (D.J s) (D.opp s) Q ℓ
          (if α ∈ Q then U t x else k (k x))) := by
  have hcomp := h.2.2.2.2
  filter_upwards [hcomp, (half_tendsto a).eventually hcomp] with ℓ hl hh
  intro Q hQ x
  let m := (2 : ℝ)⁻¹ • ℓ
  let k := U ((2 : ℝ)⁻¹ * ℓ v)
  obtain ⟨hc, hc', hp, hn⟩ := hl Q hQ
  obtain ⟨-, -, hp', hn'⟩ := hh Q hQ
  change D'.muRatio s Q m (D'.forwardRatio s Q ℓ (A ℓ (k x))) =
    A 0 (D.muRatio s Q m (D.forwardRatio s Q ℓ (if α ∈ Q then U (ℓ v) x else k (k x))))
  have hk (z) : D.forwardRatio s Q ℓ (k z) = k (D.forwardRatio s Q ℓ z) :=
    DFunLike.congr_fun hc.eq z
  by_cases hQα : α ∈ Q
  · have hf (z) : D'.forwardRatio s Q ℓ (A ℓ z) = A 0 (D.forwardRatio s Q ℓ (U (ℓ v) z)) :=
      DFunLike.congr_fun (hp hQα).1 z
    have hk' : U (ℓ v) (k x) = k (U (ℓ v) x) := DFunLike.congr_fun hc'.eq x
    rw [ite_eq_left hQα, hf, hk', hk]
    exact DFunLike.congr_fun (hp' hQα).2 _
  · have hf (z) : D'.forwardRatio s Q ℓ (A ℓ z) = A 0 (D.forwardRatio s Q ℓ z) :=
      DFunLike.congr_fun (hn hQα).1 z
    rw [ite_eq_right hQα, hf, hk (k x)]
    exact DFunLike.congr_fun (hn' hQα).2 _

private theorem eval_limit {H H' : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup H'] [NormedSpace ℂ H'] {I : Type*} {l : Filter I}
    {f : I → H →L[ℂ] H'} {g : I → H} {F : H →L[ℂ] H'} {x : H}
    (hf : Tendsto f l (𝓝 F)) (hg : Tendsto g l (𝓝 x)) :
    Tendsto (fun i => f i (g i)) l (𝓝 (F x)) := by
  have hc : Continuous (fun z : (H →L[ℂ] H') × H => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.tendsto (F, x)).comp (hf.prodMk_nhds hg)

private theorem split_error {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (f : H →L[ℂ] H) (U : ℝ → H →L[ℂ] H) (h0 : U 0 = 1) (x : H) (t : ℝ) :
    f (U t x) = f (U (2⁻¹ * t) (U (2⁻¹ * t) x)) +
      (t • f) ((t⁻¹ • (U t - U (2⁻¹ * t) * U (2⁻¹ * t))) x) := by
  by_cases ht : t = 0
  · simp [ht, h0]
  have hs (z : H) : f (t⁻¹ • z) = t⁻¹ • f z := by
    simpa only [ContinuousLinearMap.coe_restrictScalars'] using
      (f.restrictScalars ℝ).map_smul t⁻¹ z
  rw [smul_apply, smul_apply, hs, smul_inv_smul₀ ht]
  rw [sub_apply, map_sub, mul_apply_eq_comp, add_sub_cancel]

variable {Q : Finset B}

theorem restrict_germ {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {c : Finset B → StrongDual ℝ a → H} (hR : IsRootSet R) (hQ : Q ∈ faces R a)
    (hc : SmoothGerm R a c) : SmoothGerm (leviRoots R Q) a (fun P => c (Q ∪ P)) := by
  filter_upwards [hc] with ℓ hℓ
  refine ⟨fun P hP => hℓ.1 _ (union_mem_parabolics hR hQ hP), ?_⟩
  intro P hP P' hP' w hw hh
  apply hℓ.2 _ (union_mem_parabolics hR hQ hP) _ (union_mem_parabolics hR hQ hP') w _ hh
  obtain ⟨z, hz, rfl⟩ := mem_faces_iff.mp hQ
  exact isAdjacentAlong_face_union hR ⟨z, hz⟩ hP hP' hw

private theorem transport_sum (h : D.WallTransport D' s R α v A U)
    (hR : IsRootSet R) (hQ : Q ∈ faces R a) (x : D.H) :
    ∀ᶠ ℓ in 𝓝 (0 : StrongDual ℝ a),
      let t := ℓ v
      let k := U (2⁻¹ * t)
      let c := RegularWeight.chamber a (D.J s) (D.opp s)
      let c' := RegularWeight.chamber a (D'.J s) (D'.opp s)
      weightedSum (leviRoots R Q) a (fun P => c' (Q ∪ P)) ℓ (A ℓ (k x)) =
        A 0 (weightedSum (leviRoots R Q) a (fun P => c (Q ∪ P)) ℓ (k (k x)) +
          weightedSum (leviRoots R Q) a (fun P => positivePart α v c (Q ∪ P)) ℓ
            ((t⁻¹ • (U t - k * k)) x)) := by
  filter_upwards [transport_term h] with ℓ hl
  dsimp only [weightedSum]
  simp only [sum_apply, smul_apply, ← Finset.sum_add_distrib, map_sum]
  apply Finset.sum_congr rfl
  intro P hP
  rw [hl _ (union_mem_parabolics hR hQ hP) x, ← smul_add, map_smul]
  by_cases hp : α ∈ Q ∪ P
  · simp only [hp, ↓reduceIte, positivePart]
    rw [split_error _ U h.2.2.1 x (ℓ v)]
    rfl
  · simp only [hp, ↓reduceIte, positivePart, zero_apply, add_zero]

private def pairing {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (U : H →L[ℂ] H) : StrongDual ℂ (H →L[ℂ] H) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T => weightedBlock T U
      map_add' := by
        intro T T'
        unfold weightedBlock
        rw [ContinuousLinearMap.add_comp]
        exact map_add (LinearMap.trace ℂ H) (T.comp U).toLinearMap (T'.comp U).toLinearMap
      map_smul' := by
        intro a T
        unfold weightedBlock
        rw [ContinuousLinearMap.smul_comp]
        exact map_smul (LinearMap.trace ℂ H) a (T.comp U).toLinearMap }
private theorem limit {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {c : Finset B → StrongDual ℝ a → H →L[ℂ] H}
    (hR : IsRootSet R) (ha : IsLeviSpace R a) (hQ : Q ∈ faces R a)
    (hc : SmoothGerm R a c) (T : H →L[ℂ] H) :
    ∃ W : H →L[ℂ] H,
      Tendsto (weightedSum (leviRoots R Q) a (fun P => c (Q ∪ P)))
        (𝓝[regular (leviRoots R Q) a] 0) (𝓝 W) ∧
      faceWeight R a (fun P ℓ => weightedBlock (c P ℓ) T) Q = weightedBlock W T := by
  have hr := isRootSet_leviRoots hR hQ
  have hl := isLeviSpace_leviRoots_of_mem_faces hR ha hQ
  have : NeBot (𝓝[{ℓ : StrongDual ℝ a | ∀ P ∈ parabolics (leviRoots R Q) a,
      theta a P ℓ ≠ 0}] 0) :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense_theta_domain hr hl 0)
  let := FiniteDimensional.complete ℂ H
  obtain ⟨F, -, -, ht, hw⟩ := banachWeight _ a hr hl _ (restrict_germ hR hQ hc)
  refine ⟨F 0, ht, ?_⟩
  have hh := hw (pairing T)
  unfold HasWeight at hh
  exact hh.limUnder_eq

set_option maxHeartbeats 1100000 in
private theorem trace_eq (h : D.WallTransport D' s R α v A U)
    (hR : IsRootSet R) (ha : IsLeviSpace R a) (hα : α ∈ R) (hv : restrictedRoot a α = v)
    (hD : RegularWeight.RegularData R a (D.J s) (D.opp s))
    (hD' : RegularWeight.RegularData R a (D'.J s) (D'.opp s))
    (T : D.H →L[ℂ] D.H) (T' : D'.H →L[ℂ] D'.H)
    (hT : T'.comp (A 0) = (A 0).comp T) (hQ : Q ∈ faces R a) :
    faceWeight R a (fun P ℓ => weightedBlock
      (RegularWeight.chamber a (D'.J s) (D'.opp s) P ℓ) T') Q =
    faceWeight R a (fun P ℓ => weightedBlock
      (RegularWeight.chamber a (D.J s) (D.opp s) P ℓ) T) Q := by
  have hr := isRootSet_leviRoots hR hQ
  have hl := isLeviSpace_leviRoots_of_mem_faces hR ha hQ
  let l := 𝓝[regular (leviRoots R Q) a] 0
  have hle : l ≤ 𝓝 0 := nhdsWithin_le_nhds
  have : NeBot l := mem_closure_iff_nhdsWithin_neBot.mp (dense_theta_domain hr hl 0)
  have hg := (regularWeight R a hR ha _ _ hD).2.1
  have hg' := (regularWeight R a hR ha _ _ hD').2.1
  obtain ⟨W, hw, ht⟩ := limit hR ha hQ hg T
  obtain ⟨W', hw', ht'⟩ := limit hR ha hQ hg' T'
  obtain ⟨_, he, -⟩ := limit hR ha hQ (positive_germ hα hv hg) T
  have hact (x : D.H) : W' (A 0 x) = A 0 (W x) := by
    have hv0 : Tendsto (fun ℓ : StrongDual ℝ a => ℓ v) l (𝓝 0) := by
      have hc : Continuous (fun ℓ : StrongDual ℝ a => ℓ v) := by fun_prop
      simpa using (hc.tendsto 0).mono_left hle
    have hk : Tendsto (fun ℓ : StrongDual ℝ a => U (2⁻¹ * ℓ v)) l (𝓝 1) := by
      have hm := hv0.const_mul (2 : ℝ)⁻¹
      rw [mul_zero] at hm
      rw [← h.2.2.1]
      exact h.2.2.2.1.continuousAt.tendsto.comp hm
    have herr := (half_error h.2.2.1 h.2.2.2.1).comp hv0
    have hx : Tendsto (fun _ => x) l (𝓝 x) := tendsto_const_nhds
    have hax := eval_limit (h.1.tendsto.mono_left hle) (eval_limit hk hx)
    have hleft := eval_limit hw' hax
    have hmain := eval_limit hw (eval_limit hk (eval_limit hk hx))
    have hright := ((A 0).continuous.tendsto _).comp
      (hmain.add (eval_limit he (eval_limit herr hx)))
    have eq := tendsto_nhds_unique_of_eventuallyEq hleft hright
      ((transport_sum h hR hQ x).filter_mono hle)
    simpa using eq
  rw [ht, ht']
  obtain ⟨e, hE⟩ := h.2.1
  unfold weightedBlock
  rw [← LinearMap.trace_conj' (W.comp T).toLinearMap e.toLinearEquiv]
  congr 1
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  change W' (T' (e x)) = e (W (T (e.symm (e x))))
  rw [e.symm_apply_apply]
  have he' (z) : e z = A 0 z := DFunLike.congr_fun hE z
  have hTx : T' (A 0 x) = A 0 (T x) := DFunLike.congr_fun hT x
  rw [he', he', hTx, hact]

end FaceTransport

theorem faceTransport : FaceTransportStatement.{v,r,w,w'} := by
  intro E _ _ Λ B _ _ _ R a V _ _ V' _ _ D D' s α v A U h hR ha hα hv hD hD' T T' hT Q hQ
  exact FaceTransport.trace_eq h hR ha hα hv hD hD' T T' hT hQ

end Langlands.Stabilization.Local.WeightedPadic
