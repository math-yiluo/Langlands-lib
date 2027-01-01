import Langlands.Stabilization.Descent.DescentRealization
import Langlands.Endoscopy.TwistedTransferFactor.GlobalZPairLiftProof

/-! # Lifting a continuous Weil cocycle through the quotient torus -/

noncomputable section

open Topology groupCohomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Descent.DescentChart

open Endoscopy.Data Endoscopy.Parameter Endoscopy.TwistedTransferFactor
open InducedCentre CentreLattice ClassFieldTheory.Global

variable {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    [MulDistribMulAction Γ K] [ContinuousSMul Γ K]

omit [ContinuousSMul Γ K] in
/-- Turn a lift up to coboundary into a lift of the specified cocycle in
the normalized coinduced quotient. This places no conditions at local inertia. -/
private theorem exact_project (σ : W →* Γ) (hσ : Continuous σ) (h : InducedCentre.HasLift σ K) :
    letI := translation σ K
    letI := quotientAction σ K
    ∀ f : W → normalized K Γ, Continuous f → IsMulCocycle₁ f →
      ∃ g : W → Γ → K, Continuous g ∧ IsMulCocycle₁ g ∧ ∀ w, project K Γ (g w) = f w := by
  let := translation σ K
  let := quotientAction σ K
  intro f hf hc
  obtain ⟨g, d, hg, hcg, he⟩ := h f hf hc
  have hd : project K Γ d.val = d := by
    apply Subtype.ext
    funext a
    change d.val a / (a • d.val 1) = d.val a
    rw [show d.val 1 = 1 from d.property, smul_one, div_one]
  have hcont : Continuous (fun w : W => w • d.val) := by
    apply continuous_pi
    intro a
    exact (continuous_of_discreteTopology (f := fun b => d.val (a * b))).comp hσ
  refine ⟨fun w => g w * (w • d.val / d.val), hg.mul (hcont.div' continuous_const), ?_, ?_⟩
  · intro w v
    dsimp only
    rw [hcg, mul_smul, smul_mul', smul_div']
    simp only [div_eq_mul_inv]
    simp [mul_assoc, mul_left_comm, mul_comm]
  · intro w
    rw [map_mul, map_div, hd, he]
    rfl

/-- A presentation of the kernel as a finite-action torus. The splitting
of the quotient is a continuous group homomorphism and need not commute
with the action. -/
structure KernelModel (R : DescentChart L) [TopologicalSpace R.T] [MulDistribMulAction Γ R.T]
    (σ : W →* Γ) (K : Type) [CommGroup K] [TopologicalSpace K] [MulDistribMulAction Γ K] where
  action : ∀ w x, σ w • x = R.σ w x
  matrix : Continuous R.j
  quotient : Continuous R.q
  ι : K →* R.T
  embedding : IsEmbedding ι
  kernel : ι.range = R.q.ker
  equivariant : ∀ a : Γ, ∀ k, ι (a • k) = a • ι k
  s : R.A →* R.T
  continuous_s : Continuous s
  split : ∀ x, R.q (s x) = x

namespace KernelModel

variable {R : DescentChart L} [TopologicalSpace R.T] [IsTopologicalGroup R.T]
    [MulDistribMulAction Γ R.T] [ContinuousSMul Γ R.T]
    {σ : W →* Γ} (D : R.KernelModel σ K)

omit [TopologicalSpace Γ] [DiscreteTopology Γ] [IsTopologicalGroup K] [ContinuousSMul Γ K]
    [IsTopologicalGroup R.T] [ContinuousSMul Γ R.T] in
private theorem killed (k : K) : R.q (D.ι k) = 1 := by
  apply MonoidHom.mem_ker.mp
  rw [← D.kernel]
  exact Set.mem_range_self _

omit [TopologicalSpace Γ] [DiscreteTopology Γ] [IsTopologicalGroup K] [ContinuousSMul Γ K]
    [ContinuousSMul Γ R.T] in
/-- The splitting gives a continuous retraction to the kernel. -/
private theorem retraction : ∃ r : R.T →* K, Continuous r ∧ ∀ k, r (D.ι k) = k := by
  have h (x : R.T) : x / D.s (R.q x) ∈ D.ι.range := by
    rw [D.kernel, MonoidHom.mem_ker, map_div, D.split, div_self']
  choose r hr using h
  let r' : R.T →* K := {
    toFun := r
    map_one' := D.embedding.injective (by rw [hr, map_one, map_one, map_one, div_one])
    map_mul' := fun x y => D.embedding.injective (by
      rw [hr, map_mul D.ι, hr, hr, map_mul, map_mul, mul_div_mul_comm]) }
  refine ⟨r', D.embedding.continuous_iff.mpr ?_, fun k => D.embedding.injective ?_⟩
  · exact (continuous_id.div' (D.continuous_s.comp D.quotient)).congr (fun x => (hr x).symm)
  · change D.ι (r _) = _
    rw [hr, D.killed, map_one, div_one]

private def orbit (r : R.T →* K) : R.T →* (Γ → K) where
  toFun x a := r (a • x)
  map_one' := funext fun a => by simp
  map_mul' x y := funext fun a => by simp [smul_mul']

omit [TopologicalSpace W] [TopologicalSpace Γ] [DiscreteTopology Γ] [TopologicalSpace K]
    [IsTopologicalGroup K] [ContinuousSMul Γ K] in
private theorem project_translation (w : W) (x : Γ → K) :
    letI := translation σ K
    letI := quotientAction σ K
    project K Γ (w • x) = w • project K Γ x := by
  let := translation σ K
  let := quotientAction σ K
  apply Subtype.ext
  funext a
  change x (a * σ w) / (a • x (1 * σ w)) =
    x (a * σ w) / ((a * σ w) • x 1) / (a • (x (1 * σ w) / ((1 * σ w) • x 1)))
  rw [one_mul, smul_div', mul_smul, div_div_div_cancel_right]

include D in
/-- Lift the given quotient cocycle exactly by a correction in the kernel.
The hypotheses at this stage concern only continuous first cohomology. -/
theorem exact_lift (hσ : Continuous σ) (h : InducedCentre.HasLift σ K)
    (f : W → R.A) (hf : Continuous f) (hc : ∀ w v, f (w*v) = f w * R.C.act₀ w (f v)) :
    ∃ u : W → R.T, Continuous (R.j ∘ u) ∧ (∀ w v, u (w*v) = u w * R.σ w (u v)) ∧
      ∀ w, R.q (u w) = f w := by
  obtain ⟨r, hr, hri⟩ := D.retraction
  let := translation σ K
  let := quotientAction σ K
  let b : R.T →* (Γ → K) := orbit r
  have bι (k : K) (a : Γ) : b (D.ι k) a = a • k := by
    change r (a • D.ι k) = _
    rw [← D.equivariant, hri]
  have bσ (w : W) (x : R.T) : b (R.σ w x) = w • b x := by
    funext a
    change r (a • R.σ w x) = r ((a * σ w) • x)
    rw [mul_smul, D.action]
  have hb : Continuous b := continuous_pi fun a => hr.comp (continuous_const.smul continuous_id)
  let P := (project K Γ).comp b
  have he {x y : R.T} (hxy : R.q x = R.q y) : P x = P y := by
    have hmem : x / y ∈ D.ι.range := by rw [D.kernel, R.q.div_mem_ker_iff]; exact hxy
    obtain ⟨k, hk⟩ := hmem
    rw [← div_eq_one, ← map_div, ← hk]
    apply Subtype.ext
    funext a
    change b (D.ι k) a / (a • b (D.ι k) 1) = 1
    rw [bι, bι, one_smul, div_self']
  have hP : Continuous P := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro a
    exact ((continuous_apply a).comp hb).div' (continuous_const.smul ((continuous_apply 1).comp hb))
  have hc' : IsMulCocycle₁ (fun w => P (D.s (f w))) := by
    intro w v
    dsimp only
    have hh : R.q (D.s (f (w*v))) = R.q (R.σ w (D.s (f v)) * D.s (f w)) := by
      rw [map_mul, R.actQ, D.split, D.split, D.split, hc, mul_comm]
    rw [he hh, map_mul]
    change project K Γ (b (R.σ w (D.s (f v)))) * _ = _
    rw [bσ, project_translation (σ := σ)]
    rfl
  obtain ⟨g, hg, hcg, hgP⟩ := exact_project σ hσ h _ (hP.comp (D.continuous_s.comp hf)) hc'
  let z := fun w => D.s (f w)
  let k := fun w => g w 1 / b (z w) 1
  let u := fun w => z w * D.ι (k w)
  have hz : Continuous z := D.continuous_s.comp hf
  have hk : Continuous k := ((continuous_apply 1).comp hg).div' ((continuous_apply 1).comp (hb.comp hz))
  have hu (w) : R.q (u w) = f w := by
    unfold u z
    rw [map_mul, D.killed, D.split, mul_one]
  have bu (w) : b (u w) = g w := by
    funext a
    have h₁ : g w a / (a • g w 1) = b (z w) a / (a • b (z w) 1) :=
      congrArg (fun x : normalized K Γ => x.val a) (hgP w)
    unfold u
    rw [map_mul, Pi.mul_apply, bι]
    unfold k
    rw [smul_div']
    rw [div_eq_div_iff_mul_eq_mul] at h₁
    rw [← mul_div_assoc, ← h₁, mul_div_cancel_right]
  refine ⟨u, D.matrix.comp (hz.mul (D.embedding.continuous.comp hk)), ?_, hu⟩
  intro w v
  have hq : R.q (u (w*v)) = R.q (u w * R.σ w (u v)) := by
    rw [hu, map_mul R.q (u w), R.actQ, hu, hu, hc]
  have hmem : u (w*v) / (u w * R.σ w (u v)) ∈ D.ι.range := by
    rw [D.kernel, R.q.div_mem_ker_iff]; exact hq
  obtain ⟨d, hd⟩ := hmem
  have hd' : b (D.ι d) = 1 := by
    rw [hd, map_div, bu, map_mul b (u w), bσ, bu, bu, hcg, mul_comm, div_self']
  have hd1 : d = 1 := by simpa only [bι, one_smul, Pi.one_apply] using congrFun hd' 1
  rw [← div_eq_one, ← hd, hd1, map_one]

attribute [local instance] Endoscopy.evaluationTopology points_group

/-- The global Weil case of the lifting hypothesis in `DescentFibre.Model`.
The coefficient lattice describes the connected kernel of the quotient. -/
theorem global_lift (F : Type) [Field F] [NumberField F] (c : FundamentalClass.ClassFamily.{0})
    (hc : RelativeWeilGroup.IsArithmeticClassFamily c) (h : FundamentalClass.Restriction c)
    (S : WeilMapSystem c F (AlgebraicClosure F) h) (e : W ≃ₜ* S.WeilGroup)
    [Finite Γ] (hσ : Continuous σ) (hs : Function.Surjective σ)
    (hg : ∃ τ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →ₜ* Γ,
      ∀ w, σ w = τ (S.toGalois (e w)))
    (M : Type) [AddCommGroup M] [Module.Finite ℤ M] [Module.Free ℤ M]
    [MulDistribMulAction Γ (Points M)] [ContinuousSMul Γ (Points M)]
    (ha : ∀ γ : Γ, ∃ a : M ≃+ M, ∀ x : Points M, γ • x = x.comp a.toAddMonoidHom.toMultiplicative)
    (D : R.KernelModel σ (Points M))
    (t : W → R.T) (ht : Continuous (R.q ∘ t))
    (hm : ∀ w v, R.q (t (w*v)) = R.q (t w) * R.C.act₀ w (R.q (t v))) :
    R.HasLift t := by
  have hl := globalZPairLift F c hc h S e σ hσ hs hg M ha
  obtain ⟨u, hu, hz, hq⟩ := D.exact_lift hσ hl _ ht hm
  refine ⟨u, 1, hu, hz, fun w => ?_⟩
  rw [hq, Function.comp_apply, map_one, inv_one, mul_one, mul_one]

end KernelModel

end Langlands.Stabilization.Descent.DescentChart
