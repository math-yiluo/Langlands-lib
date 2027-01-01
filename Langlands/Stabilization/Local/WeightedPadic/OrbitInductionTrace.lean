import Langlands.Stabilization.Local.WeightedPadic.GradedMackeyCells
import Langlands.Stabilization.Local.InductionTraceProof
import Langlands.Stabilization.Local.InductionKernelProof
import Langlands.Stabilization.Local.TwistedIwasawaProof
import Langlands.Stabilization.Local.InductionEntriesProof

/-! # Normalized twisted trace via a surjective evaluation model -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 3000000

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open BaseChange FiniteImageSplitting Hecke.TestFunction
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

open private InductionKernel.rearrange from Langlands.Stabilization.Local.InductionKernelProof
open private InductionTrace.weights from Langlands.Stabilization.Local.InductionTraceProof

universe u
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
    (L : SourceLevi X M) {V W : Type u} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (rationalPoints X.G) V) (hρ : IsAdmissible ρ) (A : Module.End ℂ V)
    (π : Representation ℂ (rationalPoints M.G) W) (hπ : IsAdmissible π) (B : Module.End ℂ W)
    (e : V →ₗ[ℂ] W)

local notation "G₀" => rationalPoints X.G
local notation "M₀" => rationalPoints M.G
local notation "r" => L.L.chart.root
local notation "i₀" => L.L.chart.i
local notation "α₀" => rationalPoints.mapEquiv X.α

/-- Values at all translates of `e` give precisely the normalized sections. -/
structure EvaluationModel : Prop where
  separates : ∀ v w, (∀ g, e (ρ g v) = e (ρ g w)) → v = w
  lifts : ∀ f : G₀ → W, IsLocallyConstant f →
    (∀ m (a : L.L.chart.U) g, f (i₀ m * a.val * g) =
      ((r m : ℂ) / (r 1 : ℂ)) • π m (f g)) → ∃ v, ∀ g, e (ρ g v) = f g
  ordinary : ∀ m (a : L.L.chart.U) v, e (ρ (i₀ m * a.val) v) =
    ((r m : ℂ) / (r 1 : ℂ)) • π m (e v)
  origin : ∀ v, e (ρ L.L.z (A v)) = (r 1 : ℂ) • B (e v)
  covariance : ∀ g v, ρ (α₀ g) (A v) = (X.D.ω g : ℂ) • A (ρ g v)

namespace EvaluationModel
variable {L ρ π A B e} (E : EvaluationModel L ρ A π B e)
include E

private theorem point (w : V) (x : G₀) (m : M₀) (k : L.L.chart.K) (a : L.L.chart.U) :
    e (ρ x (ρ (x⁻¹ * (rationalTwist X.α).right (L.L.chart.j m) (a.val * k.val)) (A w))) =
      ((X.D.ω k.val : ℂ) * (r m : ℂ)) • π m (B (e (ρ k.val w))) := by
  have hr : (r 1 : ℂ) ≠ 0 := by exact_mod_cast (L.L.chart.positive 1).ne'
  have ho (b : M₀) (v : V) : e (ρ (i₀ b) v) = ((r b : ℂ) / (r 1 : ℂ)) • π b (e v) := by
    simpa using E.ordinary b 1 v
  have hu (v : V) : e (ρ a.val v) = e v := by
    simpa [hr] using E.ordinary 1 a v
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left, L.L.origin]
  change e (ρ (i₀ m * L.L.z * α₀ (a.val * k.val)) (A w)) = _
  rw [map_mul ρ, Module.End.mul_apply, E.covariance, map_smul, map_smul,
    map_mul ρ, Module.End.mul_apply, ho, E.origin, map_smul, map_mul ρ,
    Module.End.mul_apply, hu, map_mul, L.measures.radical a.property, one_mul,
    smul_smul, smul_smul, mul_assoc, div_mul_cancel₀ _ hr]

variable (f : SchwartzBruhat (rationalPoints X.G))
    (b : rationalPoints X.G → L.L.chart.K → SchwartzBruhat (rationalPoints M.G))
    (hb : InductionEntries.Values L f b) [CharZero F]
include hb

private theorem evaluate (w : V) (x : G₀) (ℓ : W →ₗ[ℂ] ℂ) :
    ℓ (e (ρ x (Hecke.integratedAction X.D.dg ρ hρ.1 f (A w)))) =
      ∫ k : L.L.chart.K, (X.D.ω k.val : ℂ) *
        ℓ (Hecke.integratedAction M.D.dg π hπ.1 (b x k) (B (e (ρ k.val w)))) ∂L.L.chart.dk := by
  let ψ := (ℓ.comp e).comp (ρ x)
  let H (g : G₀) := f g * ψ (ρ g (A w))
  have hc : Continuous H := f.locallyConstant.continuous.mul
    (matrixCoefficient_isLocallyConstant ρ ψ (A w) (hρ.1 _)).continuous
  have hint : Integrable H X.D.dg :=
    hc.integrable_of_hasCompactSupport (f.hasCompactSupport.mul_right)
  have : SecondCountableTopology L.L.chart.U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology L.L.chart.K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : LocallyCompactSpace L.L.chart.U := L.L.chart.closed.locallyCompactSpace
  have : CompactSpace L.L.chart.K := isCompact_iff_compactSpace.mp L.L.chart.compact
  refine (Hecke.integratedAction_dual X.D.dg ρ hρ.1 f (A w) ψ).trans ?_
  refine (InductionKernel.rearrange ((TwistedIwasawa.twistedIwasawa X).2.2 L x) hint).trans ?_
  apply integral_congr_ae
  filter_upwards with k
  rw [Hecke.integratedAction_dual, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with m
  rw [hb]
  let d (a : L.L.chart.U) := x⁻¹ * (rationalTwist X.α).right (L.L.chart.j m) (a.val * k.val)
  change (∫ a, f (d a) * ℓ (e (ρ x (ρ (d a) (A w)))) ∂L.L.chart.du) = _
  simp only [d, E.point, map_smul, smul_eq_mul, integral_mul_const]
  ring

private theorem columns :
    ∃ col : L.L.chart.K → W →ₗ[ℂ] V, ∀ k v x,
      e (ρ x (col k v)) = Hecke.integratedAction M.D.dg π hπ.1 (b x k) (B v) := by
  obtain ⟨⟨J, -, hJ, -⟩, hcov, -⟩ := (InductionEntries.inductionEntries L f).2.2 b hb
  let D := Hecke.integratedAction M.D.dg π hπ.1
  have hc (k : L.L.chart.K) (v : W) :
      ∃ w, ∀ x, e (ρ x w) = D (b x k) (B v) := by
    apply E.lifts (fun x => D (b x k) (B v))
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      have ho := J.isOpen.preimage (continuous_const.mul continuous_id :
        Continuous (fun y : G₀ => x⁻¹ * y))
      filter_upwards [ho.mem_nhds (show x ∈ (fun y => x⁻¹ * y) ⁻¹' (J : Set G₀) by simp)] with y hy
      have eq := hJ x k (x⁻¹ * y) hy
      rw [mul_inv_cancel_left] at eq
      rw [eq]
    · intro a u x
      have h : b (i₀ a * u.val * x) k = ((r a : ℂ) / r 1) • leftTranslate a (b x k) := by
        apply Subtype.ext
        funext y
        obtain ⟨m, rfl⟩ : ∃ m, y = a * m := ⟨a⁻¹ * y, (mul_inv_cancel_left a y).symm⟩
        change b _ k (a * m) = ((r a : ℂ) / r 1) * b x k (a⁻¹ * (a * m))
        rw [inv_mul_cancel_left, hcov]
      rw [h, map_smul, LinearMap.smul_apply]
      exact congrArg (((r a : ℂ) / r 1) • ·) (Hecke.integratedAction_leftTranslate
        M.D.dg π hπ.1 a _ (B v))
  choose c h using hc
  refine ⟨fun k => { toFun := c k, map_add' := ?_, map_smul' := ?_ }, h⟩
  · intro v w
    apply E.separates
    intro x
    rw [h, map_add, map_add, map_add, map_add, h, h]
  · intro a v
    apply E.separates
    intro x
    simp only [map_smul, h, RingHom.id_apply]

omit hb in
/-- The diagonal integral computes the distribution for arbitrary admissible
representations and linear twisting operators in this evaluation model. -/
theorem trace : twistedDistribution X.D.dg ρ hρ A =
    induce L (twistedDistribution M.D.dg π hπ B) := by
  apply LinearMap.ext
  intro f
  obtain ⟨b, hb, -⟩ := (InductionEntries.inductionEntries L f).2.1
  obtain ⟨⟨J, -, hx, hy⟩, -, hd⟩ := (InductionEntries.inductionEntries L f).2.2 b hb
  obtain ⟨col, hc⟩ := E.columns hπ f b hb
  have ha := E.evaluate hρ hπ f b hb
  let R := Character.finiteRankIntegratedAction X.D.dg ρ hρ f
  let T : finiteRankEnd V := ⟨R.val.comp A, R.property.comp_right _⟩
  let Y := fixedVectors ρ J.toSubgroup
  have : FiniteDimensional ℂ Y := hρ.2 J
  have hcol (k : L.L.chart.K) (v : W) : col k v ∈ Y := by
    apply FiniteImageSplitting.mem_fixedVectors_iff.mpr
    intro t ht
    apply E.separates
    intro x
    rw [← Module.End.mul_apply, ← map_mul, hc, hc, hx x k t ht]
  have hT : T.val.range ≤ Y := by
    rintro _ ⟨w, rfl⟩
    apply FiniteImageSplitting.mem_fixedVectors_iff.mpr
    intro t ht
    apply E.separates
    intro x
    rw [← Module.End.mul_apply, ← map_mul]
    apply Module.eval_apply_injective ℂ
    apply LinearMap.ext
    intro ℓ
    change ℓ (e (ρ (x * t) (Hecke.integratedAction X.D.dg ρ hρ.1 f (A w)))) =
      ℓ (e (ρ x (Hecke.integratedAction X.D.dg ρ hρ.1 f (A w))))
    rw [ha, ha]
    apply integral_congr_ae
    filter_upwards with k
    rw [hx x k t ht]
  let U := OpenSubgroup.comap L.L.chart.K.subtype continuous_subtype_val J
  have : CompactSpace L.L.chart.K := isCompact_iff_compactSpace.mp L.L.chart.compact
  obtain ⟨I, hI, z, c, hs⟩ := InductionTrace.weights L.L.chart.dk (fun k => (X.D.ω k.val : ℂ))
    (X.D.continuous.comp continuous_subtype_val) U
  let p (k : L.L.chart.K) := (col k).codRestrict Y (hcol k)
  let q (k : L.L.chart.K) := (e.comp (ρ k.val)).comp Y.subtype
  have hop : FiniteRankEnd.onSubspace T.val Y hT = ∑ j, c j • (p (z j)).comp (q (z j)) := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    apply E.separates
    intro x
    apply Module.eval_apply_injective ℂ
    apply LinearMap.ext
    intro ℓ
    let ψ := ((ℓ.comp e).comp (ρ x)).comp Y.subtype
    change ℓ (e (ρ x (Hecke.integratedAction X.D.dg ρ hρ.1 f (A w.val)))) =
      ψ ((∑ j, c j • (p (z j)).comp (q (z j))) w)
    rw [ha]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul]
    simp_rw [← hc]
    apply hs (fun k => ℓ (e (ρ x (col k (e (ρ k.val w.val))))))
    intro k t ht
    have hh : ρ t.val w.val = w.val :=
      FiniteImageSplitting.mem_fixedVectors_iff.mp w.property t.val ht
    rw [Subgroup.coe_mul, map_mul, Module.End.mul_apply, hh, hc, hc, hy x k t ht]
  have hdiag : L.L.chart.constantTest X.D.ω X.D.continuous f =
      ∑ j, c j • b (z j).val (z j) := by
    apply Subtype.ext
    funext m
    rw [ParabolicChart.constantTest_apply, hd, Submodule.coe_sum, Finset.sum_apply]
    apply hs (fun k => b k.val k m)
    intro k t ht
    change b (k.val * t.val) (k * t) m = _
    rw [hx k.val (k * t) t.val ht, hy k.val k t ht]
  change FiniteRankEnd.trace T =
    twistedDistribution M.D.dg π hπ B (L.L.chart.constantTest X.D.ω X.D.continuous f)
  rw [FiniteRankEnd.trace_eq_subspace T Y hT, hop, hdiag, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, map_smul]
  apply congrArg (c j • ·)
  symm
  let S := Character.finiteRankIntegratedAction M.D.dg π hπ (b (z j).val (z j))
  exact FiniteRankEnd.trace_eq_of_factorization ⟨S.val.comp B, S.property.comp_right _⟩
    (p (z j)) (q (z j)) (LinearMap.ext fun v => (hc (z j) v (z j).val).symm)

end EvaluationModel
end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
