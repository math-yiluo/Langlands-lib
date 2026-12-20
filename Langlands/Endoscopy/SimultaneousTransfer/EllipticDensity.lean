import Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalVanishing
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Filter Topology MeasureTheory
namespace Langlands.Endoscopy.SimultaneousTransfer
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation

universe u v w
variable {V : Type v} [TopologicalSpace V] [MeasurableSpace V]
  {E : Type w} [AddCommGroup E] [Module ℂ E]

/-- A density formula on cuspidal tests for the Fourier transforms of
functionals on a germ space. The intended open set is regular elliptic. -/
structure EllipticDensity (cusp : Submodule ℂ (SchwartzBruhat V))
    (H : cusp →ₗ[ℂ] E) where
  ell : Set V
  isOpen : IsOpen ell
  cuspidal : SchwartzBruhat.supportedIn ell ≤ cusp
  μ : Measure V
  density : ∀ l : Module.Dual ℂ E, ∃ d : V → ℂ, ∀ f : cusp,
    IntegrableOn (fun x => d x * f.val x) ell μ ∧
    l (H f) = ∫ x in ell, d x * f.val x ∂μ

namespace EllipticDensity
variable {cusp : Submodule ℂ (SchwartzBruhat V)} {H : cusp →ₗ[ℂ] E}
  (P : EllipticDensity cusp H)

/-- Cuspidal tests supported in the regular elliptic part of a prescribed set. -/
def regular (U : Set V) : Submodule ℂ cusp :=
  (SchwartzBruhat.supportedIn (P.ell ∩ U)).comap cusp.subtype

section
variable [LocallyCompactSpace V] [SecondCountableTopology V]
  [ZeroDimensionalSpace V] [BorelSpace V]

theorem local_mem (U : Set V) (f : cusp) (hf : Function.support f.val ⊆ U) :
    H f ∈ (P.regular U).map H := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro l hl
  obtain ⟨d, hd⟩ := P.density l
  let := P.isOpen.locallyCompactSpace
  let K := CompactExhaustion.choice P.ell
  choose S cl included inside using fun n => SchwartzBruhat.exists_isClopen_between
    ((K.isCompact n).image (continuous_subtype_val (p := (· ∈ P.ell)))) P.isOpen
    (by rintro _ ⟨x, _, rfl⟩; exact x.property)
  have supp (n : ℕ) : Function.support (SchwartzBruhat.cutoff (cl n) f.val) ⊆ P.ell ∩ U := by
    intro x hx
    have mem := SchwartzBruhat.mem_of_cutoff_ne_zero (cl n) f.val hx
    refine ⟨inside n mem, hf ?_⟩
    change SchwartzBruhat.cutoff (cl n) f.val x ≠ 0 at hx
    rw [SchwartzBruhat.cutoff_apply, Set.indicator_of_mem mem] at hx
    exact hx
  let g (n : ℕ) : cusp := ⟨SchwartzBruhat.cutoff (cl n) f.val,
    P.cuspidal (show Function.support _ ⊆ P.ell from fun _ h => (supp n h).1)⟩
  have zero (n : ℕ) : (∫ x in P.ell, d x * (g n).val x ∂P.μ) = 0 := by
    rw [← (hd (g n)).2]
    exact (Submodule.mem_dualAnnihilator _).mp hl _ ⟨g n, supp n, rfl⟩
  rw [(hd f).2]
  refine tendsto_nhds_unique (l := atTop) (f := fun n => ∫ x in P.ell, d x * (g n).val x ∂P.μ)
    ?_ (by simp only [zero]; exact tendsto_const_nhds)
  apply tendsto_integral_of_dominated_convergence (fun x => ‖d x * f.val x‖)
    (fun n => (hd (g n)).1.aestronglyMeasurable) (hd f).1.norm
  · intro n
    apply Eventually.of_forall
    intro x
    change ‖d x * SchwartzBruhat.cutoff (cl n) f.val x‖ ≤ _
    rw [SchwartzBruhat.cutoff_apply]
    by_cases h : x ∈ S n
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, mul_zero, norm_zero]
      exact norm_nonneg _
  · filter_upwards [ae_restrict_mem P.isOpen.measurableSet] with x hx
    obtain ⟨m, hm⟩ := K.exists_mem ⟨x, hx⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop m] with n hn
    change d x * f.val x = d x * SchwartzBruhat.cutoff (cl n) f.val x
    rw [SchwartzBruhat.cutoff_apply, Set.indicator_of_mem (included n ⟨⟨x, hx⟩, K.subset hn hm, rfl⟩)]
end

/-- An injective operator on a finite-dimensional space cannot move a vector
permanently into a subspace unless it started there. -/
theorem mem_of_eventually_pow [FiniteDimensional ℂ E] (D : Module.End ℂ E)
    (inj : Function.Injective D) (W : Submodule ℂ E) (x : E)
    (hx : ∀ᶠ n : ℕ in atTop, (D ^ n) x ∈ W) : x ∈ W := by
  let A : Submodule ℂ E := ⨅ n : ℕ, W.comap (D ^ n)
  have step (v : E) (hv : v ∈ A) : D v ∈ A := by
    refine (Submodule.mem_iInf (fun n : ℕ => W.comap (D ^ n))).mpr fun n => ?_
    change (D ^ n) (D v) ∈ W
    rw [← Module.End.mul_apply, ← pow_succ]
    exact ((Submodule.mem_iInf (fun n : ℕ => W.comap (D ^ n))).mp hv) (n + 1)
  have back (v : E) (hv : D v ∈ A) : v ∈ A := by
    have hinj : Function.Injective (D.restrict step) :=
      fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h))
    obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective hinj ⟨D v, hv⟩
    exact (inj (show D w.val = D v from congrArg Subtype.val hw)) ▸ w.property
  obtain ⟨m, hm⟩ := eventually_atTop.1 hx
  have h : (D ^ m) x ∈ A := by
    refine (Submodule.mem_iInf (fun n : ℕ => W.comap (D ^ n))).mpr fun n => ?_
    change (D ^ n) ((D ^ m) x) ∈ W
    rw [← Module.End.mul_apply, ← pow_add]
    exact hm _ (Nat.le_add_left _ _)
  have down (k : ℕ) : (D ^ k) x ∈ A → x ∈ A := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact fun a => ih (back _ a)
  have h0 : (D ^ 0) x ∈ W := (Submodule.mem_iInf (fun n : ℕ => W.comap (D ^ n))).mp (down m h) 0
  simpa using h0

section
variable {F : Type u} [Field F] [TopologicalSpace F] [AddCommGroup V] [Module F V]
  [ContinuousSMul F V]

omit [MeasurableSpace V] in
theorem contract (s : Fˣ) (hs : Tendsto (fun n : ℕ => (↑(s ^ n) : F)) atTop (𝓝 0))
    (f : SchwartzBruhat V) {U : Set V} (hU : U ∈ 𝓝 (0 : V)) :
    ∀ᶠ n : ℕ in atTop, Function.support (scalarDilation (s ^ n) f) ⊆ U := by
  obtain ⟨W, hWU, hW, h0⟩ := mem_nhds_iff.mp hU
  have h : IsOpen {p : F × V | p.1 • p.2 ∈ W} := hW.preimage (continuous_fst.smul continuous_snd)
  have hK : IsCompact (tsupport f) := f.hasCompactSupport
  obtain ⟨A, B, hA, _, hA0, hB, hAB⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : F))) hK h (by
      rintro ⟨t, x⟩ ⟨ht, _⟩
      change t • x ∈ W
      rw [show t = 0 from ht, zero_smul]
      exact h0)
  filter_upwards [hs.eventually (hA.mem_nhds (hA0 rfl))] with n hn
  intro x hx
  have mem : (s ^ n)⁻¹ • x ∈ tsupport f := subset_tsupport f hx
  have goal : (s ^ n) • ((s ^ n)⁻¹ • x) ∈ W := hAB (a := (↑(s ^ n), (s ^ n)⁻¹ • x)) ⟨hn, hB mem⟩
  rw [smul_inv_smul] at goal
  exact hWU goal

variable [LocallyCompactSpace V] [SecondCountableTopology V]
  [ZeroDimensionalSpace V] [BorelSpace V] [FiniteDimensional ℂ E]

/-- The prescribed Fourier germ of a cuspidal test is attained on the regular
elliptic part of every neighborhood of zero. -/
theorem approximate (s : Fˣ) (hs : Tendsto (fun n : ℕ => (↑(s ^ n) : F)) atTop (𝓝 0))
    (D : Module.End ℂ E) (inj : Function.Injective D)
    (dilate : ∀ f : cusp, ∃ g : cusp, g.val = scalarDilation s f.val ∧ H g = D (H f))
    {U : Set V} (hU : U ∈ 𝓝 (0 : V)) (f : cusp) :
    ∃ g ∈ P.regular U, H g = H f := by
  have powers (n : ℕ) : ∃ g : cusp, g.val = scalarDilation (s ^ n) f.val ∧ H g = (D ^ n) (H f) := by
    induction n with
    | zero =>
      refine ⟨f, Subtype.ext (funext fun x => ?_), by simp⟩
      simp only [scalarDilation_apply, pow_zero, inv_one, one_smul]
    | succ n ih =>
      obtain ⟨g, eg, hg⟩ := ih
      obtain ⟨b, eb, hb⟩ := dilate g
      refine ⟨b, ?_, by rw [hb, hg, pow_succ', Module.End.mul_apply]⟩
      rw [eb, eg, pow_succ']
      apply Subtype.ext
      funext x
      rw [scalarDilation_apply, scalarDilation_apply, scalarDilation_apply, mul_inv_rev, mul_smul]
  change H f ∈ (P.regular U).map H
  apply mem_of_eventually_pow D inj
  filter_upwards [contract s hs f.val hU] with n hn
  obtain ⟨g, eg, hg⟩ := powers n
  rw [← hg]
  exact P.local_mem U g (eg.symm ▸ hn)

end
end EllipticDensity
end Langlands.Endoscopy.SimultaneousTransfer
