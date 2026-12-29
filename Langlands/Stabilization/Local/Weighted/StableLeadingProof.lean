import Langlands.Stabilization.Local.Weighted.StableLeadingStatement
import Langlands.Stabilization.Local.Weighted.StableCentralProof
import Langlands.Stabilization.Local.Weighted.Expansions.StableImageProof
import Langlands.Stabilization.Local.Weighted.Expansions.RationalSpaceLawsProof

/-! # Recovering the stable coefficient from ambient tests -/

noncomputable section
open Filter Topology
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted

open Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Endoscopy.Weighted.LogGerm Expansions
open private StableCentral.translated_zero StableCentral.middle_zero from
  Langlands.Stabilization.Local.Weighted.StableCentralProof

namespace StableLeading

/-- Exactness detected by evaluating a tensor on a subspace of tests. -/
private theorem tensor_test {D Q H G : Type} [AddCommGroup D] [Module ℂ D]
    [AddCommGroup Q] [Module ℂ Q] [AddCommGroup H] [Module ℂ H] [AddCommGroup G] [Module ℂ G]
    (K : Submodule ℂ H) (i : D →ₗ[ℂ] Q) (t : H →ₗ[ℂ] Module.Dual ℂ Q)
    (he : Function.Exact i (K.subtype.dualMap.comp t.flip))
    (V : Submodule ℂ G) [FiniteDimensional ℂ V] (x : V ⊗[ℂ] Q) :
    x ∈ LinearMap.range (i.lTensor (↥V)) ↔
      ∀ f ∈ K, (V.subtype ∘ₗ (TensorProduct.rid ℂ (↥V)).toLinearMap ∘ₗ (t f).lTensor (↥V)) x = 0 := by
  let r := K.subtype.dualMap.comp t.flip
  let e : V ⊗[ℂ] Module.Dual ℂ K →ₗ[ℂ] K →ₗ[ℂ] V :=
    dualTensorHom ℂ K V ∘ₗ (TensorProduct.comm ℂ (↥V) (Module.Dual ℂ K)).toLinearMap
  have hi : Function.Injective e :=
    (dualTensorHom_bijective_of_finite_projective_right (R := ℂ) (M := K) (N := V)).1.comp
      (TensorProduct.comm ℂ (↥V) (Module.Dual ℂ K)).injective
  have h (f : K) : V.subtype (e (r.lTensor (↥V) x) f) =
      (V.subtype ∘ₗ (TensorProduct.rid ℂ (↥V)).toLinearMap ∘ₗ (t f.val).lTensor (↥V)) x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul v q => rfl
  refine ((Module.Flat.lTensor_exact (↥V) he) x).symm.trans ?_
  change r.lTensor (↥V) x = 0 ↔ _
  constructor
  · intro hx f hf
    rw [← h ⟨f, hf⟩, hx, map_zero, LinearMap.zero_apply, map_zero]
  · intro hx
    apply hi
    apply LinearMap.ext
    intro f
    apply V.injective_subtype
    rw [h, hx f.val f.property, map_zero, LinearMap.zero_apply, map_zero]

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {S : StableInputs t L}
  {D : StableClassParameter M} {c : D.T} {laws : DescentLaws.{0}}
  {P : StabilityDomain} {B : LocalSystemB X}

/-- A coefficient has a stable lift exactly when its contractions vanish on the
ambient stable kernel. -/
private theorem criterion (hk : S.ConstantStable laws) (A : StableCentralChart S D c laws)
    (hl : A.InductionLift) (J : Submodule ℤ (A.I → ℤ)) (v : D.inputs S.levi c) :
    A.LiftAt J v ↔ ∀ f ∈ stableKernel X.tests (sourceRows X S.ambient),
      A.row.evaluate J (A.test f) (A.row.sigma J v) = 0 := by
  let K := stableKernel X.tests (sourceRows X S.ambient)
  let i := stableInclusion (D.atClass c) (sourceRows M S.levi) A.row.r
  have he : Function.Exact i (K.subtype.dualMap.comp A.test.flip) := by
    intro x
    constructor
    · intro hx
      apply hl
      exact (Submodule.mem_dualAnnihilator _).mpr fun f hf => LinearMap.congr_fun hx (⟨f, hf⟩ : K)
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := (stableAnn (D.atClass c) (sourceRows M S.levi) A.row.r).mkQ_surjective y
      apply LinearMap.ext
      intro f
      exact (A.pairing f.val (forgetStable _ _ z)).trans ((Submodule.mem_dualAnnihilator _).mp
        z.property.2 _ (hk f.val f.property))
  obtain ⟨_, _, h⟩ := rationalSpaceLaws F A.I A.N A.denominator
  let := (h A.row.S A.row.n J).2.2.1
  exact tensor_test K i A.test he (rationalU F A.N A.row.S A.row.n J) (A.row.sigma J v)

/-- If a generically vanishing function has an expansion consisting of a
constant and one positive-rank logarithmic class, both terms vanish. -/
private theorem separate {I : Type} [Fintype I] {W : Finset (I → ℤ)} (hw : 0 ∉ W)
    {d : Torus F I → ℝ} (hd : IsRadius d)
    (hb : ∃ b : ℝ, 0 < b ∧ ∀ᶠ a in 𝓝 1, d a ≤ b * coordinateRadius a)
    {N n : ℕ} (hN : 0 < N) (hn : 0 < n) {J : Submodule ℤ (I → ℤ)} (hJ : J ∈ classes W n)
    {u g : Torus F I → ℂ} (hu : GenericEq W u 0) (he : Equivalent W d u g)
    (x : ℂ) (b : Germ (atOne F I) ℂ) (hmem : b ∈ rationalU F N W n J)
    (hg : germ F I g = germ F I (fun _ => x) + b) : b = 0 ∧ x = 0 := by
  let k := g - fun _ => x
  have hk : germ F I k = b := by
    unfold k
    rw [map_sub, hg, add_sub_cancel_left]
  have he' : Equivalent W d k (fun _ => -x) := by
    have heq : k - (fun _ => -x) = g - 0 := by
      funext a
      simp [k]
    unfold Equivalent
    rw [heq]
    obtain ⟨r, hr, hs⟩ := he.symm
    refine ⟨r, hr, fun c hc => ?_⟩
    obtain ⟨C, hC, h⟩ := hs c hc
    refine ⟨C, hC, ?_⟩
    filter_upwards [h, hu] with a ha ha' hdom
    have hz := ha' (by
      intro α hα hwall
      have hpos := lt_of_le_of_lt (mul_nonneg hc.le (hd.1 a)) (hdom α hα)
      simp [hwall] at hpos)
    rw [Pi.sub_apply, ← hz]
    exact ha hdom
  obtain ⟨_, _, h⟩ := rationalSpaceLaws F I N hN
  obtain ⟨h0, hx⟩ := (h W n J).2.2.2.2.2 hw hn hJ d hd hb k (hk.symm ▸ hmem) (-x) he'
  exact ⟨hk.symm.trans h0, neg_eq_zero.mp hx⟩

/-- Separate the greatest class from the integral at a single input after all
other terms vanish on the ambient stable kernel. -/
private theorem one_input (hk : S.ConstantStable laws) (A : StableCentralChart S D c laws)
    (hl : A.InductionLift) (ih : LocalInductionHypotheses (StabilityAssertion P) t L)
    (hex : S.Equisingular B) (hreg : S.RegularStability B) (v : D.inputs S.levi c)
    (hv : v.val ∈ stableSourceOver M S.levi (D.fibre c)) (R : LeadingDevelopment P B A v) :
    A.Lifts v ∧ S.integral B v.val ∈ stableDual X.tests (sourceRows X S.ambient) := by
  classical
  have h (f : X.tests.Q) (hf : f ∈ stableKernel X.tests (sourceRows X S.ambient)) :
      A.row.evaluate R.greatest (A.test f) (A.row.sigma R.greatest v) = 0 ∧
      S.integral B v.val f = 0 := by
    obtain ⟨g, he, hg⟩ := R.expansion f
    have hm (i : R.H) : (fun a => (R.middle i).rows.integral B ((R.middle i).coefficient a).val f) =
        (0 : Torus F A.I → ℂ) := funext (StableCentral.middle_zero ih (R.middle i) f hf)
    have ht : A.top v f = A.row.evaluate R.greatest (A.test f) (A.row.sigma R.greatest v) := by
      unfold StableCentralChart.top
      apply Finset.sum_eq_single_of_mem R.greatest R.member
      intro J hJ hne
      exact (criterion hk A hl J v).mp (R.lower J hJ hne) f hf
    simp only [hm, map_zero, Finset.sum_const_zero, add_zero, ht] at hg
    have hz := StableCentral.translated_zero hex hreg A v hv f hf
    have hw := A.nonzero
    rw [← R.walls] at hz he hw
    refine separate hw A.radius A.bound A.denominator A.positive R.member hz he _ _ ?_ hg
    exact ((TensorProduct.rid ℂ (↥(rationalU F A.N A.row.S A.row.n R.greatest)))
      ((A.test f).lTensor _ (A.row.sigma R.greatest v))).property
  refine ⟨?_, (Submodule.mem_dualAnnihilator _).mpr fun f hf => (h f hf).2⟩
  intro J hJ
  by_cases hne : J = R.greatest
  · subst J
    exact (criterion hk A hl _ v).mpr fun f hf => (h f hf).1
  · exact R.lower J hJ hne

end StableLeading

open StableLeading in
/-- The ambient test criterion, recovery of the greatest coefficient and
stability on one fibre, with unique linear lifts on a common chart. -/
theorem stableLeadingLaws : StableLeadingLaws := by
  intro F _ _ _ _ _ X M t L S D c laws hk A hl
  refine ⟨criterion hk A hl, ?_⟩
  intro P B ih hex hreg
  have h := one_input hk A hl ih hex hreg
  refine ⟨fun v hv ⟨R⟩ => h v hv R, ?_⟩
  intro hs hr J hJ
  obtain ⟨_, _, hu⟩ := rationalSpaceLaws F A.I A.N A.denominator
  let := (hu A.row.S A.row.n J).2.2.1
  obtain ⟨_, hmem, hmap⟩ := (stableImage M.tests (D.atClass c) (sourceRows M S.levi) _
    A.row.r).2 (rationalU F A.N A.row.S A.row.n J)
  apply (hmap _ (A.row.sigma J)).mp
  intro v
  apply (hmem _).mp
  by_cases hv : v = 0
  · rw [hv, map_zero]
    exact Submodule.zero_mem _
  obtain ⟨R⟩ := hr v hv
  exact (h v (hs v) R).1 J hJ

end Langlands.Stabilization.Local.Weighted
