import Langlands.Endoscopy.CoTempered.MixedIntegral

/-! # Testing the two chamber integrals on flat sections -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.ChamberCoordinates
open GenericIntertwining MeasureTheory HarmonicAnalysis.SmoothWeakIntegral

universe g r m n
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} {D : WeylDiagram.{g,r} K}
  {P L N : Subgroup G} {O : OuterParabolic P L N} {R : Reflection O} {s : ℂ}
  (C : ChamberCoordinates.{g,r,m,n} D R s)

theorem source_at (f) (x : G) : (C.source f).1.1 x = C.outer (f.1.1 x) := by
  have h := C.source_eval ((D.I.induced s).act x f)
  have he : C.source ((D.I.induced s).act x f) =
      ((Reflection.outer O).ind C.π.representation) x (C.source f) :=
    LinearMap.congr_fun (C.source.toIntertwiningMap.isIntertwining' x) f
  rw [he] at h
  change (C.source f).1.1 (1 * x) = C.outer (f.1.1 (1 * x)) at h
  rwa [one_mul] at h

theorem source₀_at (f) (x : G) : (C.source₀ f).1.1 x = C.left (f.1.1 x) := by
  have h := C.source₀_eval ((D.left.P₀.induced s).act x f)
  have he : C.source₀ ((D.left.P₀.induced s).act x f) =
      (R.inner.ind C.σ.representation) x (C.source₀ f) :=
    LinearMap.congr_fun (C.source₀.toIntertwiningMap.isIntertwining' x) f
  rw [he] at h
  change (C.source₀ f).1.1 (1 * x) = C.left (f.1.1 (1 * x)) at h
  rwa [one_mul] at h

variable [MeasurableSpace N] (μ : Measure N) (B : (D.compact.fiber s).Bottom) (a d : ℂ)

/-- The two weak integrals on the same radical, tested on sections in
fixed spaces at zero, with values read in the inducing coordinates. -/
def FlatIntegrals : Prop :=
  (∀ f, let h := D.I.chart 0 s f
    HasIntegral C.π.representation μ (fun u : N => C.outer (h.1.1 (R.w⁻¹ * u.val)))
      (a⁻¹ • C.outer ((D.maximal s h).1.1 1))) ∧
  ∀ f, let h := D.left.P₀.chart 0 s f
    HasIntegral C.σ.representation μ (fun u : N => C.left (h.1.1 (R.w⁻¹ * u.val)))
      (d⁻¹ • C.right ((B h).1.1 1))

variable [BorelSpace N] [MeasurableSpace R.maximalDomain] [BorelSpace R.maximalDomain]
  [MeasurableSpace R.refinedDomain] [BorelSpace R.refinedDomain]

/-- Recover both actual Weyl integrals from flat tests without a comparison
of the two operators. -/
theorem realizes_iff_flat (ha : a ≠ 0) (hd : d ≠ 0) :
    C.Realizes μ B a d ↔ C.FlatIntegrals μ B a d := by
  obtain ⟨_, _, _, _, hmax, href⟩ := radicalCoordinates.{g,m,n} R μ
  constructor
  · rintro ⟨⟨J, hJ, eJ⟩, J₀, h₀, e₀⟩
    constructor
    · intro f
      let h := D.I.chart 0 s f
      have he := (hmax C.π J).mp hJ (C.source h)
      have eq := congrArg (fun y => a⁻¹ • y) (eJ h)
      rw [inv_smul_smul₀ ha] at eq
      rw [← eq] at he
      change HasIntegral _ μ _ (a⁻¹ • (C.target (D.maximal s h)).1.1 1) at he
      simp only [C.source_at, C.target_eval] at he
      exact he
    · intro f
      let h := D.left.P₀.chart 0 s f
      have he := (href C.σ J₀).mp h₀ (C.source₀ h)
      have eq := congrArg (fun y => d⁻¹ • y) (e₀ h)
      rw [inv_smul_smul₀ hd] at eq
      rw [← eq] at he
      change HasIntegral _ μ _ (d⁻¹ • (C.target₀ (B h)).1.1 1) at he
      simp only [C.source₀_at, C.target₀_eval] at he
      exact he
  · rintro ⟨hm, hr⟩
    constructor
    · let J := a⁻¹ • C.target.toIntertwiningMap.comp
        ((D.maximal s).comp C.source.symm.toIntertwiningMap)
      refine ⟨J, (hmax C.π J).mpr ?_, ?_⟩
      · intro f
        obtain ⟨v, rfl⟩ := C.source.toLinearEquiv.surjective f
        obtain ⟨h, rfl⟩ := (D.I.chart 0 s).surjective v
        let y := D.I.chart 0 s h
        change HasIntegral _ μ (fun u : N => (C.source y).1.1 (R.w⁻¹ * u.val))
          (a⁻¹ • (C.target (D.maximal s (C.source.symm (C.source y)))).1.1 1)
        simp only [Representation.Equiv.symm_apply_apply, C.source_at, C.target_eval]
        exact hm h
      · intro f
        change _ = a • a⁻¹ • C.target (D.maximal s (C.source.symm (C.source f)))
        rw [Representation.Equiv.symm_apply_apply, smul_inv_smul₀ ha]
    · let J := d⁻¹ • C.target₀.toIntertwiningMap.comp (B.comp C.source₀.symm.toIntertwiningMap)
      refine ⟨J, (href C.σ J).mpr ?_, ?_⟩
      · intro f
        obtain ⟨v, rfl⟩ := C.source₀.toLinearEquiv.surjective f
        obtain ⟨h, rfl⟩ := (D.left.P₀.chart 0 s).surjective v
        let y := D.left.P₀.chart 0 s h
        change HasIntegral _ μ (fun u : N => (C.source₀ y).1.1 (R.w⁻¹ * u.val))
          (d⁻¹ • (C.target₀ (B (C.source₀.symm (C.source₀ y)))).1.1 1)
        simp only [Representation.Equiv.symm_apply_apply, C.source₀_at, C.target₀_eval]
        exact hr h
      · intro f
        change _ = d • d⁻¹ • C.target₀ (B (C.source₀.symm (C.source₀ f)))
        rw [Representation.Equiv.symm_apply_apply, smul_inv_smul₀ hd]

end Langlands.Endoscopy.CoTempered.MainDiagram.ChamberCoordinates
