import Langlands.Endoscopy.GenericIntertwining.WeylProduct
import Langlands.Representation.CompactCoefficient.FixedVectorsFiniteDimensional

/-! # Testing a weak Weyl integral by an algebraic functional -/

noncomputable section
open MeasureTheory Topology Filter

namespace Langlands.Endoscopy.GenericIntertwining.Lift

open CompactCoefficientClass

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {D P : Parabolic G} (w : Lift D P) {π : Representation ℂ D.M V}
    [LocallyCompactSpace D.M]

/-- The level only depends on the input section and the point of evaluation.
It works simultaneously for every intertwining map of this type. -/
theorem exists_eval_level (f : D.sections π) (g : G) :
    ∃ N : OpenSubgroup D.M, IsCompact (N : Set D.M) ∧
      ∀ J : (D.ind π).IntertwiningMap (P.ind (w.act π)),
        P.eval (w.act π) (J f) g ∈ fixedVectors π N.toSubgroup := by
  obtain ⟨O, hO⟩ := Induction.smoothInduced_smooth D.P
    (twist D.half.toMonoidHom (π.comp D.split.projection)) f
  let u (m : D.M) := Subgroup.inclusion P.split.levi_le (w.levi m)
  have hu : Continuous u := by
    apply continuous_induced_rng.mpr
    change Continuous (fun m : D.M => (w.levi m : G))
    exact continuous_subtype_val.comp (show Continuous (fun m : D.M => w.levi m) from
      w.levi.continuous)
  have hu₁ : u 1 = 1 := by simp [u]
  let a (m : D.M) : G := g⁻¹ * (u m : G) * g
  have ha : Continuous a := (continuous_const.mul (continuous_subtype_val.comp hu)).mul continuous_const
  have h₁ : ∀ᶠ m in 𝓝 (1 : D.M), a m ∈ O :=
    (O.isOpen.preimage ha).mem_nhds (by simp [a, hu₁])
  have h₂ : ∀ᶠ m in 𝓝 (1 : D.M), P.half.toMonoidHom (u m) = 1 :=
    (P.half.isOpen_ker.preimage hu).mem_nhds (by simp [hu₁])
  obtain ⟨N, hN, hsub⟩ := compactOpenSubgroupBasis D.M _ (h₁.and h₂)
  refine ⟨N, hN, fun J m => ?_⟩
  obtain ⟨hm, hδ⟩ := hsub m.property
  have hfix : D.ind π (a m) f = f := hO ⟨a m, hm⟩
  have hJ : P.ind (w.act π) (a m) (J f) = J f :=
    (DFunLike.congr_fun (J.isIntertwining' (a m)) f).symm.trans (congrArg J hfix)
  have he : P.eval (w.act π) (J f) (g * a m) = P.eval (w.act π) (J f) g :=
    congrArg (fun r => P.eval (w.act π) r g) hJ
  have hprod : g * a m = (u m : G) * g := by simp [a, ← mul_assoc]
  rw [hprod] at he
  have hcov : P.eval (w.act π) (J f) ((u m : G) * g) =
      (P.half.toMonoidHom (u m) : ℂ) • π (w.levi.symm (P.split.projection (u m)))
        (P.eval (w.act π) (J f) g) := (J f).1.2 (u m) g
  have hproj : P.split.projection (u m) = w.levi m := P.split.projection_levi _
  rw [hδ, Units.val_one, one_smul, hproj, w.levi.symm_apply_apply] at hcov
  exact hcov.symm.trans he

variable [MeasurableSpace G] [BorelSpace G]

/-- Average the test over the level. No smoothness of the algebraic
functional is assumed. -/
def smoothRead (hs : IsSmooth π) (f : D.sections π) (g : G)
    (ℓ : Module.Dual ℂ V) : SmoothDual π :=
  let N := (w.exists_eval_level f g).choose
  let hc := (w.exists_eval_level f g).choose_spec.1
  ⟨dualAverage Measure.haar π hs N hc ℓ, dualAverage_isSmoothVector Measure.haar π hs N hc ℓ⟩

theorem smoothRead_eval (hs : IsSmooth π) (f : D.sections π) (g : G) (ℓ : Module.Dual ℂ V)
    (J : (D.ind π).IntertwiningMap (P.ind (w.act π))) :
    (w.smoothRead hs f g ℓ).val (P.eval (w.act π) (J f) g) = ℓ (P.eval (w.act π) (J f) g) :=
  dualAverage_apply_of_fixed Measure.haar π hs _ (w.exists_eval_level f g).choose_spec.1 ℓ
    ((w.exists_eval_level f g).choose_spec.2 J)

/-- Scalar integrand using an arbitrary representative of each left coset. -/
def scalarRead (hs : IsSmooth π) (f : D.sections π) (g : G)
    (ℓ : Module.Dual ℂ V) (q : w.domain) : ℂ :=
  (w.smoothRead hs f g ℓ).val (D.eval π f (w.rep⁻¹ * (Quotient.out q : P.N).val * g))

theorem integral_scalarRead [MeasurableSpace w.domain] {μ : Measure w.domain}
    {J : (D.ind π).IntertwiningMap (P.ind (w.act π))}
    (hj : w.Realizes π μ J) (hs : IsSmooth π) (f : D.sections π) (g : G)
    (ℓ : Module.Dual ℂ V) :
    Integrable (w.scalarRead hs f g ℓ) μ ∧
      (∫ q, w.scalarRead hs f g ℓ q ∂μ) = ℓ (P.eval (w.act π) (J f) g) := by
  obtain ⟨F, hF, hi⟩ := hj f g
  have e : w.scalarRead hs f g ℓ = fun q => (w.smoothRead hs f g ℓ).val (F q) := by
    funext q
    unfold scalarRead
    rw [← hF, Quotient.out_eq]
  rw [e]
  exact ⟨(hi _).1, (hi _).2.trans (w.smoothRead_eval hs f g ℓ J)⟩

end Langlands.Endoscopy.GenericIntertwining.Lift
