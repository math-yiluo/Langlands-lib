import Langlands.Stabilization.Geometric.LocalProjectedSupport
import Langlands.Stabilization.Geometric.LocalSourceCharacter

/-! # Interpolation on compact sets of central translates of singular fibres -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set Filter Topology
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.SourceCentre

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm CentralTranslation
open Local Local.HeightChart Local.Weighted SourceHeight HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F} (C : SourceCentre M)
  (H : SourceHeight M)

/-- Pullback by a central translation, normalized to act trivially on
tests transforming by the inverse central character. -/
def twistClass (z : C.Z) : Module.End ℂ M.tests.Q :=
  (C.ζ z : ℂ) • invariantMap (C.measures z)

theorem twistClass_test (z : C.Z) (f : SchwartzBruhat (rationalPoints M.G)) :
    C.twistClass z (M.tests.classOf f) =
      M.tests.classOf ((C.ζ z : ℂ) • CentralTranslation.source M (C.pointOf z) f) := by
  exact (map_smul M.tests.classOf (C.ζ z : ℂ) (CentralTranslation.source M (C.pointOf z) f)).symm

theorem locallyConstant_twist (u : M.tests.Q) :
    IsLocallyConstant (fun z : C.Z => C.twistClass z u) := by
  obtain ⟨f, rfl⟩ := M.tests.kernel.mkQ_surjective u
  obtain ⟨K,hK⟩ := ((twistedHeight M.α).includeTest f).property.1
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro z
  have ht : Tendsto (fun w : C.Z => w.val / z.val) (𝓝 z) (𝓝 1) := by
    simpa only [div_self'] using (continuous_subtype_val.div_const z.val).tendsto z
  have hm := ht (K.1.isOpen.mem_nhds K.toSubgroup.one_mem)
  filter_upwards [hm, C.smooth.eventually_eq z] with w hw he
  change C.twistClass w (M.tests.classOf f) = C.twistClass z (M.tests.classOf f)
  rw [C.twistClass_test w f, C.twistClass_test z f, he]
  apply congrArg M.tests.classOf
  apply congrArg ((C.ζ z : ℂ) • ·)
  apply Subtype.ext
  funext x
  change ((twistedHeight M.α).includeTest f).val (w.val * x) =
    ((twistedHeight M.α).includeTest f).val (z.val * x)
  simpa only [mul_one, ← mul_assoc, div_mul_cancel] using
    hK (w.val / z.val) hw 1 K.toSubgroup.one_mem (z.val * x)

theorem twist_supported (z : C.Z) (x : rationalPoints M.G) {d : Dist M.tests}
    (hd : d ∈ H.parameter.supported {H.param.P.value x}) :
    (C.twistClass z).dualMap d ∈ H.parameter.supported {H.param.P.value (z.val * x)} := by
  intro f hf
  change d (C.twistClass z (M.tests.classOf f)) = 0
  rw [C.twistClass_test z f]
  apply hd
  intro y hy
  change (C.ζ z : ℂ) * (f : SchwartzBruhat (rationalPoints M.G)).val (z.val * y) = 0
  apply mul_eq_zero_of_right
  exact hf _ (central_parameter H (C.pointOf z) (x := y) (y := x) hy)

theorem cut_supported {c : H.param.T} {d : Dist M.tests}
    (hd : d ∈ H.parameter.supported {c}) {U : Set H.param.T} (hu : IsClopen U)
    (u : M.tests.Q) [Decidable (c ∈ U)] :
    d (H.parameter.project hu u) = if c ∈ U then d u else 0 := by
  rw [H.parameter.supported_eq_sum (finite_singleton c), iSup_singleton] at hd
  split
  · next h =>
    rw [← sub_eq_zero, ← map_sub]
    apply (Submodule.mem_dualAnnihilator _).mp hd
    change ∀ᶠ i in classFilter H.parameter.index c, M.tests.eval i _ = 0
    filter_upwards [tendsto_comap (f := H.parameter.index) (hu.isOpen.mem_nhds h)] with i hi
    rw [map_sub, H.parameter.eval_project hu, ite_eq_left (show H.parameter.index i ∈ U from hi),
      sub_self]
  · next h =>
    apply (Submodule.mem_dualAnnihilator _).mp hd
    change ∀ᶠ i in classFilter H.parameter.index c, M.tests.eval i _ = 0
    filter_upwards [tendsto_comap (f := H.parameter.index)
      (hu.isClosed.isOpen_compl.mem_nhds h)] with i hi
    rw [H.parameter.eval_project hu, ite_eq_right (show H.parameter.index i ∉ U from hi)]

variable (W : Module.Dual ℂ (Dist M.tests))

/-- Translation law on a single semisimple fibre at a time. -/
def TwistInvariant : Prop :=
  ∀ (z : C.Z) (x : rationalPoints M.G) (d : Dist M.tests),
    d ∈ H.parameter.supported {H.param.P.value x} → W ((C.twistClass z).dualMap d) = W d

theorem fibre_representative (c : H.param.T) :
    ∃ u : M.tests.Q, ∀ d ∈ H.parameter.supported {c}, d u = W d := by
  by_cases hc : (H.param.fibre c).Nonempty
  · have fin := H.finite c hc
    rw [regularNear_singleton] at fin
    let V := vanishing M.tests (classFilter H.parameter.index c)
    let Ψ := W ∘ₗ V.dualAnnihilator.subtype ∘ₗ
      (Submodule.dualQuotEquivDualAnnihilator V).toLinearMap
    obtain ⟨u,hu⟩ := Submodule.mkQ_surjective V ((Module.evalEquiv ℂ (M.tests.Q ⧸ V)).symm Ψ)
    refine ⟨u, fun d hd => ?_⟩
    rw [H.parameter.supported_eq_sum (finite_singleton c), iSup_singleton] at hd
    obtain ⟨φ,hφ⟩ := (Submodule.dualQuotEquivDualAnnihilator V).surjective ⟨d, hd⟩
    have he := congrArg Subtype.val hφ
    change ((Submodule.dualQuotEquivDualAnnihilator V) φ).val = d at he
    rw [← he]
    change φ (V.mkQ u) = Ψ φ
    rw [hu, Module.apply_evalEquiv_symm_apply]
  · exact ⟨0, fun d hd => by rw [H.supported_empty hc hd, map_zero, map_zero]⟩

variable {C H W}

/-- Simultaneously interpolate on compact families of translates of
finitely many fibres by one ordinary orbital class. -/
theorem TwistInvariant.interpolate (h : C.TwistInvariant H W)
    {I : Type*} [Finite I] (x : I → rationalPoints M.G) (K : I → Set C.Z)
    (hk : ∀ i, IsCompact (K i)) :
    ∃ u : M.tests.Q, ∀ i, ∀ z ∈ K i, ∀ d ∈ H.parameter.supported {H.param.P.value (x i)},
      d (C.twistClass z u) = W d := by
  let p (i : I) (z : C.Z) := H.param.P.value (z.val * x i)
  have cont (i : I) : Continuous (p i) :=
    H.param.P.continuous.comp (continuous_subtype_val.mul_const (x i))
  let J := Σ i : I, (K i) × (H.parameter.supported {H.param.P.value (x i)})
  let label (j : J) := p j.1 j.2.1.val
  let row (j : J) := (C.twistClass j.2.1.val).dualMap j.2.2.val
  have cut {U : Set H.param.T} (hu : IsClopen U) (u : M.tests.Q) (j : J)
      [Decidable (label j ∈ U)] :
      row j (H.parameter.project hu u) = if label j ∈ U then row j u else 0 :=
    cut_supported H (c := label j) (C.twist_supported H _ (x j.1) j.2.2.property) hu u
  have bound : IsCompact (⋃ i, p i '' K i) :=
    isCompact_iUnion fun i => (hk i).image (cont i)
  suffices ∃ u : M.tests.Q, ∀ j : J, row j u = W j.2.2.val by
    obtain ⟨u,hu⟩ := this
    exact ⟨u, fun i z hz d hd => hu ⟨i,⟨z,hz⟩,⟨d,hd⟩⟩⟩
  refine glueEvaluations label row (fun {_} h => H.parameter.project h) cut _
    ⟨_, bound, fun j _ => mem_iUnion.mpr ⟨j.1, j.2.1.val, j.2.1.property, rfl⟩⟩ ?_
  intro c
  obtain ⟨u,hu⟩ := fibre_representative H W c
  let good (i : I) (v : M.tests.Q) :=
    ∀ d ∈ H.parameter.supported {H.param.P.value (x i)}, d v = W d
  let bad (i : I) := K i ∩ {z : C.Z | ¬ good i (C.twistClass z u)}
  have closed (i : I) : IsClosed {z : C.Z | ¬ good i (C.twistClass z u)} :=
    (C.locallyConstant_twist u {v | good i v}).isClosed_compl
  have hc : IsCompact (⋃ i, p i '' bad i) :=
    isCompact_iUnion fun i => ((hk i).inter_right (closed i)).image (cont i)
  refine ⟨_, ?_, hc.isClosed.isOpen_compl, u, ?_⟩
  · intro hm
    obtain ⟨i,z,hz,he⟩ := mem_iUnion.mp hm
    apply hz.2
    intro d hd
    exact (hu _ (he ▸ C.twist_supported H z (x i) hd)).trans (h z (x i) d hd)
  · rintro ⟨i,⟨z,hz⟩,⟨d,hd⟩⟩ hj
    by_contra hn
    exact hj (mem_iUnion.mpr ⟨i,z,⟨hz,fun g => hn (g d hd)⟩,rfl⟩)

end Langlands.Stabilization.Geometric.SourceCentre
