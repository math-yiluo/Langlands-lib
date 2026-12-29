import Langlands.Stabilization.Local.TwistedInducedTraces
import Langlands.Stabilization.Local.OrbitalExtensionProof
import Langlands.GroupScheme.Dynamic.FiberwiseContainment
import Langlands.GroupScheme.Torus.IsomorphismLocus

/-! # Comparing proper constant terms and induced trace spaces -/

noncomputable section
open CategoryTheory
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open HarmonicAnalysis BaseChange PadicTraceBound Schwartz
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe u
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M Y : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M}

omit [CharZero F] in
private theorem proper_iff (W : SourceLevi M Y) :
    W.L.IsProper ↔ ¬ IsIso (W.L.levi ≫ W.L.incl) := by
  let i := W.L.levi ≫ W.L.incl
  constructor
  · intro h hi
    let : IsIso i := hi
    apply h
    have hr : (⊤ : SubgroupFunctor M.G) ≤ SubgroupFunctor.range i := by
      rw [← SubgroupFunctor.range_id M.G]
      exact SubgroupFunctor.range_le_of_factor (inv i) (IsIso.inv_hom_id i)
    apply SubgroupFunctor.ext
    intro T
    apply Subgroup.ext
    intro x
    exact ⟨fun _ => Subgroup.mem_top _, fun hx => hr T hx⟩
  · intro h he
    apply h
    let : Mono i.hom.hom :=
      (W.L.rational.isClosedSubgroup.comp W.L.parabolic.isClosedSubgroup).mono_overHom
    let : IsIso i.hom.hom := DynamicContainment.isIso_of_range_eq_top i he
    let : IsIso i.hom.hom.left := (Over.forget _).map_isIso i.hom.hom
    exact TorusIsomorphismLocus.isIso_of_underlying i

private theorem normalized_eq (laws : DescentLaws.{0}) (W : SourceLevi M Y)
    {c : M.tests.Q →ₗ[ℂ] Y.tests.Q} (h : NormalizedTerm W c) :
    c = W.constant laws := by
  apply LinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := M.tests.kernel.mkQ_surjective x
  obtain ⟨g, hg, gv⟩ := h f
  obtain ⟨k, kv, hk⟩ := W.onTests laws f
  have he : g = k := Subtype.ext (funext fun y => (gv y).trans (kv y).symm)
  exact hg.symm.trans ((congrArg Y.tests.classOf he).trans hk.symm)

private theorem induced_eq {C : ComparisonInputs t L} {I : ComparisonDomain}
    (laws : DescentLaws.{0}) (cov : DescentCoverage C I) :
    inducedForms C I = EpsilonBound.induced M laws := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨Y, W, K, E, V, _, _, _, Λ, _, rows, τ, h, rfl⟩
    refine Submodule.subset_span ⟨Y, W, (proper_iff W).2 h, τ, ?_⟩
    rw [normalized_eq laws W rows.normalized]
    rfl
  · apply Submodule.span_le.mpr
    rintro _ ⟨Y, W, h, τ, rfl⟩
    obtain ⟨K, E, V, _, _, _, Λ, _, ⟨rows⟩⟩ := cov W h
    refine Submodule.subset_span ⟨Y, W, K, E, V, _, _, _, Λ, _, rows, τ, (proper_iff W).1 h, ?_⟩
    rw [normalized_eq laws W rows.normalized]
    rfl

private theorem cusp_iff (laws : DescentLaws.{0}) (q : (sourceChart M).almost.Q) :
    EpsilonBound.Cuspidal (M := M) q ↔
      ∀ δ ∈ EpsilonBound.induced M laws, classCoefficient (sourceChart M) δ q = 0 := by
  constructor
  · intro h δ hδ
    funext a
    let x : M.tests.Q := (sourceChart M).component a q
    change δ x = 0
    induction hδ using Submodule.span_induction with
    | mem δ hd =>
      obtain ⟨Y, W, hw, τ, rfl⟩ := hd
      have hz : W.constant laws x = 0 := by
        apply SourceRestriction.eq_of_eval (L := W.L) Y.d laws.separation
        intro p
        refine (W.eval laws p x).trans (Eq.trans ?_ (map_zero (Y.tests.eval p.val)).symm)
        change (sourceChart M).compact.eval (W.L.ambient p) ((sourceChart M).component a q) = 0
        rw [OrbitalChart.eval_component, h W hw p, mul_zero]
      rw [LinearMap.comp_apply, hz, map_zero]
    | zero => rfl
    | add _ _ _ _ h₁ h₂ => rw [LinearMap.add_apply, h₁, h₂, add_zero]
    | smul c _ _ h₁ => rw [LinearMap.smul_apply, h₁, smul_zero]
  · intro h Y W hw p
    let τ := Y.tests.eval p.val
    let a := (sourceChart M).ht (W.L.ambient p)
    have hz := congrFun (h (τ.comp (W.constant laws))
      (Submodule.subset_span ⟨Y, W, hw, τ, rfl⟩)) a
    change Y.tests.eval p.val (W.constant laws ((sourceChart M).component a q)) = 0 at hz
    have ha : (sourceChart M).compact.eval (W.L.ambient p) ((sourceChart M).component a q) = 0 :=
      (W.eval laws p _).symm.trans hz
    simpa [OrbitalChart.eval_component, HeightChart.point, a] using ha

theorem twistedInducedTraces : TwistedInducedTracesStatement.{u} := by
  intro F _ _ _ _ _ X M t L C I laws cov Z
  have he : Z = EpsilonBound.induced M laws := induced_eq laws cov
  refine ⟨he, fun q => ?_, ?_⟩
  · rw [he]
    exact cusp_iff laws q
  intro A U Ω E red
  constructor
  · apply le_antisymm
    · refine sup_le (Submodule.span_le.mpr ?_) le_sup_right
      rintro _ ⟨π, hπ | hπ, rfl⟩
      · obtain ⟨_, _, _, ρ, hρ, _, z, _, hz⟩ := red.2.1 π hπ
        apply Submodule.mem_sup.mpr
        refine ⟨z • ρ.trace, Submodule.smul_mem _ z (Submodule.subset_span ⟨ρ, hρ, rfl⟩),
          π.trace - z • ρ.trace, he.ge hz, ?_⟩
        rw [add_comm, sub_add_cancel]
      · exact Submodule.mem_sup.mpr ⟨π.trace, Submodule.subset_span ⟨π, hπ, rfl⟩,
          0, Z.zero_mem, add_zero _⟩
    · exact sup_le_sup (Submodule.span_mono (Set.image_mono Set.subset_union_right)) le_rfl
  intro π hπ
  obtain ⟨_, _, _, ρ, hρ, _, z, hz, hd⟩ := red.2.1 π hπ
  refine ⟨ρ, hρ, z, hz, fun q hq => ?_⟩
  have hc : classCoefficient (sourceChart M) π.trace q =
      z • classCoefficient (sourceChart M) ρ.trace q := by
    funext a
    exact sub_eq_zero.mp (congrFun ((cusp_iff laws q).mp hq _ hd) a)
  refine ⟨hc, ?_⟩
  funext s
  unfold Unitary.almost classSpectralFunction
  rw [hc]
  change (∑' x, Spectral.phase x s * (z * classCoefficient (sourceChart M) ρ.trace q x)) =
    z * ∑' x, Spectral.phase x s * classCoefficient (sourceChart M) ρ.trace q x
  rw [← tsum_mul_left]
  exact tsum_congr fun _ => mul_left_comm _ _ _

end Langlands.Stabilization.Local.Twisted
