import Langlands.Stabilization.Local.WeightedPadic.TraceDescent
import Langlands.Stabilization.Local.WeightedPadic.VirtualWeightedReduction
import Langlands.Stabilization.Local.WeightedPadic.VirtualWeightedLevel
import Langlands.Representation.Unitary.AdmissibleSemisimplicityProof
import Langlands.Representation.Smooth.FiniteLengthGrothendieckTwist

/-! # Intertwiners on the twisted induction and descent of weighted traces -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open HarishChandraSchwartz HeightChart
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v r

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} (L : SourceLevi X M)
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  (e : Weighted.HeightImage M.α ≃+ Λ)

namespace TemperedOmega

theorem atParameter_admissible (τ : TemperedOmega.{u} M) (s : RealTorus Λ) :
    IsAdmissible (τ.atParameter e s) := by
  let D := heightCoordinates (Weighted.twistedHeight M.α) e 0
  exact (isAdmissible_twist_iff (heightCharacter D.linear s) τ.π.representation
    (D.loc {x | Units.mk0 (phase x s) (Complex.exp_ne_zero _) = 1})).mpr τ.admissible

theorem atParameter_trace (τ : TemperedOmega.{u} M) (s : RealTorus Λ) :
    τ.traceAt e s = BaseChange.twistedDistribution M.D.dg (τ.atParameter e s)
      (τ.atParameter_admissible e s) τ.A.toLinearMap := by
  let D := heightCoordinates (Weighted.twistedHeight M.α) e 0
  have h : phase D.origin s = 1 := by
    have hd : D.origin = 0 := by
      change 0 + e 0 = 0
      rw [map_zero, add_zero]
    simp [hd, phase]
  change BaseChange.twistedDistribution _ (τ.atParameter e s) (τ.atParameter_admissible e s)
    (phase D.origin s • τ.A.toLinearMap) = _
  rw [h, one_smul]

theorem atParameter_semisimple (τ : TemperedOmega.{u} M) (s : RealTorus Λ) :
    IsSemisimpleModule (MonoidAlgebra ℂ (rationalPoints M.G)) (τ.atParameter e s).asModule := by
  have hc : ∀ K : OpenSubgroup (rationalPoints M.G), ∃ H : OpenSubgroup (rationalPoints M.G),
      IsCompact (H : Set (rationalPoints M.G)) ∧ H ≤ K := by
    intro K
    obtain ⟨H, hHK, hH, -⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance _ ∅ K
    exact ⟨H, hH, hHK⟩
  have := admissibleUnitarySemisimplicity _ hc _ τ.π.representation τ.admissible
    ⟨τ.unitary.choose⟩
  apply (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp
  exact (twistSubrepresentationOrderIso _ τ.π.representation).complementedLattice

theorem atParameter_noetherian (τ : TemperedOmega.{u} M) (s : RealTorus Λ) :
    IsNoetherian (MonoidAlgebra ℂ (rationalPoints M.G)) (τ.atParameter e s).asModule :=
  (isFiniteLength_iff_isNoetherian_isArtinian.mp
    ((finiteLength_twist_iff _ τ.π.representation).mpr τ.length)).1

end TemperedOmega

section InducedMap
variable {τ σ : TemperedOmega.{u} M} {s t : RealTorus Λ}

private theorem norm_covariance (v : sections L e τ s) (m : rationalPoints M.G)
    (a : L.L.chart.U) (x : rationalPoints X.G) :
    v.val (L.L.chart.i m * a.val * x) =
      ((L.L.chart.root m : ℂ) / (L.L.chart.root 1 : ℂ)) • τ.atParameter e s m (v.val x) := by
  rw [v.property.2 m a x, inducingFactor, mul_smul]
  have he : (Weighted.twistedHeight M.α).height m =
      (Weighted.twistedHeight M.α).linear (Additive.ofMul m) := zero_add _
  rw [he]
  rfl

/-- Apply a map intertwining the two imaginary twists to section values and
return to the chosen compact models. -/
def sectionMap (R : sections L e τ 0 ≃ₗ[ℂ] sections L e τ s)
    (S : sections L e σ 0 ≃ₗ[ℂ] sections L e σ t)
    (f : (τ.atParameter e s).IntertwiningMap (σ.atParameter e t)) :
    sections L e τ 0 →ₗ[ℂ] sections L e σ 0 :=
  S.symm.toLinearMap ∘ₗ ({
    toFun := fun v => ⟨f ∘ v.val, v.property.1.comp f, by
      intro m a x
      simp only [Function.comp_apply, norm_covariance L e v m a x, map_smul, f.isIntertwining]
      rw [inducingFactor, mul_smul]
      have he : (Weighted.twistedHeight M.α).height m =
          (Weighted.twistedHeight M.α).linear (Additive.ofMul m) := zero_add _
      rw [he]
      rfl⟩
    map_add' := by intro v w; exact Subtype.ext (funext fun x => map_add f (v.val x) (w.val x))
    map_smul' := by intro z v; exact Subtype.ext (funext fun x => map_smul f z (v.val x))
  } : sections L e τ s →ₗ[ℂ] sections L e σ t) ∘ₗ R.toLinearMap

theorem sectionMap_eval (R : sections L e τ 0 ≃ₗ[ℂ] sections L e τ s)
    (S : sections L e σ 0 ≃ₗ[ℂ] sections L e σ t)
    (f : (τ.atParameter e s).IntertwiningMap (σ.atParameter e t)) (v : sections L e τ 0) x :
    (S (sectionMap L e R S f v)).val x = f ((R v).val x) := by
  unfold sectionMap
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

variable {R : ∀ s, sections L e τ 0 ≃ₗ[ℂ] sections L e τ s}
  {S : ∀ t, sections L e σ 0 ≃ₗ[ℂ] sections L e σ t}
  {P : InducedAction Λ (rationalPoints X.G) (sections L e τ 0)}
  {Q : InducedAction Λ (rationalPoints X.G) (sections L e σ 0)}
  (hP : Induces L e τ R P) (hQ : Induces L e σ S Q)

include hP hQ in
theorem sectionMap_intertwines (s t : RealTorus Λ)
    (f : (τ.atParameter e s).IntertwiningMap (σ.atParameter e t)) g v :
    sectionMap L e (R s) (S t) f (P.ρ s g v) = Q.ρ t g (sectionMap L e (R s) (S t) f v) := by
  apply (S t).injective
  apply Subtype.ext
  funext x
  rw [sectionMap_eval, hP.1, hQ.1, sectionMap_eval]

end InducedMap

section Insertion
variable (τ : TemperedOmega.{u} M) (s : RealTorus Λ)
  (R : sections L e τ 0 ≃ₗ[ℂ] sections L e τ s)

private def originArg (x : rationalPoints X.G) :=
  ((rationalTwist X.α).rightChart (L.L.chart.j 1)).symm x

private def originScalar (x : rationalPoints X.G) : ℂ :=
  (X.D.ω (originArg L x) : ℂ) * (L.L.chart.root 1 : ℂ)

/-- Extension to arbitrary inserted maps. Only on images known to be sections
will this be evaluated. There the linear retraction acts by the identity. -/
private def originInsertion : Module.End ℂ τ.π →ₗ[ℂ] Module.End ℂ (sections L e τ 0) :=
  let r := R.symm.toLinearMap ∘ₗ (sections L e τ s).subtype.leftInverse
  let a : Module.End ℂ τ.π →ₗ[ℂ] sections L e τ 0 →ₗ[ℂ] (rationalPoints X.G → τ.π) := {
    toFun := fun T => {
      toFun := fun v x => originScalar L x • T ((R v).val (originArg L x))
      map_add' := by intro v w; funext x; simp [smul_add]
      map_smul' := by intro z v; funext x; simp [smul_comm (originScalar L x) z] }
    map_add' := by intro T U; apply LinearMap.ext; intro v; funext x; simp [smul_add]
    map_smul' := by
      intro z T; apply LinearMap.ext; intro v; funext x; simp [smul_comm (originScalar L x) z] }
  { toFun := fun T => r.comp (a T)
    map_add' := by intro T U; rw [map_add, LinearMap.comp_add]
    map_smul' := by intro z T; rw [map_smul, LinearMap.comp_smul]; rfl }

private theorem originInsertion_eq (T : Module.End ℂ τ.π) (B : Module.End ℂ (sections L e τ 0))
    (h : ∀ v x, (R (B v)).val x = originScalar L x • T ((R v).val (originArg L x))) :
    originInsertion L e τ s R T = B := by
  apply LinearMap.ext
  intro v
  change R.symm ((sections L e τ s).subtype.leftInverse
    (fun x => originScalar L x • T ((R v).val (originArg L x)))) = B v
  rw [← funext (h v)]
  exact (congrArg R.symm (LinearMap.leftInverse_apply_of_inj
    (sections L e τ s).ker_subtype (R (B v)))).trans (R.symm_apply_apply _)

section Evaluation
variable {τ} {R₀ : ∀ s, sections L e τ 0 ≃ₗ[ℂ] sections L e τ s}
  {P : InducedAction Λ (rationalPoints X.G) (sections L e τ 0)} (hP : Induces L e τ R₀ P)

include hP in
private theorem origin_eval (v : sections L e τ 0) (x : rationalPoints X.G) :
    (R₀ s (P.origin s v)).val x = originScalar L x • τ.A ((R₀ s v).val (originArg L x)) := by
  have hx : x * 1 = (rationalTwist X.α).right (L.L.chart.j 1) (originArg L x) :=
    (mul_one x).trans (((rationalTwist X.α).rightChart (L.L.chart.j 1)).apply_symm_apply x).symm
  have h0 : (Weighted.twistedHeight M.α).height 1 = 0 := by
    change 0 + (Weighted.twistedHeight M.α).linear 0 = 0
    rw [map_zero, zero_add]
  have hphase : phase (0 : Λ) s = 1 := by simp [phase]
  simpa only [originScalar, h0, map_zero, hphase, mul_one, map_one, Module.End.one_apply]
    using hP.2 s 1 v x 1 (originArg L x) hx

end Evaluation

variable (P : InducedAction Λ (rationalPoints X.G) (sections L e τ 0))
  (W : Module.End ℂ (sections L e τ 0))

/-- Linear insertion into the twisted action before taking the weighted trace. -/
private def weightedInsertion : Module.End ℂ τ.π →ₗ[ℂ] Distribution (rationalPoints X.G) :=
  (traceInsertion X.D.dg (P.ρ s) (P.admissible s)).comp ({
    toFun := fun T => (originInsertion L e τ s R T).comp W
    map_add' := by intro T U; rw [map_add, LinearMap.add_comp]
    map_smul' := by intro z T; rw [map_smul, LinearMap.smul_comp]; rfl } :
      Module.End ℂ τ.π →ₗ[ℂ] Module.End ℂ (sections L e τ 0))

end Insertion

section Cyclic
variable {τ σ : TemperedOmega.{u} M}
  {R : ∀ s, sections L e τ 0 ≃ₗ[ℂ] sections L e τ s}
  {S : ∀ t, sections L e σ 0 ≃ₗ[ℂ] sections L e σ t}
  {P : InducedAction Λ (rationalPoints X.G) (sections L e τ 0)}
  {Q : InducedAction Λ (rationalPoints X.G) (sections L e σ 0)}
  (hP : Induces L e τ R P) (hQ : Induces L e σ S Q)

include hP in
private theorem weightedInsertion_actual (s : RealTorus Λ)
    (W : RealTorus Λ → Module.End ℂ (sections L e τ 0)) :
    weightedInsertion L e τ s (R s) P (W s) τ.A.toLinearMap = P.weightedCharacter X.D.dg W s := by
  have h := originInsertion_eq L e τ s (R s) τ.A.toLinearMap (P.origin s)
    (origin_eval L e s hP)
  change BaseChange.twistedDistribution X.D.dg (P.ρ s) (P.admissible s)
    ((originInsertion L e τ s (R s) τ.A.toLinearMap).comp (W s)) = _
  rw [h]
  rfl

include hP hQ in
private theorem weightedInsertion_cyclic (s t : RealTorus Λ)
    (W : Module.End ℂ (sections L e τ 0)) (W' : Module.End ℂ (sections L e σ 0))
    (f : (σ.atParameter e t).IntertwiningMap (τ.atParameter e s))
    (d : (τ.atParameter e s).IntertwiningMap (σ.atParameter e t))
    (hw : ∀ v, W (sectionMap L e (S t) (R s) f v) = sectionMap L e (S t) (R s) f (W' v)) :
    weightedInsertion L e τ s (R s) P W (f.toLinearMap ∘ₗ d.toLinearMap ∘ₗ τ.A.toLinearMap) =
      weightedInsertion L e σ t (S t) Q W' (d.toLinearMap ∘ₗ τ.A.toLinearMap ∘ₗ f.toLinearMap) := by
  let F₁ := sectionMap L e (S t) (R s) f
  let D₁ := sectionMap L e (R s) (S t) d
  let U : (Q.ρ t).IntertwiningMap (P.ρ s) :=
    F₁.intertwiningMap_of_isIntertwiningMap _ _ (sectionMap_intertwines L e hQ hP t s f)
  have h₁ := originInsertion_eq L e τ s (R s)
    (f.toLinearMap ∘ₗ d.toLinearMap ∘ₗ τ.A.toLinearMap) (F₁ ∘ₗ D₁ ∘ₗ P.origin s) (by
      intro v x
      simp only [LinearMap.comp_apply, F₁, D₁, sectionMap_eval, origin_eval L e s hP,
        map_smul]
      rfl)
  have h₂ := originInsertion_eq L e σ t (S t)
    (d.toLinearMap ∘ₗ τ.A.toLinearMap ∘ₗ f.toLinearMap) (D₁ ∘ₗ P.origin s ∘ₗ F₁) (by
      intro v x
      simp only [LinearMap.comp_apply, F₁, D₁, sectionMap_eval, origin_eval L e s hP,
        map_smul]
      rfl)
  change BaseChange.twistedDistribution X.D.dg (P.ρ s) (P.admissible s)
    ((originInsertion L e τ s (R s) _).comp W) =
      BaseChange.twistedDistribution X.D.dg (Q.ρ t) (Q.admissible t)
        ((originInsertion L e σ t (S t) _).comp W')
  rw [h₁, h₂]
  apply LinearMap.ext
  intro g
  let I := Character.finiteRankIntegratedAction X.D.dg (Q.ρ t) (Q.admissible t) g
  let D := D₁ ∘ₗ P.origin s ∘ₗ W
  rw [BaseChange.twistedDistribution_apply, BaseChange.twistedDistribution_apply]
  refine Eq.trans ?_ ((FiniteRankEnd.trace_comp_of_hasNoetherianRange
    (I.val.comp D) (I.property.comp_right D) F₁).trans ?_)
  · apply congrArg FiniteRankEnd.trace
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    exact (Hecke.integratedAction_intertwiner X.D.dg (Q.admissible t).1
      (P.admissible s).1 U g (D v)).symm
  · apply congrArg FiniteRankEnd.trace
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    exact congrArg (fun y => I.val (D₁ (P.origin s y))) (hw v)

end Cyclic

/-- The generating vectors determine a linear map on the whole trace span. -/
theorem traceSpan_ext {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    {w w' : traceSpan.{u} M e →ₗ[ℂ] Y}
    (h : ∀ τ s, w (traceVector e τ s) = w' (traceVector e τ s)) : w = w' := by
  apply LinearMap.ext
  rintro ⟨x, hx⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨τ, s⟩, rfl⟩ := hx
    exact h τ s
  | zero => exact (map_zero w).trans (map_zero w').symm
  | add x y hx hy h₁ h₂ =>
    change w (⟨x, hx⟩ + ⟨y, hy⟩) = w' (⟨x, hx⟩ + ⟨y, hy⟩)
    rw [map_add, map_add, h₁, h₂]
  | smul c x hx h₁ =>
    change w (c • (⟨x, hx⟩ : traceSpan M e)) = w' (c • (⟨x, hx⟩ : traceSpan M e))
    rw [map_smul, map_smul, h₁]

/-- Descent to all virtual traces follows from compatibility of the weight
with maps between the ordinary inducing representations at their twists. -/
theorem weighted_extension_of_naturality {L : SourceLevi X M}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a)
    (J : RationalFamily.{u} X M Λ) (hJ : C.IsWeightedFamily J)
    (hnat : ∀ (τ σ : TemperedOmega.{u} M) R₀ S W W',
      SameRestriction C.baseChart e τ R₀ → SameRestriction C.baseChart e σ S →
      C.IsWeight τ W → C.IsWeight σ W' → ∀ (s t : RealTorus Λ)
        (f : (σ.atParameter e t).IntertwiningMap (τ.atParameter e s)) v,
        W s (sectionMap C.baseChart e (S t) (R₀ s) f v) =
          sectionMap C.baseChart e (S t) (R₀ s) f (W' t v)) :
    ∃! w : traceSpan.{u} M e →ₗ[ℂ] Distribution (rationalPoints X.G),
      ∀ τ s, w (traceVector e τ s) = J τ s := by
  choose R₀ P W hr hp hw he using hJ
  let I := TemperedOmega.{u} M × RealTorus Λ
  let π (i : I) := i.1.atParameter e i.2
  let A (i : I) := i.1.A.toLinearMap
  let U (i : I) := weightedInsertion C.baseChart e i.1 i.2 (R₀ i.1 i.2) (P i.1) (W i.1 i.2)
  obtain ⟨w, hw'⟩ := extend_cyclic_insertion M.D.dg π
    (fun i => i.1.atParameter_admissible e i.2)
    (fun i => i.1.atParameter_noetherian e i.2)
    (fun i => i.1.atParameter_semisimple e i.2) A U (by
      intro i j f d
      exact weightedInsertion_cyclic C.baseChart e (hp i.1) (hp j.1) i.2 j.2
        (W i.1 i.2) (W j.1 j.2) f d
        (hnat _ _ _ _ _ _ (hr i.1) (hr j.1) (hw i.1) (hw j.1) i.2 j.2 f))
  have hval (τ : TemperedOmega.{u} M) (s : RealTorus Λ) : w (τ.traceAt e s) = J τ s := by
    rw [τ.atParameter_trace, he τ]
    exact (hw' (τ, s)).trans (weightedInsertion_actual C.baseChart e (hp τ) s (W τ))
  refine ⟨w.domRestrict (traceSpan M e), hval, fun w' h' => ?_⟩
  exact traceSpan_ext e fun τ s => (h' τ s).trans (hval τ s).symm

end Langlands.Stabilization.Local.WeightedPadic
