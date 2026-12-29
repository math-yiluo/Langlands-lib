import Langlands.Stabilization.Local.WeightedPadic.TraceOrbits
import Langlands.Stabilization.Local.HeightCutoffProof
import Langlands.Stabilization.Local.Weighted.LeviHeightProof
import Langlands.BaseChange.SigmaLiftTransport

/-! # Imaginary translations of virtual traces and normalized inducing families -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open HarishChandraSchwartz HeightChart
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v w

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M N : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  (e : Weighted.HeightImage M.α ≃+ Λ)

namespace TraceOrbitReduction

private def multiply (s : RealTorus Λ) : Module.End ℂ (SchwartzBruhat (rationalPoints M.G)) :=
  let C := heightCoordinates (Weighted.twistedHeight M.α) e 0
  heightMultiply C.linear C.loc C.origin (fun x => phase x s)

private theorem traceAt_apply (τ : TemperedOmega.{u} M) (s : RealTorus Λ)
    (f : SchwartzBruhat (rationalPoints M.G)) : τ.traceAt e s f = τ.trace (multiply e s f) := by
  unfold TemperedOmega.traceAt
  exact imaginaryTrace_eq_heightMultiply _ _ _ _ _ _ _ _ _

theorem traceAt_zero (τ : TemperedOmega.{u} M) : τ.traceAt e 0 = τ.trace := by
  apply LinearMap.ext
  intro f
  rw [traceAt_apply]
  apply congrArg τ.trace
  apply Subtype.ext
  funext g
  let C := heightCoordinates (Weighted.twistedHeight M.α) e 0
  change phase (C.height g) (QuotientAddGroup.mk (0 : E →ₗ[ℝ] ℝ)) * f g = f g
  rw [phase_mk]
  simp

private theorem translate (τ : TemperedOmega.{u} M) (s t : RealTorus Λ) :
    (multiply e s).dualMap (τ.traceAt e t) = τ.traceAt e (t + s) := by
  apply LinearMap.ext
  intro f
  change τ.traceAt e t (multiply e s f) = _
  rw [traceAt_apply, traceAt_apply]
  apply congrArg τ.trace
  apply Subtype.ext
  funext g
  let C := heightCoordinates (Weighted.twistedHeight M.α) e 0
  change phase (C.height g) t * (phase (C.height g) s * f g) = phase (C.height g) (t + s) * f g
  rw [phase_add, mul_assoc]

/-- The transpose of multiplication by the ambient height character preserves the span. -/
def shift (s : RealTorus Λ) : Module.End ℂ (traceSpan.{u} M e) :=
  (multiply e s).dualMap.restrict (p := traceSpan.{u} M e) (q := traceSpan.{u} M e) (by
    intro x hx
    unfold traceSpan at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨τ, t⟩, rfl⟩ := hx
      rw [translate]
      exact (traceVector e τ (t + s)).property
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx)

theorem shift_traceVector (s : RealTorus Λ) (τ : TemperedOmega.{u} M) (t : RealTorus Λ) :
    shift e s (traceVector e τ t) = traceVector e τ (t + s) :=
  Subtype.ext (translate e τ s t)

theorem shift_unique (T : RealTorus Λ → Module.End ℂ (traceSpan.{u} M e))
    (hT : ∀ s τ t, T s (traceVector e τ t) = traceVector e τ (t + s)) : T = shift e := by
  funext s
  apply LinearMap.ext
  rintro ⟨x, hx⟩
  unfold traceSpan at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨τ, t⟩, rfl⟩ := hx
    exact (hT s τ t).trans (shift_traceVector e s τ t).symm
  | zero => exact (map_zero (T s)).trans (map_zero (shift e s)).symm
  | add x y hx hy ihx ihy =>
    change T s (⟨x, hx⟩ + ⟨y, hy⟩) = shift e s (⟨x, hx⟩ + ⟨y, hy⟩)
    rw [map_add, map_add, ihx, ihy]
  | smul c x hx ih =>
    change T s (c • ⟨x, hx⟩) = shift e s (c • ⟨x, hx⟩)
    rw [map_smul, map_smul, ih]

private def factor (s : RealTorus Λ) (x : rationalPoints M.G) : ℂ :=
  phase (e ((Weighted.twistedHeight M.α).height x)) s

private lemma factor_loc (s : RealTorus Λ) : IsLocallyConstant (factor e s) :=
  (Weighted.twistedHeight M.α).loc.comp fun y => phase (e (0 + y)) s

private lemma factor_mul (s : RealTorus Λ) (x y : rationalPoints M.G) :
    factor e s (x * y) = factor e s x * factor e s y := by
  simp only [factor, Weighted.twistedHeight_mul, map_add, phase, AddSubgroup.coe_add,
    Complex.ofReal_add, add_mul, Complex.exp_add]

private lemma factor_neg (s : RealTorus Λ) (x : rationalPoints M.G) :
    factor e (-s) x * factor e s x = 1 := by
  unfold factor
  rw [← phase_add, neg_add_cancel]
  change phase _ (QuotientAddGroup.mk (0 : E →ₗ[ℝ] ℝ)) = 1
  rw [phase_mk]
  simp

variable {B : Type w} [AddCommGroup B] [Module ℝ B] {Γ : AddSubgroup B}
  (Q : SourceLevi M N) (d : Weighted.HeightImage N.α ≃+ Γ) (τ : TemperedOmega.{u} N)
  (pull : RealTorus Λ →+ RealTorus Γ) (hp : DualProjection (projectLinear Q d e) pull)

include hp in
private lemma factor_parabolic (s : RealTorus Λ) (m : rationalPoints N.G)
    (a : Q.L.chart.U) (x : rationalPoints M.G) :
    factor e s (Q.L.chart.i m * a.val * x) =
      phase (d ((Weighted.twistedHeight N.α).height m)) (pull s) * factor e s x := by
  rw [factor_mul, factor_mul, hp]
  have hi : projectLinear Q d e (d ((Weighted.twistedHeight N.α).height m)) =
      e ((Weighted.twistedHeight M.α).height (Q.L.chart.i m)) := by
    simp [projectLinear, Weighted.leviHeightLinear_point]
  rw [hi]
  have ha : factor e s a.val = 1 := by
    simp [factor, Weighted.twistedHeight_radical Q.L a, phase]
  rw [ha, mul_one]
  rfl

private def onSections (hp : DualProjection (projectLinear Q d e) pull)
    (ν ν' : RealTorus Γ) (s : RealTorus Λ) (hν : ν' = ν + pull s) :
    sections Q d τ ν →ₗ[ℂ] sections Q d τ ν' where
  toFun f := ⟨fun x => factor e s x • f.val x, by
    refine ⟨((factor_loc e s).prodMk f.property.1).comp (fun p => p.1 • p.2), ?_⟩
    intro m a x
    dsimp only
    rw [factor_parabolic e Q d pull hp, f.property.2, map_smul, hν]
    simp only [inducingFactor, phase_add, smul_smul]
    congr 1
    ring⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    exact smul_add _ _ _
  map_smul' c f := by
    apply Subtype.ext
    funext x
    exact smul_comm _ _ _

private def sectionsEquiv (hp : DualProjection (projectLinear Q d e) pull)
    (ν : RealTorus Γ) (s : RealTorus Λ) :
    sections Q d τ ν ≃ₗ[ℂ] sections Q d τ (ν + pull s) :=
  LinearEquiv.ofLinearMap (onSections e Q d τ pull hp ν _ s rfl)
    (onSections e Q d τ pull hp _ ν (-s) (by rw [map_neg, add_neg_cancel_right]))
    (by
      apply LinearMap.ext
      intro f
      apply Subtype.ext
      funext x
      change factor e s x • factor e (-s) x • f.val x = f.val x
      rw [smul_smul, mul_comm, factor_neg, one_smul])
    (by
      apply LinearMap.ext
      intro f
      apply Subtype.ext
      funext x
      change factor e (-s) x • factor e s x • f.val x = f.val x
      rw [smul_smul, factor_neg, one_smul])

variable (R : ∀ ν, sections Q d τ 0 ≃ₗ[ℂ] sections Q d τ ν)
  (P : InducedAction Γ (rationalPoints M.G) (sections Q d τ 0))
  (hP : Induces Q d τ R P)

include hp in
private lemma exists_transport (ν : RealTorus Γ) (s : RealTorus Λ) :
    ∃ A : sections Q d τ 0 ≃ₗ[ℂ] sections Q d τ 0, ∀ f x,
      (R (ν + pull s) (A f)).val x = factor e s x • (R ν f).val x := by
  let L := sectionsEquiv e Q d τ pull hp ν s
  refine ⟨((R ν).trans L).trans (R (ν + pull s)).symm, fun f x => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

include hP in
private lemma origin_apply (ν : RealTorus Γ) (f : sections Q d τ 0)
    (x : rationalPoints M.G) :
    (R ν (P.origin ν f)).val ((rationalTwist M.α).right (Q.L.chart.j 1) x) =
      ((M.D.ω x : ℂ) * (Q.L.chart.root 1 : ℂ)) • τ.A ((R ν f).val x) := by
  have h := hP.2 ν 1 f _ 1 x (mul_one _)
  have h0 : (Weighted.twistedHeight N.α).height 1 = 0 := by
    change 0 + (Weighted.twistedHeight N.α).linear 0 = 0
    rw [map_zero, add_zero]
  simpa [h0, phase] using h

private lemma factor_right (s : RealTorus Λ) (x : rationalPoints M.G) :
    factor e s ((rationalTwist M.α).right (Q.L.chart.j 1) x) =
      factor e s Q.L.z * factor e s x := by
  change factor e s (Q.L.chart.j 1 * rationalPoints.map M.α.hom x) = _
  rw [Q.L.origin, map_one, one_mul, factor_mul]
  unfold factor
  rw [Weighted.twistedHeight_auto]

private lemma factor_character (s : RealTorus Λ) (x : rationalPoints M.G) :
    (heightCharacter (heightCoordinates (Weighted.twistedHeight M.α) e 0).linear s x : ℂ) =
      factor e s x := by
  change phase (e ((Weighted.twistedHeight M.α).linear (Additive.ofMul x))) s =
    phase (e (0 + (Weighted.twistedHeight M.α).linear (Additive.ofMul x))) s
  rw [zero_add]

include hp hP in
private lemma action_equiv (ν : RealTorus Γ) (s : RealTorus Λ) :
    let C := heightCoordinates (Weighted.twistedHeight M.α) e 0
    ∃ A : (Langlands.twist (heightCharacter C.linear s) (P.ρ ν)).Equiv (P.ρ (ν + pull s)),
      A.toLinearEquiv.conj (P.origin ν) = factor e s Q.L.z • P.origin (ν + pull s) := by
  intro C
  obtain ⟨A, hA⟩ := exists_transport e Q d τ pull hp R ν s
  have inter (g : rationalPoints M.G) :
      A.toLinearMap.comp (Langlands.twist (heightCharacter C.linear s) (P.ρ ν) g) =
        (P.ρ (ν + pull s) g).comp A.toLinearMap := by
    apply LinearMap.ext
    intro f
    apply (R (ν + pull s)).injective
    apply Subtype.ext
    funext x
    change (R (ν + pull s) (A ((heightCharacter C.linear s g : ℂ) • P.ρ ν g f))).val x =
      (R (ν + pull s) (P.ρ (ν + pull s) g (A f))).val x
    rw [hA, hP.1, hA, factor_mul, map_smul, Submodule.coe_smul_of_tower, Pi.smul_apply, hP.1,
      smul_smul, factor_character]
  refine ⟨Representation.Equiv.mk A inter, ?_⟩
  change A.conj (P.origin ν) = _
  apply LinearMap.ext
  intro f
  obtain ⟨g, rfl⟩ := A.surjective f
  change A (P.origin ν (A.symm (A g))) = factor e s Q.L.z • P.origin (ν + pull s) (A g)
  rw [A.symm_apply_apply]
  apply (R (ν + pull s)).injective
  apply Subtype.ext
  funext x
  obtain ⟨y, rfl⟩ := ((rationalTwist M.α).right_bijective (Q.L.chart.j 1)).2 x
  rw [hA, factor_right, origin_apply Q d τ R P hP, map_smul, Submodule.coe_smul_of_tower,
    Pi.smul_apply, origin_apply Q d τ R P hP, hA, map_smul]
  rw [mul_smul, smul_comm (factor e s y)]

include hp hP in
private lemma action_trace (ν : RealTorus Γ) (s : RealTorus Λ) :
    (multiply e s).dualMap
      (BaseChange.twistedDistribution M.D.dg (P.ρ ν) (P.admissible ν) (P.origin ν)) =
        factor e s Q.L.z • BaseChange.twistedDistribution M.D.dg (P.ρ (ν + pull s))
          (P.admissible (ν + pull s)) (P.origin (ν + pull s)) := by
  let C := heightCoordinates (Weighted.twistedHeight M.α) e 0
  let χ := heightCharacter C.linear s
  have hop : IsOpen (χ.ker : Set (rationalPoints M.G)) :=
    C.loc {x | Units.mk0 (phase x s) (Complex.exp_ne_zero _) = 1}
  have ha := (isAdmissible_twist_iff χ (P.ρ ν) hop).mpr (P.admissible ν)
  obtain ⟨A, hA⟩ := action_equiv e Q d τ pull hp R P hP ν s
  have he := BaseChange.twistedDistribution_eq_of_equivalent M.D.dg ha
    (P.admissible (ν + pull s)) A (P.origin ν)
  rw [hA, BaseChange.twistedDistribution_smul, BaseChange.twistedDistribution_twist_eq_comp
    M.D.dg _ (P.admissible ν) _ χ hop ha] at he
  rw [he]
  have hm : multiply e s = BaseChange.characterMultiplyTest χ hop := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext g
    change phase (C.origin + C.linear (Additive.ofMul g)) s * f g =
      phase (C.linear (Additive.ofMul g)) s * f g
    have hz : C.origin = 0 := by
      change 0 + e 0 = 0
      rw [map_zero, add_zero]
    rw [hz, zero_add]
  rw [hm]
  rfl

/-- The compensating monomial of a rational orbit gives translation by the dual projection. -/
theorem shift_induce (O : InducedOrbit.{v,0,0} Λ (traceSpan.{u} M e)) (S : OrbitSource e O)
    (ν : RealTorus O.lattice) (s : RealTorus Λ) :
    shift e s (O.induce ν) = O.induce (ν + O.pull s) := by
  have hdual : DualProjection (projectLinear S.Q S.d e) O.pull := by
    rw [← S.projection]
    exact O.dual
  apply Subtype.ext
  change (multiply e s).dualMap (O.induce ν).val = _
  rw [S.formula, S.formula, map_smul, map_sum, phase_add, O.dual, S.offset, mul_smul]
  apply congrArg (fun D : Distribution (rationalPoints M.G) => phase S.y ν • D)
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨R, _, hP⟩ := S.induces i
  rw [map_smul, action_trace e S.Q S.d (S.τ i) O.pull hdual R (S.action i) hP]
  exact smul_comm _ _ _

end TraceOrbitReduction
end Langlands.Stabilization.Local.WeightedPadic
