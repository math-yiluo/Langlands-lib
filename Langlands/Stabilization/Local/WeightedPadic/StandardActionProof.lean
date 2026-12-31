import Langlands.Stabilization.Local.WeightedPadic.StandardActionReduction
import Langlands.Stabilization.Local.WeightedPadic.TwistedInductionProof
import Langlands.Stabilization.Local.WeightedPadic.IntegratedPolynomialProof
import Langlands.Stabilization.Local.WeightedPadic.IntegralComparison
import Langlands.Representation.Hecke.ActionProjection
import Langlands.Stabilization.Local.HeightCutoffProof
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Intertwining the integrated twisted action on a common fixed space -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral QuotientIntegration
open HarmonicAnalysis Langlands.AlgebraicGeometry.PointTopology
open scoped Endoscopy.SimultaneousTransfer.PointInstances ComplexTwist
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v r

namespace StandardAction

private theorem presentation {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (dg : Measure G) [dg.IsHaarMeasure] (f : SchwartzBruhat G) (b : G → V)
    (hb : IsLocallyConstant b) :
    ∃ c : G →₀ ℂ, ∀ {W : Type u} [AddCommGroup W] [Module ℂ W] (L : V →ₗ[ℂ] W)
      (g : SimpleFunc G W), (∀ d, g d = f d • L (b d)) →
      AlgebraicIntegral.integral dg g = ∑ d ∈ c.support, c d • L (b d) := by
  let a := fun d => f d • b d
  have ha : IsLocallyConstant a := f.locallyConstant.comp₂ hb (· • ·)
  have hs : HasCompactSupport a := f.hasCompactSupport.smul_right
  let g₀ := compactlySupportedSimpleFunc a ha hs
  have h : AlgebraicIntegral.integral dg g₀ ∈ Submodule.span ℂ (Set.range b) := by
    refine Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ ?_
    obtain ⟨d,rfl⟩ := SimpleFunc.mem_range.mp hy
    exact Submodule.smul_mem _ (f d) (Submodule.subset_span (Set.mem_range_self d))
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  refine ⟨c, ?_⟩
  intro W _ _ L g hg
  have he : g = g₀.map L := by
    ext d
    change g d = L (f d • b d)
    rw [hg, map_smul]
  rw [he, AlgebraicIntegral.integral_linearMap g₀
    (compactlySupportedSimpleFunc_finMeasSupp dg a ha hs), ← hc]
  simp only [Finsupp.sum, map_sum, map_smul]

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {P Q : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ}
  {τ : TemperedOmega.{u} M} {N : OpenSubgroup (rationalPoints X.G)}
  {H K : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K]
  {i : H →ₗ[ℂ] sections P e τ 0} {j : K →ₗ[ℂ] sections Q e τ 0}
  {I : ∀ s, sections P e τ 0 ≃ₗ[ℂ] sections P e τ s}
  {I' : ∀ s, sections Q e τ 0 ≃ₗ[ℂ] sections Q e τ s}
  {U : InducedAction Λ (rationalPoints X.G) (sections P e τ 0)}
  {U' : InducedAction Λ (rationalPoints X.G) (sections Q e τ 0)}

local notation "G₀" => rationalPoints X.G
local notation "M₀" => rationalPoints M.G

private theorem omega_lc (X : SourceSpace F) : IsLocallyConstant fun x => (X.D.ω x : ℂ) := by
  let : NonarchimedeanGroup (rationalPoints X.G) := by
    constructor
    intro W hW
    obtain ⟨K, _, hK⟩ :=
      ((Langlands.Topology.LocallyProfiniteProof.vanDantzig (rationalPoints X.G)).mp
        Langlands.Topology.isLocallyProfinite_of_mathlib).2 W hW
    exact ⟨K,hK⟩
  apply RankinSelberg.isLocallyConstant_of_continuous_complex_character
  apply Units.continuous_iff.mpr
  refine ⟨X.D.continuous, ?_⟩
  simpa only [Function.comp_def, map_inv] using X.D.continuous.comp continuous_inv

private theorem extK (hp : StandardIntegral.Factors P) {s : RealTorus Λ}
    {f g : sections P e τ s} (h : ∀ k : P.L.chart.K, f.val k.val = g.val k.val) : f = g := by
  apply Subtype.ext
  funext x
  obtain ⟨m,u,k,rfl⟩ := hp x
  rw [f.property.2, g.property.2, h]

private theorem fixed_iff (hp : StandardIntegral.Factors P) (hn : N.toSubgroup ≤ P.L.chart.K)
    (hi : FixedBlock P e τ N i) (hI : SameRestriction P e τ I) (hU : Induces P e τ I U)
    (s : RealTorus Λ) (f : sections P e τ 0) :
    f ∈ LinearMap.range i ↔ f ∈ fixedVectors (U.ρ s) N.toSubgroup := by
  rw [hi.2]
  have action (k : P.L.chart.K) (n : N) : (U.ρ s n.val f).val k.val = f.val (k.val * n.val) := by
    rw [← hI s _ _ k.property, hU.1, hI s _ _ (P.L.chart.K.mul_mem k.property (hn n.property))]
  constructor
  · intro hf n
    apply extK hp
    intro k
    exact (action k n).trans (hf _ n)
  · intro hf x n
    obtain ⟨m,u,k,rfl⟩ := hp x
    have hh : U.ρ s n.val f = f := hf n
    rw [mul_assoc, f.property.2, f.property.2, ← action k n, hh]

private def orbit (U : InducedAction Λ G₀ (sections P e τ 0))
    (i : H →ₗ[ℂ] sections P e τ 0) (d : G₀) (s : RealTorus Λ) (v : H) :=
  U.ρ s d (U.origin s (i v))

variable [CharZero F]

private theorem orbit_lc (hp : StandardIntegral.Factors P) (hn : N.toSubgroup ≤ P.L.chart.K)
    (hi : FixedBlock P e τ N i) (hI : SameRestriction P e τ I) (hU : Induces P e τ I U)
    (hX : AdmissibleCharacter X) (hΛ : FullLattice Λ) : IsLocallyConstant (orbit U i) := by
  have hcov := ((twistedInduction.{u,v,0} P e τ hX hΛ).2 I hI).2 U hU |>.2.1
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro d
  let a := rationalPoints.mapEquiv X.α
  let b := fun y => a.symm (d⁻¹ * y)
  have hb : Tendsto b (𝓝 d) (𝓝 1) := by
    have hc : Continuous b := (continuous_rationalPointMap F X.α.inv.hom.hom).comp
      (continuous_const.mul continuous_id)
    simpa [b] using hc.tendsto d
  filter_upwards [hb (N.isOpen.mem_nhds N.one_mem),
    hb.eventually ((IsLocallyConstant.iff_eventually_eq _).mp (omega_lc X) 1)] with y hy he
  have he' : (X.D.ω (b y) : ℂ) = 1 := he.trans (by simp)
  have hd : y = d * a (b y) := by simp [b]
  funext s v
  have hfix : U.ρ s (b y) (i v) = i v :=
    (fixed_iff hp hn hi hI hU s (i v)).mp (LinearMap.mem_range_self _ v) ⟨b y,hy⟩
  change U.ρ s y (U.origin s (i v)) = _
  rw [hd, map_mul, Module.End.mul_apply, hcov, he', one_smul, hfix]
  rfl

private def Presents (U : InducedAction Λ G₀ (sections P e τ 0))
    (i : H →ₗ[ℂ] sections P e τ 0) (f : SchwartzBruhat G₀) (c : G₀ →₀ ℂ) : Prop :=
  ∀ s v, (U.integrated X.D.dg s f).val (i v) = ∑ d ∈ c.support, c d • orbit U i d s v

private theorem common_sum (hp : StandardIntegral.Factors P) (hq : StandardIntegral.Factors Q)
    (hn : N.toSubgroup ≤ P.L.chart.K) (hn' : N.toSubgroup ≤ Q.L.chart.K)
    (hi : FixedBlock P e τ N i) (hj : FixedBlock Q e τ N j)
    (hI : SameRestriction P e τ I) (hU : Induces P e τ I U)
    (hI' : SameRestriction Q e τ I') (hU' : Induces Q e τ I' U')
    (hX : AdmissibleCharacter X) (hΛ : FullLattice Λ) (f : SchwartzBruhat G₀) :
    ∃ c, Presents U i f c ∧ Presents U' j f c := by
  let b := fun d => (orbit U i d, orbit U' j d)
  have hb : IsLocallyConstant b := (orbit_lc hp hn hi hI hU hX hΛ).comp₂
    (orbit_lc hq hn' hj hI' hU' hX hΛ) Prod.mk
  obtain ⟨c,hc⟩ := presentation.{u} X.D.dg f b hb
  refine ⟨c, ?_, ?_⟩
  · intro s v
    exact hc { toFun := fun z => z.1 s v, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      (Hecke.actionIntegrand (U.ρ s) (U.admissible s).1 f (U.origin s (i v))) (fun _ => rfl)
  · intro s v
    exact hc { toFun := fun z => z.2 s v, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      (Hecke.actionIntegrand (U'.ρ s) (U'.admissible s).1 f (U'.origin s (j v))) (fun _ => rfl)

private def averaged (hN : IsCompact (N : Set G₀)) (f : SchwartzBruhat G₀) : SchwartzBruhat G₀ :=
  Hecke.TestFunction.convolution X.D.dg (Hecke.HeckeAlgebra.normalizedIndicator X.D.dg N hN) f

set_option maxHeartbeats 800000 in
omit [CharZero F] in
private theorem average_apply (U : InducedAction Λ G₀ (sections P e τ 0)) (s : RealTorus Λ)
    (hN : IsCompact (N : Set G₀)) (f : SchwartzBruhat G₀) (v : sections P e τ 0) :
    (U.integrated X.D.dg s (averaged hN f)).val v =
      Hecke.heckeAction X.D.dg (U.ρ s) (U.admissible s).1
        (Hecke.HeckeAlgebra.normalizedIndicator X.D.dg N hN) ((U.integrated X.D.dg s f).val v) :=
  Hecke.integratedAction_convolution X.D.dg (U.ρ s) (U.admissible s).1
    (Hecke.HeckeAlgebra.normalizedIndicator X.D.dg N hN) f (U.origin s v)

private structure Poly (Λ : AddSubgroup E) (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] where
  exps : Finset Λ
  coeff : Λ → H →L[ℂ] H

private def Poly.eval (p : Poly Λ H) (z : Λ → ℂ) : H →L[ℂ] H :=
  ∑ y ∈ p.exps, z y • p.coeff y

private def Models (U : InducedAction Λ G₀ (sections P e τ 0))
    (i : H →ₗ[ℂ] sections P e τ 0) (c : G₀ →₀ ℂ) (p : Poly Λ H) : Prop :=
  ∀ s v, i (p.eval (fun x => phase x s) v) = ∑ d ∈ c.support, c d • orbit U i d s v

set_option maxHeartbeats 600000 in
private theorem polynomial [FiniteDimensional ℂ H]
    (hp : StandardIntegral.Factors P) (hn : N.toSubgroup ≤ P.L.chart.K) (hi : FixedBlock P e τ N i)
    (hI : SameRestriction P e τ I) (hU : Induces P e τ I U)
    (hX : AdmissibleCharacter X) (hΛ : FullLattice Λ) {f : SchwartzBruhat G₀}
    (hN : IsCompact (N : Set G₀)) {c : G₀ →₀ ℂ} (hc : Presents U i (averaged hN f) c)
    {s : RealTorus Λ} {T : sections P e τ 0 →ₗ[ℂ] H}
    (hT : (U.integrated X.D.dg s f).val = i.comp T) :
    ∃ p, Models U i c p ∧ ∀ v, p.eval (fun x => phase x s) v = T (i v) := by
  have hpol : U.CompactPolynomial := ((twistedInduction.{u,v,0} P e τ hX hΛ).2 I hI).2 U hU |>.2.2.2.1
  let g := averaged hN f
  obtain ⟨S,hS⟩ := PolynomialIntegration.polynomial U X.D.dg hpol _ g.hasCompactSupport
  obtain ⟨B,hB⟩ := hS g (subset_tsupport g)
  let p : Poly Λ H := ⟨S, fun y => (i.leftInverse.comp ((B y).val.comp i)).toContinuousLinearMap⟩
  have hker := LinearMap.ker_eq_bot.mpr hi.1
  have he (t) (v) : p.eval (fun x => phase x t) v = i.leftInverse ((U.integrated X.D.dg t g).val (i v)) := by
    rw [hB]
    simp only [Poly.eval, p, sum_apply, smul_apply,
      LinearMap.coe_toContinuousLinearMap', Submodule.coe_sum, Submodule.coe_smul_of_tower,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sum, map_smul]
  refine ⟨p, ?_, ?_⟩
  · intro t v
    rw [he, ← hc]
    have hm : (U.integrated X.D.dg t g).val (i v) ∈ LinearMap.range i := by
      apply (fixed_iff hp hn hi hI hU t _).mpr
      rw [average_apply]
      exact Hecke.heckeAction_normalizedIndicator_mem _ _ _ _ _ _
    obtain ⟨x,hx⟩ := hm
    change i (i.leftInverse ((U.integrated X.D.dg t g).val (i v))) = (U.integrated X.D.dg t g).val (i v)
    rw [← hx, LinearMap.leftInverse_apply_of_inj hker]
  · intro v
    rw [he, average_apply, hT, LinearMap.comp_apply,
      Hecke.heckeAction_normalizedIndicator_of_fixed _ _ _ _ _
        ((fixed_iff hp hn hi hI hU s _).mp (LinearMap.mem_range_self _ _)),
      LinearMap.leftInverse_apply_of_inj hker]

private theorem extend_phase (hΛ : FullLattice Λ) (z : ComplexTwist Λ) :
    ∃ L : (RealTorus Λ → ℂ) →ₗ[ℂ] ℂ, ∀ x : Λ, L (phase x) = twistValues z x := by
  let χ : Λ → (Multiplicative (RealTorus Λ) →* ℂ) := fun y =>
    { toFun := fun s => phase y s.toAdd
      map_one' := by
        change phase y (QuotientAddGroup.mk (0 : E →ₗ[ℝ] ℝ)) = 1
        rw [phase_mk]
        simp
      map_mul' := fun s t => phase_add y s.toAdd t.toAdd }
  have hi : Function.Injective χ := by
    intro x y h
    by_contra hne
    obtain ⟨σ, ⟨hσ, hprob⟩, _⟩ := (spectralMeasure Λ hΛ).2.2.1
    have he : phase (x - y) = phase (y - y) := by
      funext s
      rw [← phase_sub_height, ← phase_sub_height]
      exact congrArg (phase (-y) s * ·) (DFunLike.congr_fun h (Multiplicative.ofAdd s))
    have hz := congrArg (fun f : RealTorus Λ → ℂ => ∫ t, f t ∂σ) he
    simp only [integral_phase hΛ, sub_eq_zero, ite_eq_right hne, ite_true, zero_ne_one] at hz
  have hind : LinearIndependent ℂ (phase (Λ := Λ)) :=
    (linearIndependent_monoidHom (Multiplicative (RealTorus Λ)) ℂ).comp χ hi
  refine ⟨(Finsupp.linearCombination ℂ (twistValues z)).comp
    (Finsupp.linearCombination ℂ phase).leftInverse, fun x => ?_⟩
  have hx : Finsupp.linearCombination ℂ phase (Finsupp.single x 1) = phase x := by simp
  rw [LinearMap.comp_apply, ← hx, LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr hind.finsuppLinearCombination_injective)]
  simp

private theorem extend_identity {V α β : Type*} [AddCommGroup V] [Module ℂ V]
    (hΛ : FullLattice Λ) (z : ComplexTwist Λ) (S : Finset α) (T : Finset β)
    (x : α → Λ) (y : β → Λ) (a : α → V) (b : β → V)
    (h : ∀ s, ∑ i ∈ S, phase (x i) s • a i = ∑ j ∈ T, phase (y j) s • b j) :
    ∑ i ∈ S, twistValues z (x i) • a i = ∑ j ∈ T, twistValues z (y j) • b j := by
  obtain ⟨L,hL⟩ := extend_phase hΛ z
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  have he : ∑ i ∈ S, φ (a i) • phase (x i) = ∑ j ∈ T, φ (b j) • phase (y j) := by
    funext s
    simpa only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, smul_eq_mul, mul_comm] using
      congrArg φ (h s)
  rw [map_sub, sub_eq_zero]
  simpa only [map_sum, map_smul, hL, smul_eq_mul, mul_comm] using congrArg L he

private def exponent (e : Weighted.HeightImage M.α ≃+ Λ) (m : M₀) :=
  e ((Weighted.twistedHeight M.α).height m)

private def powerAt (e : Weighted.HeightImage M.α ≃+ Λ) (hp : StandardIntegral.Factors P)
    (x : G₀) := exponent e (hp x).choose

omit [CharZero F] in
private theorem eval_at (hp : StandardIntegral.Factors P) (hI : SameRestriction P e τ I)
    (s : RealTorus Λ) (v : sections P e τ 0) (x : G₀) :
    (I s v).val x = phase (powerAt e hp x) s • v.val x := by
  let b := (hp x).choose
  obtain ⟨u,k,hx⟩ := (hp x).choose_spec
  change _ = phase (exponent e b) s • _
  change x = P.L.chart.i b * u.val * k.val at hx
  have h0 : phase (exponent e b) 0 = 1 := by
    change phase _ (QuotientAddGroup.mk (0 : E →ₗ[ℝ] ℝ)) = 1
    rw [phase_mk]
    simp
  rw [hx, (I s v).property.2, v.property.2, hI s v _ k.property]
  unfold inducingFactor
  rw [show phase (e ((Weighted.twistedHeight M.α).height b)) 0 = 1 from h0,
    mul_one, mul_smul, smul_comm]
  rfl

private def valueAt (hp : StandardIntegral.Factors P) (z : ComplexTwist Λ)
    (f : sections P e τ 0) (x : G₀) : τ.π := twistValues z (powerAt e hp x) • f.val x

omit [CharZero F] in
private theorem valueAt_compact (hp : StandardIntegral.Factors P) (hI : SameRestriction P e τ I)
    (hΛ : FullLattice Λ) (z : ComplexTwist Λ) (f : sections P e τ 0)
    (u : P.L.chart.U) (k : P.L.chart.K) :
    valueAt hp z f (u.val * k.val) = f.val k.val := by
  have aux (s : RealTorus Λ) : phase (powerAt e hp (u.val * k.val)) s • f.val (u.val * k.val) =
      phase (0 : Λ) s • f.val k.val := by
    rw [← eval_at hp hI]
    have h₁ : (P.L.chart.root 1 : ℂ) ≠ 0 := by exact_mod_cast (P.L.chart.positive 1).ne'
    have he := (I s f).property.2 1 u k.val
    have h0 : (Weighted.twistedHeight M.α).height 1 = 0 := by
      simpa using (Weighted.twistedHeight_mul M.α 1 1).symm
    rw [map_one, one_mul, inducingFactor, div_self h₁, one_mul, h0, map_zero, map_one,
      Module.End.one_apply, hI s f _ k.property] at he
    exact he
  have ht := extend_identity hΛ z ({()} : Finset Unit) ({()} : Finset Unit)
    (fun _ => powerAt e hp (u.val * k.val)) (fun _ => 0) (fun _ => f.val (u.val * k.val))
    (fun _ => f.val k.val) (fun s => by simpa using aux s)
  simpa [valueAt, twistValues] using ht

private def scalar (P : SourceLevi X M) (e : Weighted.HeightImage M.α ≃+ Λ)
    (z : ComplexTwist Λ) (m : M₀) (y : G₀) : ℂ :=
  (X.D.ω y : ℂ) * (P.L.chart.root m : ℂ) * twistValues z (exponent e m)

omit [Module ℝ E] in
private theorem twist_add (z : ComplexTwist Λ) (a b : Λ) :
    twistValues z (a + b) = twistValues z a * twistValues z b := by simp [twistValues]

set_option maxHeartbeats 800000 in
omit [CharZero F] in
private theorem model_at (hp : StandardIntegral.Factors P) (hI : SameRestriction P e τ I)
    (hU : Induces P e τ I U) (hΛ : FullLattice Λ) {c : G₀ →₀ ℂ} {p : Poly Λ H}
    (hp₀ : Models U i c p) (x : G₀) (m : G₀ → M₀) (y : G₀ → G₀)
    (hd : ∀ d, x * d = (rationalTwist X.α).right (P.L.chart.j (m d)) (y d))
    (z : ComplexTwist Λ) (v : H) :
    valueAt hp z (i (p.eval (twistValues z) v)) x =
      ∑ d ∈ c.support, c d • scalar P e z (m d) (y d) •
        τ.π.representation (m d) (τ.A (valueAt hp z (i v) (y d))) := by
  let a := fun l => (i (p.coeff l v)).val x
  let b := fun d => c d • ((X.D.ω (y d) : ℂ) * (P.L.chart.root (m d) : ℂ)) •
    τ.π.representation (m d) (τ.A ((i v).val (y d)))
  have hl (w : ComplexTwist Λ) : valueAt hp w (i (p.eval (twistValues w) v)) x =
      ∑ l ∈ p.exps, twistValues w (powerAt e hp x + l) • a l := by
    simp only [valueAt, Poly.eval, sum_apply, smul_apply, map_sum, map_smul,
      Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      Finset.smul_sum, twist_add, mul_smul, a]
  have hr (w : ComplexTwist Λ) :
      (∑ d ∈ c.support, c d • scalar P e w (m d) (y d) •
        τ.π.representation (m d) (τ.A (valueAt hp w (i v) (y d)))) =
      ∑ d ∈ c.support, twistValues w (exponent e (m d) + powerAt e hp (y d)) • b d := by
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [b, scalar, valueAt, map_smul, twist_add, smul_smul]
    congr 1
    ring
  rw [hl, hr]
  apply extend_identity hΛ z
  intro s
  change (∑ l ∈ p.exps, twistValues (ComplexTwist.unitary s) (powerAt e hp x + l) • a l) =
    ∑ d ∈ c.support, twistValues (ComplexTwist.unitary s) (exponent e (m d) + powerAt e hp (y d)) • b d
  rw [← hl, ← hr]
  have hu (f : sections P e τ 0) (g : G₀) : valueAt hp (ComplexTwist.unitary s) f g =
      (I s f).val g := (eval_at hp hI s f g).symm
  rw [hu, ComplexTwist.twistValues_unitary, hp₀ s v]
  simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    Finset.sum_apply, Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro d _
  rw [hu, orbit, hU.2 s d (i v) x (m d) _ (hd d)]
  rfl

local notation "α₀" => rationalPoints.mapEquiv X.α
local notation "β₀" => rationalPoints.mapEquiv M.α

omit [CharZero F] in
private theorem decompose (hq : StandardIntegral.Factors Q) (g : G₀) :
    ∃ (m : M₀) (u : Q.L.chart.U) (k : Q.L.chart.K),
      g = (rationalTwist X.α).right (Q.L.chart.j m) (u.val * k.val) := by
  obtain ⟨m,u,k,h⟩ := hq ((α₀).symm (Q.L.z⁻¹ * g))
  refine ⟨β₀ m, u, k, ?_⟩
  have hj := Q.L.chart.right 1 m
  change Q.L.chart.j (1 * β₀ m) = Q.L.chart.j 1 * α₀ (Q.L.chart.i m) at hj
  rw [one_mul, Q.L.origin 1, map_one, one_mul] at hj
  change g = Q.L.chart.j (β₀ m) * α₀ (u.val * k.val)
  rw [hj, mul_assoc, ← map_mul, ← mul_assoc, ← h, MulEquiv.apply_symm_apply, mul_inv_cancel_left]

omit [CharZero F] in
private theorem move_radical (hj : P.L.chart.j = Q.L.chart.j) (x d : G₀)
    (m : M₀) (u : Q.L.chart.U) (k : Q.L.chart.K)
    (hd : x * d = (rationalTwist X.α).right (Q.L.chart.j m) (u.val * k.val))
    (w : Q.L.chart.U) : w.val * x * d = (rationalTwist X.α).right (P.L.chart.j m)
      (((Q.L.chart.adU m).symm w * u).val * k.val) := by
  have h := (rationalTwist X.α).right_eq_left_ad (Q.L.chart.j m) ((Q.L.chart.adU m).symm w).val
  rw [← Q.L.chart.restrict, ContinuousMulEquiv.apply_symm_apply] at h
  change Q.L.chart.j m * α₀ ((Q.L.chart.adU m).symm w).val = w.val * Q.L.chart.j m at h
  rw [mul_assoc, hd, hj]
  change w.val * (Q.L.chart.j m * α₀ (u.val * k.val)) =
    Q.L.chart.j m * α₀ (((Q.L.chart.adU m).symm w).val * u.val * k.val)
  rw [← mul_assoc, ← h, mul_assoc, ← map_mul, ← mul_assoc]

omit [CharZero F] in
private theorem pullback (ℓ : SmoothDual τ.π.representation) (m : M₀) :
    ∃ l : SmoothDual τ.π.representation, ∀ v, l.val v = ℓ.val (τ.π.representation m (τ.A v)) := by
  let φ := smoothContragredient τ.π.representation m⁻¹ ℓ
  obtain ⟨J,hJ⟩ := φ.property
  let f := (β₀).toMonoidHom
  have hf : Continuous f := continuous_rationalPointMap F M.α.hom.hom.hom
  have hopen : IsOpen (M.D.ω.ker : Set M₀) := by
    have he : (M.D.ω.ker : Set M₀) = {g | (M.D.ω g : ℂ) = 1} := by
      ext g
      exact Units.ext_iff
    rw [he]
    exact (omega_lc M).isOpen_fiber 1
  let D : OpenSubgroup M₀ := ⟨M.D.ω.ker, hopen⟩
  refine ⟨⟨φ.val.comp τ.A.toLinearMap, J.comap f hf ⊓ D, ?_⟩, ?_⟩
  · intro g
    apply LinearMap.ext
    intro v
    have hg := hJ ⟨f g.val,g.property.1⟩
    have hω : M.D.ω g.val = 1 := g.property.2
    have hv := DFunLike.congr_fun hg (τ.A v)
    change φ.val (τ.π.representation (β₀ g.val)⁻¹ (τ.A v)) = φ.val (τ.A v) at hv
    rw [← map_inv, τ.intertwines, map_inv, hω, inv_one, Units.val_one, one_smul] at hv
    exact hv
  · intro v
    change ℓ.val (τ.π.representation (m⁻¹)⁻¹ (τ.A v)) = _
    rw [inv_inv]

open SmoothWeakIntegral

omit [CharZero F] in
private theorem transform {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {g : Y → τ.π}
    {v : τ.π} (h : HasIntegral τ.π.representation ν g v)
    (m : M₀) (b : Y ≃ᵐ Y) (r : ℝ≥0) (hb : ν.map b = r • ν) :
    HasIntegral τ.π.representation ν (fun x => τ.π.representation m (τ.A (g (b x))))
      ((r : ℂ) • τ.π.representation m (τ.A v)) := by
  intro ℓ
  obtain ⟨l,hl⟩ := pullback ℓ m
  simp only [map_smul, ← hl]
  refine ⟨(integrable_map_equiv b (fun x => l.val (g x))).mp ?_, ?_⟩
  · rw [hb]
    exact (h l).1.smul_measure_nnreal
  · rw [← integral_map_equiv b (fun x => l.val (g x)), hb,
      integral_smul_nnreal_measure, (h l).2, NNReal.smul_def, Complex.real_smul]
    rfl

variable {ν : RadicalMeasure P Q} {z : ComplexTwist Λ} {A : H →L[ℂ] K}

omit [CharZero F] in
private theorem integral_at (hp : StandardIntegral.Factors P)
    (ha : StandardIntegral P Q e τ ν i j z A) (v : H) (k : Q.L.chart.K) :
    ∃ g : LeftQuotient (P.L.chart.U.subgroupOf Q.L.chart.U) → τ.π,
      (∀ w : Q.L.chart.U, g (leftQuotientMap _ w) = valueAt hp z (i v) (w.val * k.val)) ∧
      HasIntegral τ.π.representation ν.ν g ((j (A v)).val k.val) := by
  obtain ⟨g,hg,h⟩ := ha v k
  refine ⟨g, fun w => ?_, h⟩
  obtain ⟨u,l,hl⟩ := (hp (w.val * k.val)).choose_spec
  exact hg w _ u l hl

omit [CharZero F] [Module ℝ E] in
private theorem scalar_radical (P : SourceLevi X M) (e : Weighted.HeightImage M.α ≃+ Λ)
    (z : ComplexTwist Λ) (m : M₀) (u : Q.L.chart.U) (k : Q.L.chart.K) :
    scalar P e z m (u.val * k.val) = scalar P e z m k.val := by
  have hu : X.D.ω u.val = 1 := Q.measures.radical u.property
  rw [scalar, scalar, map_mul, hu, one_mul]

omit [CharZero F] [Module ℝ E] in
private theorem scalar_ratio (P Q : SourceLevi X M) (e : Weighted.HeightImage M.α ≃+ Λ)
    (z : ComplexTwist Λ) (m : M₀) (k : G₀) :
    scalar P e z m k * (↑(Q.L.chart.root m / P.L.chart.root m) : ℂ) = scalar Q e z m k := by
  have hp : (P.L.chart.root m : ℂ) ≠ 0 := by exact_mod_cast (P.L.chart.positive m).ne'
  unfold scalar
  push_cast
  field_simp

private theorem term (geom : TwistedRadicalQuotientStatement) (hp : StandardIntegral.Factors P)
    (he : P.L.levi ≫ P.L.incl = Q.L.levi ≫ Q.L.incl) (hj : P.L.chart.j = Q.L.chart.j)
    (ha : StandardIntegral P Q e τ ν i j z A) (v : H) (m : M₀) (u : Q.L.chart.U)
    (k : Q.L.chart.K) :
    ∃ g : LeftQuotient (P.L.chart.U.subgroupOf Q.L.chart.U) → τ.π,
      (∀ w : Q.L.chart.U, g (leftQuotientMap _ w) = scalar P e z m k.val •
        τ.π.representation m (τ.A (valueAt hp z (i v)
          (((Q.L.chart.adU m).symm w * u).val * k.val)))) ∧
      HasIntegral τ.π.representation ν.ν g (scalar Q e z m k.val •
        τ.π.representation m (τ.A ((j (A v)).val k.val))) := by
  obtain ⟨b,hb,hμ⟩ := geom P Q he hj ν m u
  obtain ⟨g,hg,h⟩ := integral_at hp ha v k
  have ht := (transform h m b _ hμ).smul (scalar P e z m k.val)
  rw [smul_smul, scalar_ratio] at ht
  refine ⟨_, ?_, ht⟩
  intro w
  simp only [Pi.smul_apply, hb, hg]

omit [CharZero F] in
private theorem has_sum {D Y : Type} [MeasurableSpace Y] {ν₀ : Measure Y} (S : Finset D)
    (c : D → ℂ) (g : D → Y → τ.π) (v : D → τ.π)
    (h : ∀ d, HasIntegral τ.π.representation ν₀ (g d) (v d)) :
    HasIntegral τ.π.representation ν₀ (∑ d ∈ S, c d • g d) (∑ d ∈ S, c d • v d) := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (hasIntegral_zero (ρ := τ.π.representation) («μ» := ν₀))
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ((h a).smul _).add ih

variable {c : rationalPoints X.G →₀ ℂ} {p : Poly Λ H} {q : Poly Λ K}

omit [CharZero F] in
private theorem target_at (hq : StandardIntegral.Factors Q) (hI' : SameRestriction Q e τ I')
    (hU' : Induces Q e τ I' U') (hΛ : FullLattice Λ) (hq₀ : Models U' j c q)
    (k : Q.L.chart.K) (m : G₀ → M₀) (u : G₀ → Q.L.chart.U) (l : G₀ → Q.L.chart.K)
    (hd : ∀ d, k.val * d = (rationalTwist X.α).right (Q.L.chart.j (m d)) ((u d).val * (l d).val))
    (z : ComplexTwist Λ) (w : K) :
    (j (q.eval (twistValues z) w)).val k.val =
      ∑ d ∈ c.support, c d • scalar Q e z (m d) (l d).val •
        τ.π.representation (m d) (τ.A ((j w).val (l d).val)) := by
  have hk (f : sections Q e τ 0) : valueAt hq z f k.val = f.val k.val := by
    simpa only [Subgroup.coe_one, one_mul] using valueAt_compact hq hI' hΛ z f 1 k
  rw [← hk, model_at hq hI' hU' hΛ hq₀ k.val m (fun d => (u d).val * (l d).val) hd]
  apply Finset.sum_congr rfl
  intro d _
  rw [valueAt_compact hq hI' hΛ, scalar_radical]

set_option maxHeartbeats 1000000 in
private theorem integral_commutes (geom : TwistedRadicalQuotientStatement)
    (hp : StandardIntegral.Factors P) (hq : StandardIntegral.Factors Q)
    (he : P.L.levi ≫ P.L.incl = Q.L.levi ≫ Q.L.incl) (hj : P.L.chart.j = Q.L.chart.j)
    (hI : SameRestriction P e τ I) (hU : Induces P e τ I U)
    (hI' : SameRestriction Q e τ I') (hU' : Induces Q e τ I' U')
    (hΛ : FullLattice Λ) (hp₀ : Models U i c p) (hq₀ : Models U' j c q)
    (hinj : Function.Injective j) (ha : StandardIntegral P Q e τ ν i j z A) :
    (q.eval (twistValues z)).comp A = A.comp (p.eval (twistValues z)) := by
  apply ContinuousLinearMap.ext
  intro v
  apply hinj
  apply extK hq
  intro k
  choose m u l hd using fun d => decompose hq (k.val * d)
  choose g hg hg' using fun d => term geom hp he hj ha v (m d) (u d) (l d)
  have hsum := has_sum c.support c g _ hg'
  obtain ⟨f,hf,hf'⟩ := integral_at hp ha (p.eval (twistValues z) v) k
  have heq : f = ∑ d ∈ c.support, c d • g d := by
    funext t
    obtain ⟨w,rfl⟩ := (leftQuotient_isOpenQuotientMap _).surjective t
    let y := fun d => (((Q.L.chart.adU (m d)).symm w * u d).val * (l d).val)
    have hwd (d : G₀) : w.val * k.val * d = (rationalTwist X.α).right (P.L.chart.j (m d)) (y d) :=
      move_radical hj k.val d (m d) (u d) (l d) (hd d) w
    rw [hf, model_at hp hI hU hΛ hp₀ _ m y hwd, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro d _
    rw [Pi.smul_apply, hg]
    unfold y
    rw [scalar_radical]
  rw [heq] at hf'
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    target_at hq hI' hU' hΛ hq₀ k m u l hd]
  exact StandardIntegral.uniqueWeak hsum hf'

omit [Module ℝ E] in
private theorem Poly.differentiable (p : Poly Λ H) {path : ℂ → ComplexTwist Λ}
    (hpath : ∀ x, Differentiable ℂ (fun t => twistValues (path t) x)) :
    Differentiable ℂ (fun t => p.eval (twistValues (path t))) := by
  unfold Poly.eval
  apply Differentiable.fun_sum
  exact fun x _ => (hpath x).smul (differentiable_const _)

omit [CharZero F] in
private theorem continue_action [FiniteDimensional ℂ K] (hΛ : FullLattice Λ)
    (J : IntertwinerFraction Λ H K) (hJ : J.Continues P Q e τ ν i j)
    (p : Poly Λ H) (q : Poly Λ K)
    (h : ∀ {z A}, StandardIntegral P Q e τ ν i j z A →
      (q.eval (twistValues z)).comp A = A.comp (p.eval (twistValues z)))
    (s : RealTorus Λ) (hs : s ∈ J.regular) (v : H) :
    q.eval (fun x => phase x s) (J.imaginary s v) =
      J.imaginary s (p.eval (fun x => phase x s) v) := by
  have : CompleteSpace K := FiniteDimensional.complete ℂ K
  obtain ⟨⟨b,hb,hd⟩,hJ⟩ := hJ
  let f (z : ComplexTwist Λ) := q.eval (twistValues z) (laurent J.num (twistValues z) v) -
    laurent J.num (twistValues z) (p.eval (twistValues z) v)
  have he (z : ComplexTwist Λ) (hz : laurent J.den (twistValues z) ≠ 0) :
      q.eval (twistValues z) (J.value (twistValues z) v) =
        J.value (twistValues z) (p.eval (twistValues z) v) ↔ f z = 0 := by
    have hinj : Function.Injective (fun x : K => (laurent J.den (twistValues z))⁻¹ • x) :=
      smul_right_injective _ (inv_ne_zero hz)
    simp only [IntertwinerFraction.value, smul_apply, map_smul, f, sub_eq_zero]
    exact hinj.eq_iff
  apply (he (ComplexTwist.unitary s) hs.1).mpr
  refine ComplexTwist.eq_zero hΛ (z := b) ?_ ?_ _
  · intro path hpath
    have ht := ComplexTwist.differentiable_laurent J.num hpath
    exact ((q.differentiable hpath).clm_apply (ht.clm_apply (differentiable_const v))).sub
      (ht.clm_apply ((p.differentiable hpath).clm_apply (differentiable_const v)))
  · filter_upwards [isOpen_interior.mem_nhds hb,
      (ComplexTwist.continuous_laurent J.den).continuousAt.eventually_ne hd] with z hz hd'
    exact (he z hd').mp (DFunLike.congr_fun (h (hJ z hz hd')) v)

end StandardAction

open GMFamily StandardAction in
set_option maxHeartbeats 1000000 in
/-- The twisted radical quotient formula gives equivariance of the continued
standard family for the compressed integrated twisted actions. -/
theorem standardActionReduction : StandardActionReductionStatement.{u,v,r} := by
  intro geom F _ _ _ _ _ X M L E _ _ Λ e B _ _ _ R a C τ hΛ hX N hn S P Q H _ _ _ K _ _ _
    i j A ha I U I' U' hI hU hI' hU' s hs f T T' hT hT'
  obtain ⟨hi,hj,ν,J,hJ,hr,hA⟩ := ha
  have hK (Y : ↥(parabolics R a)) : N.toSubgroup ≤ (C.chart Y).L.chart.K := by
    change _ ≤ (C.A.parabolic Y).chart.K
    rw [C.A.sameCompact Y]
    exact hn
  have hN : IsCompact (N : Set (rationalPoints X.G)) :=
    C.baseChart.L.chart.compact.of_isClosed_subset N.isClosed hn
  have hp : StandardIntegral.Factors (C.chart P) := C.A.factor P
  have hq : StandardIntegral.Factors (C.chart Q) := C.A.factor Q
  obtain ⟨c,hc,hc'⟩ := common_sum hp hq (hK P) (hK Q) hi hj hI hU hI' hU' hX hΛ (averaged hN f)
  obtain ⟨p,hp₀,hp'⟩ := polynomial hp (hK P) hi hI hU hX hΛ hN hc hT
  obtain ⟨q,hq₀,hq'⟩ := polynomial hq (hK Q) hj hI' hU' hX hΛ hN hc' hT'
  apply LinearMap.ext
  intro v
  rw [hA s hs]
  change T' (j (J.imaginary s v)) = J.imaginary s (T (i v))
  rw [← hq', ← hp']
  apply continue_action hΛ J hJ p q _ s (hr hs) v
  intro z D hD
  exact integral_commutes geom hp hq ((C.inclusions P).trans (C.inclusions Q).symm)
    ((C.origins P).trans (C.origins Q).symm) hI hU hI' hU' hΛ hp₀ hq₀ hj.1 hD

end Langlands.Stabilization.Local.WeightedPadic
