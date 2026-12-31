import Langlands.Stabilization.Local.WeightedPadic.InductionGenerationInputs
import Langlands.Stabilization.Local.WeightedPadic.CompositeSourceLeviProof
import Langlands.Stabilization.Local.WeightedPadic.CompositeRadicalProof
import Langlands.Stabilization.Local.WeightedPadic.TwistedInductionProof
import Langlands.Stabilization.Local.WeightedPadic.RationalHeightsProof
import Langlands.Stabilization.Local.WeightedPadic.SemistandardCompactProof
import Langlands.GroupScheme.Rational.MinimalPseudoParabolicConjugacyAssembly
import Langlands.BaseChange.SigmaLiftTransport

/-! # Induction in stages for rational twisted trace families -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.Generation
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis HarishChandraSchwartz
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

namespace Stages

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M N : SourceSpace F}
  {E D : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup D] [Module ℝ D]
  {Λ : AddSubgroup E} {Γ : AddSubgroup D}
  {P : SourceLevi X N} {L : SourceLevi X M} {Q : SourceLevi M N}
  {e : Weighted.HeightImage M.α ≃+ Λ} {d : Weighted.HeightImage N.α ≃+ Γ}
  {s : RealTorus Λ} {t : RealTorus Γ} {τ : TemperedOmega.{u} N} {π : TemperedOmega.{u} M}

private theorem composite [CharZero F] (L : SourceLevi X M) (Q : SourceLevi M N) :
    ∃ P : SourceLevi X N, SameComposite P L Q ∧ RadicalProduct P L Q := by
  obtain ⟨S, i, hi⟩ := exists_maximalSplitTorus X.G
  obtain ⟨K, h, _⟩ := semistandardCompact X.D.reductive i hi
  obtain ⟨P, hc, hr, _⟩ := compositeSourceLevi L Q K h.maximal.1 h.maximal.2.1 h.factor
  exact ⟨P, hc, hr⟩

open private CompactInduction.factor_one CompactInduction.factor_lc CompactInduction.height_one
  from Langlands.Stabilization.Local.WeightedPadic.TwistedInductionProof
open private StageNormalization.zero_phase StageNormalization.normalizes StageNormalization.points
  StageNormalization.outer_invariant from Langlands.Stabilization.Local.WeightedPadic.TwistedStagesProof

/-- Move the outer parameter along the dual of the Levi height map. -/
private theorem factors (h : StageNormalization P L Q e d 0 0 0)
    (r : RealTorus Λ →+ RealTorus Γ) (hd : DualProjection (projectLinear Q d e) r)
    (s : RealTorus Λ) :
    (∀ m n, inducingFactor L e s (m*n) = inducingFactor L e s m * inducingFactor L e s n) ∧
    ∀ n (u : Q.L.chart.U), inducingFactor L e s (Q.L.chart.i n * u.val) *
      inducingFactor Q d 0 n = inducingFactor P d (r s) n := by
  have outer (m) : inducingFactor L e s m = inducingFactor L e 0 m *
      phase (e ((Weighted.twistedHeight M.α).height m)) s := by
    rw [inducingFactor, inducingFactor, StageNormalization.zero_phase, mul_one]
  constructor
  · intro m n
    rw [outer, outer, outer, h.mul, Weighted.twistedHeight_mul, map_add]
    simp only [phase, AddSubgroup.coe_add, map_add, Complex.ofReal_add, add_mul, Complex.exp_add]
    ac_rfl
  intro n u
  have hi : projectLinear Q d e (d ((Weighted.twistedHeight N.α).height n)) =
      e ((Weighted.twistedHeight M.α).height (Q.L.chart.i n)) := by
    simp [projectLinear, Weighted.leviHeightLinear_point]
  rw [outer, Weighted.twistedHeight_mul, Weighted.twistedHeight_radical Q.L u, add_zero,
    mul_right_comm, h.composite n u]
  rw [inducingFactor, inducingFactor, StageNormalization.zero_phase, mul_one, hd, hi]

section Evaluation

variable (B : π.π ≃ₗ[ℂ] sections Q d τ 0)
  (hB : ∀ m v y, (B (π.π.representation m v)).val y = (B v).val (y * m))
  (hc : SameComposite P L Q) (hr : RadicalProduct P L Q)
  (hm : ∀ m n, inducingFactor L e s (m*n) = inducingFactor L e s m * inducingFactor L e s n)
  (hp : ∀ n (u : Q.L.chart.U), inducingFactor L e s (Q.L.chart.i n * u.val) *
    inducingFactor Q d 0 n = inducingFactor P d t n)

include hm in
private theorem nonzero (m : rationalPoints M.G) : inducingFactor L e s m ≠ 0 := by
  intro hz
  have h := hm m m⁻¹
  rw [mul_inv_cancel, CompactInduction.factor_one, hz, zero_mul] at h
  exact one_ne_zero h

include hB in
private theorem atLevi (f : sections L e π s) (x : rationalPoints X.G)
    (m y : rationalPoints M.G) :
    (B (f.val (L.L.chart.i m * x))).val y =
      inducingFactor L e s m • (B (f.val x)).val (y * m) := by
  have hf := f.property.2 m 1 x
  rw [Subgroup.coe_one, mul_one] at hf
  rw [hf, map_smul]
  change inducingFactor L e s m • (B (π.π.representation m (f.val x))).val y = _
  rw [hB]

include hB hc hr hm hp in
private theorem evalMem (f : sections L e π s) :
    (fun x => (B (f.val x)).val 1) ∈ sections P d τ t := by
  refine ⟨f.property.1.comp (fun v => (B v).val 1), ?_⟩
  intro n a x
  obtain ⟨u, hu, v, hv, he⟩ := (hr a.val).mp a.property
  let b : Q.L.chart.U := ⟨v, hv⟩
  have harg : P.L.chart.i n * a.val * x =
      L.L.chart.i (Q.L.chart.i n) * u * (L.L.chart.i v * x) := by
    rw [StageNormalization.points hc, he, mul_assoc, mul_assoc, mul_assoc]
  change (B (f.val (P.L.chart.i n * a.val * x))).val 1 = _
  rw [harg, f.property.2 (Q.L.chart.i n) ⟨u, hu⟩, map_smul]
  change inducingFactor L e s (Q.L.chart.i n) •
    (B (π.π.representation (Q.L.chart.i n) (f.val (L.L.chart.i v * x)))).val 1 = _
  have hq := (B (f.val x)).property.2 n b 1
  rw [mul_one] at hq
  rw [hB, one_mul, atLevi B hB, hq, smul_smul, ← hm, smul_smul, hp n b]

include hc hr hm hp in
private theorem recoverMem (f : sections P d τ t) (x : rationalPoints X.G) :
    (fun m => (inducingFactor L e s m)⁻¹ • f.val (L.L.chart.i m * x)) ∈ sections Q d τ 0 := by
  refine ⟨(CompactInduction.factor_lc L e s).comp₂
    (f.property.1.comp_continuous (L.L.chart.i.continuous.mul continuous_const))
    (fun c v => c⁻¹ • v), ?_⟩
  intro n u m
  have hv : L.L.chart.i u.val ∈ P.L.chart.U :=
    (hr _).mpr ⟨1, L.L.chart.U.one_mem, u.val, u.property, (one_mul _).symm⟩
  have he : L.L.chart.i (Q.L.chart.i n * u.val * m) * x =
      P.L.chart.i n * L.L.chart.i u.val * (L.L.chart.i m * x) := by
    rw [StageNormalization.points hc, map_mul, map_mul, mul_assoc]
  change (inducingFactor L e s (Q.L.chart.i n * u.val * m))⁻¹ •
    f.val (L.L.chart.i (Q.L.chart.i n * u.val * m) * x) = _
  rw [he, f.property.2 n ⟨_, hv⟩, hm, ← hp n u, map_smul, smul_smul, smul_smul]
  congr 1
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ (nonzero hm _), mul_comm]

include hB hc hr hm hp in
private theorem recover {R I} (hi : Induces P d τ R I) (f : sections P d τ t) :
    ∃ g : sections L e π s, ∀ x, (B (g.val x)).val 1 = f.val x := by
  let H : rationalPoints X.G → sections Q d τ 0 := fun x => ⟨_, recoverMem hc hr hm hp f x⟩
  obtain ⟨K, hK⟩ := (I.admissible t).1 ((R t).symm f)
  have hfix (x : rationalPoints X.G) (k : K) : f.val (x * k.val) = f.val x := by
    have he : I.ρ t k.val ((R t).symm f) = (R t).symm f := hK k
    have ht := hi.1 t k.val ((R t).symm f) x
    rw [he, LinearEquiv.apply_symm_apply] at ht
    exact ht.symm
  have hl : IsLocallyConstant H := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have hmem : ∀ᶠ y in 𝓝 x, x⁻¹ * y ∈ K :=
      (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
        (K.isOpen.mem_nhds (show x⁻¹ * x ∈ K by rw [inv_mul_cancel]; exact K.one_mem))
    filter_upwards [hmem] with y hy
    apply Subtype.ext
    funext m
    change (inducingFactor L e s m)⁻¹ • f.val (L.L.chart.i m * y) =
      (inducingFactor L e s m)⁻¹ • f.val (L.L.chart.i m * x)
    rw [← hfix (L.L.chart.i m * x) ⟨_, hy⟩, mul_assoc, mul_inv_cancel_left]
  refine ⟨⟨_, hl.comp B.symm, ?_⟩, ?_⟩
  · intro m u x
    change B.symm (H (L.L.chart.i m * u.val * x)) =
      inducingFactor L e s m • π.π.representation m (B.symm (H x))
    apply B.injective
    rw [B.apply_symm_apply, map_smul]
    apply Subtype.ext
    funext y
    change _ = inducingFactor L e s m • (B (π.π.representation m (B.symm (H x)))).val y
    rw [hB, B.apply_symm_apply]
    change (inducingFactor L e s y)⁻¹ • f.val (L.L.chart.i y * (L.L.chart.i m * u.val * x)) =
      inducingFactor L e s m • (inducingFactor L e s (y * m))⁻¹ • f.val (L.L.chart.i (y * m) * x)
    obtain ⟨v, hv⟩ := StageNormalization.normalizes L (y * m) u
    have he : L.L.chart.i y * (L.L.chart.i m * u.val * x) = v.val * (L.L.chart.i (y * m) * x) := by
      rw [← mul_assoc, ← mul_assoc, ← map_mul, hv, mul_assoc]
    rw [he, StageNormalization.outer_invariant f v _ hr, hm, mul_inv_rev, smul_smul,
      mul_inv_cancel_left₀ (nonzero hm _)]
  · intro x
    change (B (B.symm (H x))).val 1 = f.val x
    rw [B.apply_symm_apply]
    change (inducingFactor L e s 1)⁻¹ • f.val (L.L.chart.i 1 * x) = _
    rw [CompactInduction.factor_one, inv_one, one_smul, map_one, one_mul]

include hB hc hr hm hp in
private theorem evaluate {R I} (hi : Induces P d τ R I) :
    ∃ A : sections L e π s ≃ₗ[ℂ] sections P d τ t, ∀ f x, (A f).val x = (B (f.val x)).val 1 := by
  let A : sections L e π s →ₗ[ℂ] sections P d τ t :=
    { toFun := fun f => ⟨_, evalMem B hB hc hr hm hp f⟩
      map_add' := by
        intro f g
        apply Subtype.ext
        funext x
        change (B (f.val x + g.val x)).val 1 = _
        rw [map_add]
        rfl
      map_smul' := by
        intro c f
        apply Subtype.ext
        funext x
        change (B (c • f.val x)).val 1 = _
        rw [map_smul]
        rfl }
  have hbij : Function.Bijective A := by
    constructor
    · intro f g hfg
      apply Subtype.ext
      funext x
      apply B.injective
      apply Subtype.ext
      funext m
      have he := congrArg (fun v : sections P d τ t => v.val (L.L.chart.i m * x)) hfg
      change (B (f.val (L.L.chart.i m * x))).val 1 = (B (g.val (L.L.chart.i m * x))).val 1 at he
      rw [atLevi B hB, atLevi B hB, one_mul] at he
      exact smul_right_injective _ (nonzero hm m) he
    · intro f
      obtain ⟨g, hg⟩ := recover B hB hc hr hm hp hi f
      exact ⟨g, Subtype.ext (funext hg)⟩
  exact ⟨LinearEquiv.ofBijective A hbij, fun _ _ => rfl⟩

end Evaluation

/-- A presentation by an inner series allows a scalar on the origin operator. -/
private theorem inner {C : Chart M} (S : Series.{u} C) (h : FromSeries π S) :
    ∃ (B : π.π ≃ₗ[ℂ] sections C.Q C.d S.τ 0) (c : ℂˣ),
      (∀ m v y, (B (π.π.representation m v)).val y = (B v).val (y * m)) ∧
      ∀ v, (B (π.π.representation (C.Q.L.chart.j 1) (π.A v))).val 1 =
        (c : ℂ) • (C.Q.L.chart.root 1 : ℂ) • S.τ.A ((B v).val 1) := by
  obtain ⟨a, c, ha⟩ := h
  obtain ⟨R, _, hi⟩ := S.induces
  have he (m v) : a (π.π.representation m v) = S.action.ρ 0 m (a v) :=
    LinearMap.congr_fun (a.isIntertwining' m) v
  refine ⟨a.toLinearEquiv.trans (R 0), c, ?_, ?_⟩
  · intro m v y
    change (R 0 (a (π.π.representation m v))).val y = (R 0 (a v)).val (y * m)
    rw [he, hi.1]
  · intro v
    have ht := hi.2 0 (C.Q.L.chart.j 1) (a v) 1 1 1 (by
      rw [one_mul, (rationalTwist M.α).right_one])
    simp only [map_one, Units.val_one, one_mul, Module.End.one_apply,
      StageNormalization.zero_phase, mul_one] at ht
    change (R 0 (a (π.π.representation (C.Q.L.chart.j 1) (π.A v)))).val 1 =
      (c : ℂ) • (C.Q.L.chart.root 1 : ℂ) • S.τ.A ((R 0 (a v)).val 1)
    rw [he, ha, map_smul, map_smul, Submodule.coe_smul_of_tower, Pi.smul_apply, ht]

section Comparison

variable (B : π.π ≃ₗ[ℂ] sections Q d τ 0) (c : ℂˣ)
  (ho : ∀ v, (B (π.π.representation (Q.L.chart.j 1) (π.A v))).val 1 =
    (c : ℂ) • (Q.L.chart.root 1 : ℂ) • τ.A ((B v).val 1))
  (hc : SameComposite P L Q)
  (hroot : ∀ n, P.L.chart.root n = L.L.chart.root (Q.L.chart.j n) * Q.L.chart.root n)
  {R₁ I₁ R₂ I₂} (h₁ : Induces L e π R₁ I₁) (h₂ : Induces P d τ R₂ I₂)

include ho hc hroot h₁ h₂ in
private theorem origin (A : sections L e π 0 ≃ₗ[ℂ] sections P d τ 0)
    (ha : ∀ f x, (R₂ t (A f)).val x = (B ((R₁ s f).val x)).val 1) (f) :
    A (I₁.origin s f) = (c : ℂ) • phase (e ((Weighted.twistedHeight M.α).height (Q.L.chart.j 1))) s •
      I₂.origin t (A f) := by
  apply (R₂ t).injective
  apply Subtype.ext
  funext x
  obtain ⟨y, hy⟩ := ((rationalTwist X.α).right_bijective (P.L.chart.j 1)).2 (x * 1)
  have hw := h₂.2 t 1 (A f) x 1 y hy.symm
  rw [hc.2] at hy
  have hv := h₁.2 s 1 f x (Q.L.chart.j 1) y hy.symm
  simp only [map_one, Module.End.one_apply] at hv hw
  rw [ha, hv, map_smul]
  simp only [map_smul, Submodule.coe_smul_of_tower, Pi.smul_apply, hw, ha, ho,
    CompactInduction.height_one, map_zero, hroot, NNReal.coe_mul, Complex.ofReal_mul]
  rw [show phase (0 : Γ) t = 1 by simp [phase]]
  simp only [smul_smul, mul_one]
  congr 1
  ring

include ho hc hroot h₁ h₂ in
private theorem trace (hB : ∀ m v y, (B (π.π.representation m v)).val y = (B v).val (y * m))
    (hr : RadicalProduct P L Q)
    (hm : ∀ m n, inducingFactor L e s (m*n) = inducingFactor L e s m * inducingFactor L e s n)
    (hp : ∀ n (u : Q.L.chart.U), inducingFactor L e s (Q.L.chart.i n * u.val) *
      inducingFactor Q d 0 n = inducingFactor P d t n) :
    inducingTrace (M := X) I₁ s = (c : ℂ) • phase (e ((Weighted.twistedHeight M.α).height
      (Q.L.chart.j 1))) s • inducingTrace (M := X) I₂ t := by
  obtain ⟨T, hT⟩ := evaluate B hB hc hr hm hp h₂
  let A := ((R₁ s).trans T).trans (R₂ t).symm
  have ha (f : sections L e π 0) (x : rationalPoints X.G) :
      (R₂ t (A f)).val x = (B ((R₁ s f).val x)).val 1 := by
    simp only [A, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, hT]
  have inter (g : rationalPoints X.G) :
      A.toLinearMap.comp (I₁.ρ s g) = (I₂.ρ t g).comp A.toLinearMap := by
    apply LinearMap.ext
    intro f
    apply (R₂ t).injective
    apply Subtype.ext
    funext x
    change (R₂ t (A (I₁.ρ s g f))).val x = (R₂ t (I₂.ρ t g (A f))).val x
    rw [ha, h₁.1, h₂.1, ha]
  let a := Representation.Equiv.mk A inter
  let z := phase (e ((Weighted.twistedHeight M.α).height (Q.L.chart.j 1))) s
  have he : a.toLinearEquiv.conj (I₁.origin s) = (c : ℂ) • z • I₂.origin t := by
    apply LinearMap.ext
    intro f
    obtain ⟨g, rfl⟩ := A.surjective f
    change A (I₁.origin s (A.symm (A g))) = (c : ℂ) • z • I₂.origin t (A g)
    rw [A.symm_apply_apply]
    exact origin B c ho hc hroot h₁ h₂ A ha g
  have h := BaseChange.twistedDistribution_eq_of_equivalent X.D.dg (I₁.admissible s)
    (I₂.admissible t) a (I₁.origin s)
  rw [he, BaseChange.twistedDistribution_smul, BaseChange.twistedDistribution_smul] at h
  exact h.symm

end Comparison

end Stages

/-- Transitivity with the phase contributed by the inner twisted base point. -/
theorem inStages : InStages.{u} := by
  intro F _ _ _ _ _ X hX C S D R h
  obtain ⟨P, hc, hr⟩ := Stages.composite C.Q D.Q
  obtain ⟨_, hu, hp⟩ := compositeRadical hc hr
  have hn := StageNormalization.of_roots C.d D.d 0 hu hp
  obtain ⟨r, hd, _⟩ := existsUnique_dualProjection D.full (projectLinear D.Q D.d C.d)
  obtain ⟨B, c, hB, ho⟩ := Stages.inner R h
  obtain ⟨U, _, hU⟩ := S.induces
  have hi := twistedInduction.{u,0,0} P D.d R.τ hX D.full
  obtain ⟨V, hV, _⟩ := hi.1
  obtain ⟨I, hI, _⟩ := (hi.2 V hV).1
  let E : Chart X :=
    { N := D.N, character := D.character, Q := P, space := D.space,
      lattice := D.lattice, full := D.full, d := D.d }
  let T : Series.{u} E := ⟨R.τ, R.irr, I, V, hV, hI⟩
  refine ⟨E, T, rfl, c, 0, projectLinear D.Q D.d C.d, r,
    C.d ((Weighted.twistedHeight C.N.α).height (D.Q.L.chart.j 1)), hd, ?_⟩
  intro s
  rw [zero_add]
  obtain ⟨hm, hf⟩ := Stages.factors hn r hd s
  exact Stages.trace B c ho hc hp hU hI hB hr hm hf

end Langlands.Stabilization.Local.WeightedPadic.Generation
