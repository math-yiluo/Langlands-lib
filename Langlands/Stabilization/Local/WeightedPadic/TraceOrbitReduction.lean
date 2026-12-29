import Langlands.Stabilization.Local.WeightedPadic.TraceOrbitTwist
import Langlands.Stabilization.Local.WeightedPadic.InductionGeneration
import Langlands.Representation.Plancherel.RationalCharacterTopology
import Langlands.AlgebraicGeometry.PointTopology.RationalPointHaarProof

/-! # From induced families of distributions to virtual tempered trace orbits -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open HarishChandraSchwartz HeightChart
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M N : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {B : Type} [AddCommGroup B] [Module ℝ B] {Γ : AddSubgroup B}
  (e : Weighted.HeightImage M.α ≃+ Λ)

namespace TraceOrbitReduction

private theorem dual_exists (p : Γ →+ Λ) (h : FullLattice Γ) :
    ∃ r : RealTorus Λ →+ RealTorus Γ, DualProjection p r := by
  obtain ⟨n, b, hb⟩ := h
  subst Γ
  let c : Fin n → (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    fun i => ⟨b i, Submodule.subset_span (Set.mem_range_self i)⟩
  let L : B →ₗ[ℝ] E := b.constr ℝ (fun i => (p (c i) : E))
  have hL : ∀ x : (Submodule.span ℤ (Set.range b)).toAddSubgroup, L x = (p x : E) := by
    rintro ⟨x, hx⟩
    change x ∈ Submodule.span ℤ (Set.range b) at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact b.constr_basis ℝ (fun j => (p (c j) : E)) i
    | zero =>
      change L 0 = (p 0 : E)
      simp
    | add x y hx hy ihx ihy =>
      change L (x + y) = (p (⟨x, hx⟩ + ⟨y, hy⟩) : E)
      rw [map_add, map_add, AddSubgroup.coe_add]
      exact congrArg₂ (· + ·) ihx ihy
    | smul a x hx ih =>
      change L (a • x) = (p (a • ⟨x, hx⟩) : E)
      rw [map_zsmul, map_zsmul]
      exact congrArg (a • ·) ih
  have hp : periods Λ ≤ (periods (Submodule.span ℤ (Set.range b)).toAddSubgroup).comap L.dualMap.toAddMonoidHom := by
    intro l hl x
    change ∃ m : ℤ, l (L x) = m * (2 * Real.pi)
    rw [hL]
    exact hl (p x)
  refine ⟨QuotientAddGroup.map _ _ _ hp, ?_⟩
  intro x ν
  obtain ⟨l, rfl⟩ := QuotientAddGroup.mk_surjective ν
  change phase x (QuotientAddGroup.mk (l.comp L)) = _
  rw [phase_mk, phase_mk, LinearMap.comp_apply, hL]

private theorem compact_zero (Q : SourceLevi M N) (k : Q.L.chart.K) :
    (Weighted.twistedHeight M.α).height k.val = 0 := by
  have hk := Plancherel.compactSubgroup_le_rationalCommonNormKernel M.G Q.L.chart.K
    Q.L.chart.compact k.property
  apply Subtype.ext
  funext χ
  rw [Weighted.twistedHeight_val, localHeight_apply,
    Plancherel.rationalNormLogarithm_eq_intValuation,
    (Plancherel.mem_rationalCommonNormKernel_iff_valuation M.G k.val).mp hk χ.val,
    Int.cast_zero, mul_zero]
  rfl

omit [Module ℝ B] [Module ℝ E] in
private theorem offset_exists (Q : SourceLevi M N) (d : Weighted.HeightImage N.α ≃+ Γ) :
    ∃ y, projectLinear Q d e y = e ((Weighted.twistedHeight M.α).height Q.L.z) := by
  let C := Weighted.twistedHeight M.α
  let S := {x | C.height x = C.height Q.L.z}
  have hS : IsOpen S := C.loc {y | C.origin + y = C.height Q.L.z}
  have hpos : M.D.dg S ≠ 0 := (hS.measure_pos M.D.dg ⟨Q.L.z, rfl⟩).ne'
  let hM : SecondCountableTopology (rationalPoints M.G) :=
    AlgebraicGeometry.PointTopology.rationalPoint_secondCountableTopology F M.G
  have hc : Measurable (fun q : rationalPoints N.G × (Q.L.chart.U × Q.L.chart.K) =>
      Q.L.chart.i q.1 * Q.L.chart.uk q.2) := by
    unfold ParabolicChart.uk
    exact (Q.L.chart.i.continuous.measurable.comp measurable_fst).mul
      ((measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)).mul
        (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)))
  rw [Q.measures.iwasawa, Measure.map_apply hc hS.measurableSet] at hpos
  obtain ⟨⟨m, u, k⟩, h⟩ := nonempty_of_measure_ne_zero hpos
  change C.height (Q.L.chart.i m * (u.val * k.val)) = C.height Q.L.z at h
  rw [Weighted.twistedHeight_mul, Weighted.twistedHeight_mul, Weighted.twistedHeight_radical Q.L,
    compact_zero Q, add_zero, add_zero] at h
  refine ⟨d ((Weighted.twistedHeight N.α).height m), ?_⟩
  change e (Weighted.leviHeightLinear Q.L (d.symm (d _))) = _
  rw [d.symm_apply_apply, Weighted.leviHeightLinear_point, h]

private theorem phase_cancel (x : Γ) (ν : RealTorus Γ) : phase (-x) ν * phase x ν = 1 := by
  rw [phase_sub_height, sub_self]
  simp [phase]

private theorem phase_pull (p : Γ →+ Λ) (r : RealTorus Λ →+ RealTorus Γ)
    (hr : DualProjection p r) (t : RealTorus Γ) (y : Λ)
    {g : RealTorus Γ → ℂ} (hg : g ∈ phaseSpan Γ) :
    (fun ν => phase y ν * g (t + r ν)) ∈ phaseSpan Λ := by
  unfold phaseSpan at hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨x, rfl⟩ := hg
    have he : (fun ν => phase y ν * phase x (t + r ν)) = phase x t • phase (y + p x) := by
      funext ν
      rw [phase_add, hr, Pi.smul_apply, smul_eq_mul]
      simp only [phase, AddSubgroup.coe_add, map_add, Complex.ofReal_add, add_mul, Complex.exp_add]
      ring
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  | zero => simp only [Pi.zero_apply, mul_zero]; exact Submodule.zero_mem _
  | add g f _ _ hg hf =>
    simp only [Pi.add_apply, mul_add]
    exact (phaseSpan Λ).add_mem hg hf
  | smul c g _ hg =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (phase y _) c]
    exact (phaseSpan Λ).smul_mem c hg

private theorem polynomial_mem {V : Type} (O : InducedOrbit.{v,0,0} Λ V) {a : V → ℂ}
    (ha : O.Polynomial a) : (fun ν => a (O.induce ν)) ∈ phaseSpan O.lattice := by
  obtain ⟨c, hc, h⟩ := ha
  have he : (fun ν => a (O.induce ν)) = ∑ x ∈ hc.toFinset, c x • phase x := by
    funext ν
    rw [h, Finset.sum_apply, finsum_eq_sum_of_support_subset _ (s := hc.toFinset)]
    · simp only [Pi.smul_apply, smul_eq_mul]
    · intro x hx
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact fun h0 => hx (by simp [show c x = 0 from h0])
  rw [he]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self x))

variable {J : Type} (D : J → TemperedInducingFamily.{u} M)

private theorem transfer_polynomial (a : Distribution (rationalPoints M.G) →ₗ[ℂ] ℂ)
    (ha : ∀ j, (fun ν => a ((D j).ambient ν).trace) ∈ phaseSpan (D j).lattice)
    {g : RealTorus Γ → Distribution (rationalPoints M.G)} (hg : g ∈ inducedFamilySpan D Γ) :
    (fun ν => a (g ν)) ∈ phaseSpan Γ := by
  unfold inducedFamilySpan at hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨j, t, p, r, y, hr, rfl⟩ := hg
    simp only [map_smul, smul_eq_mul]
    exact phase_pull p r hr t y (ha j)
  | zero => simp only [Pi.zero_apply, map_zero]; exact Submodule.zero_mem _
  | add g f _ _ hg hf =>
    simp only [Pi.add_apply, map_add]
    exact (phaseSpan Γ).add_mem hg hf
  | smul c g _ hg =>
    simp only [Pi.smul_apply, map_smul]
    exact (phaseSpan Γ).smul_mem c hg

/-- The induced orbit with the monomial for the image of the Levi origin. -/
abbrev orbit (R : TemperedInducingFamily.{u} M) :
    InducedOrbit.{v,0,0} Λ (traceSpan.{u} M e) where
  space := R.space
  lattice := R.lattice
  full := R.full
  q := projectLinear R.Q R.d e
  pull := (dual_exists (projectLinear R.Q R.d e) R.full).choose
  dual := (dual_exists (projectLinear R.Q R.d e) R.full).choose_spec
  induce ν := phase (offset_exists e R.Q R.d).choose ν • traceVector e (R.ambient ν) 0

/-- The original induction data realize this orbit as a one-term virtual induction. -/
def source (R : TemperedInducingFamily.{u} M) : OrbitSource e (orbit e R) where
  N := R.N
  character := R.character
  Q := R.Q
  d := R.d
  projection := rfl
  y := (offset_exists e R.Q R.d).choose
  offset := (offset_exists e R.Q R.d).choose_spec
  n := 1
  τ _ := R.τ
  c _ := 1
  action _ := R.action
  induces _ := R.induces
  formula ν := by
    change (phase _ ν • traceVector e (R.ambient ν) 0).val = _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul,
      Submodule.coe_smul_of_tower, traceVector, traceAt_zero]
    exact congrArg (fun t => phase (offset_exists e R.Q R.d).choose ν • t) (R.realizes ν)

private theorem unweighted (R : TemperedInducingFamily.{u} M) (ν : RealTorus R.lattice) :
    traceVector e (R.ambient ν) 0 =
      phase (-(source e R).y) ν • (orbit e R).induce ν := by
  change _ = phase (-(source e R).y) ν • (phase (source e R).y ν • traceVector e (R.ambient ν) 0)
  rw [smul_smul, phase_cancel, one_smul]

private theorem polynomial_ambient (R : TemperedInducingFamily.{u} M)
    (a : traceSpan.{u} M e →ₗ[ℂ] ℂ) (ha : (orbit e R).Polynomial a)
    (b : Distribution (rationalPoints M.G) →ₗ[ℂ] ℂ)
    (hb : b.comp (traceSpan.{u} M e).subtype = a) :
    (fun ν => b (R.ambient ν).trace) ∈ phaseSpan R.lattice := by
  have hp := phase_pull (.id _) (.id _) (fun _ _ => rfl) 0 (-(source e R).y)
    (polynomial_mem (orbit e R) ha)
  simp only [AddMonoidHom.id_apply, zero_add] at hp
  have he : (fun ν => b (R.ambient ν).trace) =
      fun ν => phase (-(source e R).y) ν * a ((orbit e R).induce ν) := by
    funext ν
    rw [← traceAt_zero e]
    change b.comp (traceSpan.{u} M e).subtype (traceVector e (R.ambient ν) 0) = _
    rw [hb, unweighted, map_smul, smul_eq_mul]
  rw [he]
  exact hp

private theorem trace_top (K : Submodule ℂ (traceSpan.{u} M e))
    (h : ∀ (τ : TemperedOmega.{u} M) s, traceVector e τ s ∈ K) : K = ⊤ := by
  apply top_unique
  rintro ⟨x, hx⟩ hx'
  clear hx'
  unfold traceSpan at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨τ, t⟩, rfl⟩ := hx
    exact h τ t
  | zero => exact K.zero_mem
  | add x y hx hy ihx ihy => exact K.add_mem ihx ihy
  | smul c x hx ih => exact K.smul_mem c ih

private theorem orbit_invariant (A : J → InducedOrbit.{v,0,0} Λ (traceSpan.{u} M e))
    (S : ∀ j, OrbitSource e (A j)) (s : RealTorus Λ) :
    let K := Submodule.span ℂ {x | ∃ j ν, x = (A j).induce ν}
    K ≤ K.comap (shift e s) := by
  intro K
  apply Submodule.span_le.mpr
  rintro _ ⟨j, ν, rfl⟩
  change shift e s ((A j).induce ν) ∈ K
  rw [shift_induce e _ (S j)]
  exact Submodule.subset_span ⟨j, _, rfl⟩

private theorem trace_mem_of_span (K : Submodule ℂ (traceSpan.{u} M e))
    (h : ∀ j ν, traceVector e ((D j).ambient ν) 0 ∈ K) (τ : TemperedOmega.{u} M)
    (hτ : τ.trace ∈ Submodule.span ℂ {x | ∃ j ν, x = ((D j).ambient ν).trace}) :
    traceVector e τ 0 ∈ K := by
  have h0 : Submodule.span ℂ {x | ∃ j ν, x = ((D j).ambient ν).trace} ≤
      K.map (traceSpan.{u} M e).subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, ν, rfl⟩
    exact ⟨_, h j ν, traceAt_zero e _⟩
  obtain ⟨z, hz, he⟩ := h0 hτ
  have hze : z = traceVector e τ 0 := Subtype.ext (he.trans (traceAt_zero e τ).symm)
  exact hze ▸ hz

private theorem stable_top (K : Submodule ℂ (traceSpan.{u} M e))
    (T : RealTorus Λ → Module.End ℂ (traceSpan.{u} M e))
    (hT : ∀ s τ t, T s (traceVector e τ t) = traceVector e τ (t + s))
    (hi : ∀ s, K ≤ K.comap (T s))
    (h : ∀ τ : TemperedOmega.{u} M, traceVector e τ 0 ∈ K) : K = ⊤ := by
  apply trace_top e K
  intro τ s
  have ht := Submodule.mem_comap.mp (hi s (h τ))
  rw [hT, zero_add] at ht
  exact ht

private theorem orbit_base (j : J) (ν : RealTorus (D j).lattice) :
    traceVector e ((D j).ambient ν) 0 ∈
      Submodule.span ℂ {x | ∃ i t, x = (orbit e (D i)).induce t} := by
  rw [unweighted]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, ν, rfl⟩)

private theorem orbit_spans (hD : ∀ τ : TemperedOmega.{u} M, τ.trace ∈ Submodule.span ℂ
      {x | ∃ j ν, x = ((D j).ambient ν).trace}) :
    Submodule.span ℂ {x | ∃ j ν, x = (orbit e (D j)).induce ν} = ⊤ := by
  apply stable_top e _ (shift e) (shift_traceVector e)
    (orbit_invariant e (fun j => orbit e (D j)) (fun j => source e (D j)))
  exact fun τ => trace_mem_of_span e D _ (orbit_base e D) τ (hD τ)

private theorem orbit_finite (H : CompactOpenSubgroup (rationalPoints M.G))
    (h : ∃ A : Finset J, ∀ j ∉ A, ∀ ν, ∀ v : ((D j).ambient ν).π,
          (∀ h : H.toSubgroup, ((D j).ambient ν).π.representation h.val v = v) → v = 0) :
    ∃ A : Finset J, ∀ j ∉ A, ∀ ν, (orbit e (D j)).induce ν ∈ withoutFixed e H := by
  obtain ⟨A, hA⟩ := h
  exact ⟨A, fun j hj ν => (withoutFixed e H).smul_mem _
    (Submodule.subset_span ⟨(D j).ambient ν, 0, rfl, hA j hj ν⟩)⟩

variable [CharZero F]

private theorem orbit_image (hU : UniformTraceImageStatement.{u}) (hM : AdmissibleCharacter M)
    (hD : OnInductions.{u} M (fun Γ g => g ∈ inducedFamilySpan D Γ))
    (hK : Submodule.span ℂ {x | ∃ j ν, x = (orbit e (D j)).induce ν} = ⊤)
    (H : CompactOpenSubgroup (rationalPoints M.G)) :
    ∃ U : CompactOpenSubgroup (rationalPoints M.G), ∀ a : traceSpan.{u} M e →ₗ[ℂ] ℂ,
      (∀ x ∈ withoutFixed e H, a x = 0) → (∀ j, (orbit e (D j)).Polynomial a) →
      ∃ f : SchwartzBruhat (rationalPoints M.G), IsBiInvariant U.toSubgroup f ∧
        ∀ x, x.val f = a x := by
  obtain ⟨U, hu⟩ := hU M hM H
  refine ⟨U, ?_⟩
  intro a ha hp
  obtain ⟨b, hb⟩ := LinearMap.exists_extend a
  have hz (τ : TemperedOmega.{u} M)
      (hτ : ∀ v : τ.π, (∀ h : H.toSubgroup, τ.π.representation h.val v = v) → v = 0) :
      b τ.trace = 0 := by
    rw [← traceAt_zero e]
    change b.comp (traceSpan.{u} M e).subtype (traceVector e τ 0) = 0
    rw [hb]
    exact ha _ (Submodule.subset_span ⟨τ, 0, rfl, hτ⟩)
  have hpoly : OnInductions.{u} M (fun Γ g => (fun ν => b (g ν)) ∈ phaseSpan Γ) := by
    intro N Q hN B _ _ Γ d hd τ hτ R P hR hP
    exact transfer_polynomial D b (fun j => polynomial_ambient e (D j) a (hp j) b hb)
      (hD Q hN d hd τ hτ R P hR hP)
  obtain ⟨f, hf, he⟩ := hu b hz hpoly
  refine ⟨f, hf, ?_⟩
  intro x
  have h : x ∈ Submodule.span ℂ {z | ∃ j ν, z = (orbit e (D j)).induce ν} := by
    rw [hK]; trivial
  rw [← hb]
  change x.val f = b x.val
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, ν, rfl⟩ := hx
    change (phase (source e (D j)).y ν • ((D j).ambient ν).traceAt e 0) f =
      b (phase (source e (D j)).y ν • ((D j).ambient ν).traceAt e 0)
    rw [traceAt_zero, map_smul, LinearMap.smul_apply, he]
  | zero => simp
  | add x y _ _ hx hy => rw [Submodule.coe_add, LinearMap.add_apply, map_add, hx, hy]
  | smul c x _ hx => rw [Submodule.coe_smul_of_tower, LinearMap.smul_apply, map_smul, hx]

/-- Construct a trace model whose source Levis contain a common maximal split torus. -/
theorem assemble (hU : UniformTraceImageStatement.{u}) (hI : InductionGenerationStatement.{u})
    (hM : AdmissibleCharacter M) :
    ∃ (O : TraceOrbits.{u,v} e) (T : CommGroupScheme (Spec (CommRingCat.of F)))
      (i : T.toGrp ⟶ M.G), IsMaximalSplitTorus i ∧ ∀ j, ∃ f : T.toGrp ⟶ (O.source j).N.G,
        f ≫ (O.source j).Q.L.levi ≫ (O.source j).Q.L.incl = i := by
  obtain ⟨J, A, ⟨T, i, hi, hf⟩, hfin, hspan, hind⟩ := hI M hM
  have hK := orbit_spans e A hspan
  let O : TraceOrbits.{u,v} e := {
    T := J
    orbit := fun j => orbit e (A j)
    source := fun j => source e (A j)
    spans := hK
    finite := fun H => orbit_finite e A H (hfin H)
    image := orbit_image e A hU hM hind hK }
  exact ⟨O, T, i, hi, hf⟩

/-- Passage from the uniform image and simultaneous generation statements to virtual traces. -/
theorem traceOrbits_of_induction (hU : UniformTraceImageStatement.{u})
    (hI : InductionGenerationStatement.{u}) : TraceOrbitsStatement.{u,v} := by
  intro F _ _ _ _ _ M E _ _ Λ e _ hM
  obtain ⟨O, _⟩ := assemble e hU hI hM
  refine ⟨⟨O⟩, ⟨shift e, shift_traceVector e, shift_unique e⟩, ?_⟩
  intro T hT O S ν s
  rw [shift_unique e T hT]
  exact shift_induce e O S ν s

end TraceOrbitReduction
end Langlands.Stabilization.Local.WeightedPadic
