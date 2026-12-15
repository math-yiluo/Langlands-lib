import Langlands.Covering.KazhdanPatterson.KPFixedCentreFiniteTrace

/-! # Spherical convolution of a full product at an unchanged level -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis Hecke Hecke.HeckeAlgebra
open Analysis.OperatorIdeals TraceFormula.RestrictedTensor
open scoped CompactlySupported RestrictedProduct Classical

/-- Left convolution by a Hecke corner, allowing a factor supported only modulo centre. -/
def kpCornerConvolution {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (J : OpenSubgroup G) (hJ : IsCompact (J : Set G)) (a : Corner μ J hJ) (b : G → ℂ) (y : G) : ℂ :=
  ∫ x, a x * b (x⁻¹ * y) ∂μ

private theorem small_trace {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hd : Module.finrank ℂ V ≤ 1) (a : Module.End ℂ V) :
    a = LinearMap.trace ℂ V a • (1 : Module.End ℂ V) := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℂ V) with h | h
  · have : Subsingleton V := Module.finrank_zero_iff.mp h
    exact Subsingleton.elim _ _
  have he := le_antisymm hd h
  obtain ⟨c,hc,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one he a
  rw [hc, map_smul, LinearMap.trace_id, he]
  simp
  rfl

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  {K : ∀ i, Subgroup (G i)} {H : Type*} [Group H] [TopologicalSpace H]
  {p : (Πʳ i, [G i, K i]) →* H} [IsTopologicalGroup H] [T2Space H]
  [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} {t s : KPTraceCentralTest Γ} {f f' : ∀ i, G i → ℂ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R : H →* (E →L[ℂ] E)} {dg : Measure H} {v : ℂ}
variable [t.μ.IsHaarMeasure] [DiscreteTopology (Γ.subgroupOf (Subgroup.center H))]
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
  (hc : ∀ y, Continuous fun g => R g y)
  (hΓ : ∀ z : Subgroup.center H, z.val ∈ Γ → ∀ y, R z.val y = y)
  (hsur : Function.Surjective p)
variable (hp : Continuous p) (hn : ∀ g y, ‖R g y‖ = ‖y‖)
  (i : ι) [IsTopologicalGroup (G i)] [T2Space (G i)] [LocallyCompactSpace (G i)]
  [SecondCountableTopology (G i)] [MeasurableSpace (G i)] [BorelSpace (G i)]
  [TotallyDisconnectedSpace (G i)] (μ : Measure (G i)) [μ.IsHaarMeasure]
  (J : OpenSubgroup (G i)) (hJ : IsCompact (J : Set (G i)))

omit [T2Space (G i)] [LocallyCompactSpace (G i)] [SecondCountableTopology (G i)]
  [TotallyDisconnectedSpace (G i)] in
theorem kpCornerConvolution_one (b : G i → ℂ) (hb : ∀ k : J, ∀ x, b ((k : G i) * x) = b x) :
    kpCornerConvolution μ J hJ 1 b = b := by
  funext y
  change (∫ x, normalizedIndicator μ J hJ x * b (x⁻¹ * y) ∂μ) = b y
  have he : (∫ x in (J : Set (G i)), b (x⁻¹ * y) ∂μ) = (μ.real (J : Set (G i)) : ℂ) * b y := by
    rw [← Complex.real_smul, ← setIntegral_const]
    exact setIntegral_congr_fun J.isOpen.measurableSet fun x hx => hb ⟨x⁻¹, J.inv_mem hx⟩ y
  calc
    _ = (μ.real (J : Set (G i)) : ℂ)⁻¹ * ∫ x in (J : Set (G i)), b (x⁻¹ * y) ∂μ := by
      rw [← integral_const_mul, ← integral_indicator J.isOpen.measurableSet]
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : x ∈ J <;> simp [normalizedIndicator_apply, hx]
    _ = _ := by rw [he, ← mul_assoc, inv_mul_cancel₀ (compactOpen_complex_mass_ne_zero μ J hJ), one_mul]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (G i) V} (hρ : IsAdmissible ρ)
  (hsep : OccurrencesSeparate R (p.comp (RestrictedProduct.mulSingleMonoidHom K i)) ρ)
  (hd : Module.finrank ℂ (fixedVectors ρ J.toSubgroup) ≤ 1)

include hsep hd in
omit [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] in
theorem kpInsertedOperator_spherical (a : Corner μ J hJ) :
    kpInsertedOperator hp i μ J hJ R hn hc a =
      Character.distribution μ ρ hρ (Character.cornerTestFunction μ J hJ a) •
        kpInsertedOperator hp i μ J hJ R hn hc 1 := by
  let := hρ.2 J
  rw [Character.distribution_cornerTestFunction]
  let P := cornerAction μ ρ hρ.1 J hJ
  let L := kpInsertedOperator hp i μ J hJ R hn hc
  have h : IsKPLevelAction P L := kpCornerOperator_level μ J hJ R _ hn _ hρ.1 hsep
  let c := LinearMap.trace ℂ _ (P a)
  change L a = c • L 1
  have hz : L (a + (-c) • (1 : Corner μ J hJ)) = 0 := by
    apply h.ker
    rw [neg_smul, ← sub_eq_add_neg, map_sub, map_smul, map_one, sub_eq_zero]
    exact small_trace hd (P a)
  rw [h.add, h.smul, neg_smul, ← sub_eq_add_neg, sub_eq_zero] at hz
  exact hz

include hc hn hp hsur hΓ in
omit [TotallyDisconnectedSpace (G i)] in
theorem HasKPTestProduct.invariant_unit (ht : HasKPTestProduct p t.full f)
    (hf : ∀ k : J, ∀ x, f i ((k : G i) * x) = f i x)
    (T : E →L[ℂ] E) (hT : ∀ y, T y = ∫ g, t.cut g • R g y ∂dg) :
    kpInsertedOperator hp i μ J hJ R hn hc 1 ∘L T = T := by
  let w := Character.cornerTestFunction μ J hJ 1
  let a : C_c(G i, ℂ) := ⟨⟨w, w.continuous⟩, w.hasCompactSupport⟩
  ext y
  rw [ContinuousLinearMap.comp_apply, hT]
  exact (HasKPTestProduct.action hp i μ a (f' := f) (fun _ _ => rfl)
    (congrFun (kpCornerConvolution_one i μ J hJ _ hf).symm) hsur ht ht rfl rfl R hc hΓ dg y).symm

include hc hn hp hsur hΓ hsep hρ μ hJ in
theorem HasKPTestProduct.zero_of_no_fixed (ht : HasKPTestProduct p t.full f)
    (hf : ∀ k : J, ∀ x, f i ((k : G i) * x) = f i x)
    (hd₀ : Module.finrank ℂ (fixedVectors ρ J.toSubgroup) = 0)
    (T : E →L[ℂ] E) (hT : ∀ y, T y = ∫ g, t.cut g • R g y ∂dg) : T = 0 := by
  have h := ht.invariant_unit hc hΓ hsur hp hn i μ J hJ hf T hT
  rw [kpInsertedOperator_spherical hc hp hn i μ J hJ hρ hsep (by omega),
    Character.distribution_cornerTestFunction_of_finrank_eq_zero μ ρ hρ J hJ hd₀,
    zero_smul, ContinuousLinearMap.zero_comp] at h
  exact h.symm

include hc hn hp hsur hΓ hsep hρ μ hJ in
theorem HasKPTraceValue.zero_of_no_fixed (ht : HasKPTraceValue p t R dg f v)
    (hf : ∀ k : J, ∀ x, f i ((k : G i) * x) = f i x)
    (hd₀ : Module.finrank ℂ (fixedVectors ρ J.toSubgroup) = 0) : v = 0 := by
  obtain ⟨u,T,_,hm,hf',hT,_,rfl⟩ := ht
  have : u.μ.IsHaarMeasure := hm ▸ (inferInstance : t.μ.IsHaarMeasure)
  rw [hf'.zero_of_no_fixed hc hΓ hsur hp hn i μ J hJ hρ hsep hf hd₀ T hT, operatorTrace_zero]

include hc hn hp hsur hΓ hsep hd in
theorem isKPTraceChange_spherical (a : Corner μ J hJ) (b : G i → ℂ)
    (hb : ∀ k : J, ∀ x, b ((k : G i) * x) = b x) :
    IsKPTraceChange p t R dg i b (kpCornerConvolution μ J hJ a b)
      (Character.distribution μ ρ hρ (Character.cornerTestFunction μ J hJ a)) := by
  rintro f f' v rfl h1 hoff ⟨u,T,hu,hm,hf,hT,ht,rfl⟩
  have : u.μ.IsHaarMeasure := hm ▸ (inferInstance : t.μ.IsHaarMeasure)
  let w := Character.cornerTestFunction μ J hJ a
  let a' : C_c(G i, ℂ) := ⟨⟨w, w.continuous⟩, w.hasCompactSupport⟩
  let s := u.translate μ (kpTestInsertion hp i) a'
  let S := kpInsertedOperator hp i μ J hJ R hn hc a ∘L T
  have hs : HasKPTestProduct p s.full f' := hf.translate hp i μ a' hoff (congrFun h1)
  have hS (y : E) : S y = ∫ g, s.cut g • R g y ∂dg := by
    unfold S s
    rw [ContinuousLinearMap.comp_apply, hT, KPTraceCentralTest.translate_action _ _ _ _ dg R hc]
    rfl
  refine ⟨s,S,hu,hm,hs,hS,(operatorTrace_comp_comm _ T ht).1,?_⟩
  unfold S
  rw [kpInsertedOperator_spherical hc hp hn i μ J hJ hρ hsep hd, ContinuousLinearMap.smul_comp,
    hf.invariant_unit hc hΓ hsur hp hn i μ J hJ hb T hT, operatorTrace_smul _ _ ht]

end Langlands.KazhdanPatterson
