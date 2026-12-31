import Langlands.Stabilization.Local.WeightedPadic.StageCompression
import Langlands.Stabilization.Local.WeightedPadic.DescentFromBlocksProof
import Langlands.Stabilization.Local.WeightedPadic.TwistedInductionProof
import Langlands.Stabilization.Local.WeightedPadic.CompositeRadicalProof
import Langlands.LinearAlgebra.GMFamilyCoarseFamilies

/-! # Identification of fixed spaces and restriction of chamber traces -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj ContDiff

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily HarmonicAnalysis
open WeightedReal.RegularWeight TraceFormula.Ordinary.WeightedCharacter
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v w r

namespace StageOperators

variable {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {a b : Submodule ℝ B}

private theorem product_unit {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {K : Finset B → Type} [∀ S, NormedAddCommGroup (K S)]
    [∀ S, NormedSpace ℂ (K S)] {J : ∀ S, StrongDual ℝ a → H →L[ℂ] K S}
    {O : ∀ S, StrongDual ℝ a → K S →L[ℂ] H}
    (h : RegularData R a J O) {T : Finset B} (hT : T ∈ parabolics R a) :
    ∀ᶠ ℓ in 𝓝 (0 : StrongDual ℝ a), IsUnit (product a J O T ℓ) := by
  have := FiniteDimensional.complete ℂ H
  obtain ⟨hf, hg⟩ := h.smooth.self_of_nhds T hT
  have hcont : ContDiffAt ℝ ∞ (product a J O T) 0 :=
    ((ContinuousLinearMap.compL ℂ H (K T) H).bilinearRestrictScalars ℝ).isBoundedBilinearMap.contDiff
      |>.comp₂_contDiffAt hg hf
  exact hcont.continuousAt.eventually (Units.isOpen.eventually_mem (h.base T hT).2)

private theorem ratio_apply {H V : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (i : H ≃ₗ[ℂ] V) {c : ℂ}
    {A A' : H →L[ℂ] H} {D D' : V →L[ℂ] V}
    (ha : IsUnit A') (hd : IsUnit D') (h : ∀ x, i (A x) = c • D (i x))
    (h' : ∀ x, i (A' x) = c • D' (i x)) (x : H) :
    i ((A * Ring.inverse A') x) = (D * Ring.inverse D') (i x) := by
  obtain ⟨y, hy⟩ : ∃ y, A' y = x := by
    refine ⟨Ring.inverse A' x, ?_⟩
    exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ ha) x
  subst x
  rw [h', map_smul, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
    mul_assoc, Ring.inverse_mul_cancel _ ha, mul_one, mul_assoc, Ring.inverse_mul_cancel _ hd,
    mul_one, h]

private theorem forward_apply {H V K K' : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup K] [NormedSpace ℂ K]
    [NormedAddCommGroup K'] [NormedSpace ℂ K'] (i : H ≃ₗ[ℂ] V) (j : K →L[ℂ] K')
    {c : ℂ} (hc : c ≠ 0) {A A' : H →L[ℂ] K} {D D' : V →L[ℂ] K'}
    (ha : A.IsInvertible) (hd : D.IsInvertible) (h : ∀ x, j (A x) = c • D (i x))
    (h' : ∀ x, j (A' x) = c • D' (i x)) (x : H) :
    i (A.inverse (A' x)) = D.inverse (D' (i x)) := by
  apply hd.injective
  rw [hd.self_apply_inverse]
  rw [← inv_smul_smul₀ hc (D (i (A.inverse (A' x)))), ← h, ha.self_apply_inverse, h',
    inv_smul_smul₀ hc]

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M N : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
  {L : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ}
  {Q : SourceLevi M N} {d : Weighted.HeightImage N.α ≃+ Γ}
  {C : RationalChambers L e R b} {G : DescentGeometry C Q d}
  {τ : TemperedOmega.{u} N} {π : TemperedOmega.{u} M} {ν : RealTorus Γ}
  {W : C.Block π} {V : G.A.Block τ} {i : W.H ≃ₗ[ℂ] V.H}

private theorem extend_tendsto (b a : Submodule ℝ B) :
    Tendsto (extendParam b a) (𝓝 0) (𝓝 0) := by
  rw [← coe_extendParamL]
  simpa only [map_zero] using (extendParamL b a).continuous.tendsto 0

set_option maxHeartbeats 900000 in
theorem chamber_germ (h : StageOperators G ν W V i)
    (hw : RegularData R b (W.J 0) (W.opp 0)) (hv : RegularData R G.a (V.J ν) (V.opp ν))
    (T : Finset B) (hT : T ∈ parabolics R b) :
    ∃ U ∈ parabolics R G.a, T ⊆ U ∧ ∀ᶠ ℓ in 𝓝 (0 : StrongDual ℝ b), ∀ x,
      i (chamber b (W.J 0) (W.opp 0) T ℓ x) =
        chamber G.a (V.J ν) (V.opp ν) U (extendParam b G.a ℓ) (i x) := by
  obtain ⟨U, hU, hsub, j, c, c', hc, -, hj⟩ := h T hT
  have ht : Tendsto (fun ℓ : StrongDual ℝ b => (2 : ℝ)⁻¹ • ℓ) (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero, id_eq] using
      (tendsto_id (α := StrongDual ℝ b) (x := 𝓝 0)).const_smul (2 : ℝ)⁻¹
  have hp : ∀ᶠ ℓ in 𝓝 (0 : StrongDual ℝ b), ∀ x,
      i (product b (W.J 0) (W.opp 0) T ℓ x) =
      (c' * c) • product G.a (V.J ν) (V.opp ν) U (extendParam b G.a ℓ) (i x) := by
    filter_upwards [hj] with ℓ hl
    intro x
    simp only [product, ContinuousLinearMap.comp_apply, hl.2, hl.1, map_smul, mul_smul]
  have h0 := hj.self_of_nhds.1
  have h0' := hp.self_of_nhds
  rw [← coe_extendParamL, map_zero] at h0 h0'
  refine ⟨U, hU, hsub, ?_⟩
  filter_upwards [hj, ht.eventually hp, ht.eventually (product_unit hw hT),
    ht.eventually ((extend_tendsto b G.a).eventually (product_unit hv hU))] with ℓ hl hp' hu hu'
  intro x
  have hf := forward_apply i j hc (hw.base T hT).1 (hv.base U hU).1 h0 hl.1 x
  have hr := ratio_apply i hu hu' h0' hp'
  simp only [chamber, mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
    ← coe_extendParamL, map_smul] at hr hf ⊢
  rw [hr, hf]

set_option maxHeartbeats 1000000 in
theorem compares {f : SchwartzBruhat (rationalPoints X.G)}
    (A : G.A.Compression τ ν f) (T : C.Compression π 0 f) (i : T.D.H ≃ₗ[ℂ] A.D.H)
    (hi : ∀ x, i (T.testOp x) = A.testOp (i x)) (hA : ν ∈ A.S) (hT : 0 ∈ T.S)
    (h : StageOperators G ν T.D A.D i) : T.Compares (inducedFamily R b G.a A.raw) := by
  obtain ⟨g, hg, he⟩ := A.raw_germ hA
  apply T.compares_of_raw hT
  rw [eventually_all_finset]
  intro P hP
  obtain ⟨U, hU, hu, hc⟩ := h.chamber_germ (T.block.2.2.2.2.2.2.2.2 _ hT).1
    (A.block.2.2.2.2.2.2.2.2 _ hA).1 P hP
  filter_upwards [(extend_tendsto b G.a).eventually he, hc] with ℓ hℓ hcomp
  have eq : inducedFamily R b G.a A.raw P ℓ = inducedFamily R b G.a g P ℓ := by
    unfold inducedFamily
    split
    · next ht => exact hℓ _ ht.choose_spec.1
    · rfl
  rw [eq, inducedFamily_eq_of_extension C.A.roots G.le hg hP hU hu, ← hℓ U hU]
  unfold RationalChambers.Compression.raw WeightedReal.weightedBlock
  rw [← LinearMap.trace_conj' ((chamber b (T.D.J 0) (T.D.opp 0) P ℓ).comp T.testOp).toLinearMap i]
  congr 1
  ext y
  obtain ⟨x, rfl⟩ := i.surjective y
  change chamber G.a (A.D.J ν) (A.D.opp ν) U (extendParam b G.a ℓ) (A.testOp (i x)) =
    i (chamber b (T.D.J 0) (T.D.opp 0) P ℓ (T.testOp (i.symm (i x))))
  rw [i.symm_apply_apply, hcomp, hi]

end StageOperators

namespace StageCompression

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M N : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
  {L : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ}
  {Q : SourceLevi M N} {d : Weighted.HeightImage N.α ≃+ Γ}
  {P : SourceLevi X N} {τ : TemperedOmega.{u} N} {π : TemperedOmega.{u} M}
  {ν : RealTorus Γ} {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [FiniteDimensional ℝ B] {R : Finset B} {b : Submodule ℝ B} {C : RationalChambers L e R b}
  {G : DescentGeometry C Q d}

omit [CharZero F] in
theorem composite (G : DescentGeometry C Q d) (T : ↥(parabolics R b))
    (U : ↥(parabolics R G.a)) : SameComposite (G.A.chart U) (C.chart T) Q := by
  constructor
  · change (G.A.A.parabolic U).levi ≫ (G.A.A.parabolic U).incl =
      (Q.L.levi ≫ Q.L.incl) ≫ (C.A.parabolic T).levi ≫ (C.A.parabolic T).incl
    rw [G.A.inclusions, C.inclusions, G.composite.1]
  · intro n
    change (G.A.A.parabolic U).chart.j n = (C.A.parabolic T).chart.j (Q.L.chart.j n)
    rw [G.A.origins, C.origins, G.composite.2]

private theorem mem_range {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {K : OpenSubgroup (rationalPoints X.G)} {p : H →ₗ[ℂ] sections L e π 0}
    (hp : FixedBlock L e π K p) (hk : K.toSubgroup ≤ L.L.chart.K)
    (hΛ : FullLattice Λ) (hX : AdmissibleCharacter X)
    {R₀ I} (hR : SameRestriction L e π R₀) (hI : Induces L e π R₀ I)
    (s : RealTorus Λ) (f : sections L e π 0) :
    f ∈ LinearMap.range p ↔ ∀ k : K, I.ρ s k.val f = f := by
  obtain ⟨hu, hi⟩ := twistedInduction.{u,v,0} L e π hX hΛ
  have hK := ((hi R₀ hR).2 I hI).2.2.1
  have hz (x : sections L e π 0) : R₀ 0 x = x := by
    have he := hu.unique (y₁ := fun t => (R₀ 0).trans (R₀ t))
      (fun t v k h => (hR t (R₀ 0 v) k h).trans (hR 0 v k h)) hR
    exact (R₀ 0).injective (congrArg (fun T => T 0 x) he)
  have he (k : K) (x : rationalPoints X.G) :
      (I.ρ s k.val f).val x = f.val (x * k.val) := by
    rw [hK _ _ (hk k.property)]
    simpa only [hz] using hI.1 0 k.val f x
  rw [hp.2]
  constructor
  · intro h k
    exact Subtype.ext (funext fun x => (he k x).trans (h x k))
  · intro h x k
    rw [← he, h]

set_option maxHeartbeats 800000 in
/-- Restrict the section equivalence to the full fixed spaces in the two pictures. -/
theorem fixed {H V : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {K : OpenSubgroup (rationalPoints X.G)} {p : H →ₗ[ℂ] sections L e π 0}
    {q : V →ₗ[ℂ] sections P d τ 0} (hp : FixedBlock L e π K p) (hq : FixedBlock P d τ K q)
    (hk : K.toSubgroup ≤ L.L.chart.K) (hk' : K.toSubgroup ≤ P.L.chart.K)
    (hΛ : FullLattice Λ) (hΓ : FullLattice Γ) (hX : AdmissibleCharacter X)
    {R₁ I₁ R₂ I₂} (hR₁ : SameRestriction L e π R₁) (hI₁ : Induces L e π R₁ I₁)
    (hR₂ : SameRestriction P d τ R₂) (hI₂ : Induces P d τ R₂ I₂)
    (J : sections L e π 0 ≃ₗ[ℂ] sections P d τ 0)
    (hJ : ∀ g f, J (I₁.ρ 0 g f) = I₂.ρ ν g (J f)) :
    ∃ i : H ≃ₗ[ℂ] V, ∀ x, q (i x) = J (p x) := by
  have hr (f : sections L e π 0) : f ∈ LinearMap.range p ↔ J f ∈ LinearMap.range q := by
    rw [mem_range hp hk hΛ hX hR₁ hI₁ 0, mem_range hq hk' hΓ hX hR₂ hI₂ ν]
    simp only [← hJ, J.injective.eq_iff]
  choose a ha using (show ∀ x, ∃ y, q y = J (p x) from fun x => (hr _).mp ⟨x, rfl⟩)
  let i : H →ₗ[ℂ] V :=
    { toFun := a
      map_add' := fun x y => hq.1 (by simp only [ha, map_add])
      map_smul' := fun c x => hq.1 (by simp only [ha, map_smul, RingHom.id_apply]) }
  have hi : Function.Bijective i := by
    constructor
    · intro x y h
      exact hp.1 (J.injective ((ha x).symm.trans ((congrArg q h).trans (ha y))))
    · intro y
      obtain ⟨f, hf⟩ := J.surjective (q y)
      obtain ⟨x, hx⟩ := (hr f).mpr ⟨y, hf.symm⟩
      exact ⟨x, hq.1 ((ha x).trans ((congrArg J hx).trans hf))⟩
  exact ⟨LinearEquiv.ofBijective i hi, ha⟩

end StageCompression

set_option maxHeartbeats 1200000 in
theorem stageCompression : StageCompressionStatement.{u,v,w,r} := by
  intro F _ _ _ _ _ X M N L Q E _ _ Λ D _ _ Γ e d B _ _ _ R b C G τ π ν m
    hΛ hΓ hX f A W S hW
  obtain ⟨u₁, i₁⟩ := twistedInduction.{u,v,0} C.baseChart e π hX hΛ
  obtain ⟨u₂, i₂⟩ := twistedInduction.{u,w,0} G.A.baseChart d τ hX hΓ
  obtain ⟨R₁, hR₁⟩ := u₁.exists
  obtain ⟨I₁, hI₁⟩ := (i₁ _ hR₁).1.exists
  obtain ⟨R₂, hR₂⟩ := u₂.exists
  obtain ⟨I₂, hI₂⟩ := (i₂ _ hR₂).1.exists
  have hc := StageCompression.composite G C.A.base G.A.A.base
  obtain ⟨hu, hp⟩ := (compositeRadical hc G.base).2
  have hn := StageNormalization.of_roots e d ν hu hp
  obtain ⟨J, hJ, ht, _, hf⟩ := twistedStages m hc G.base hn R₁ I₁ R₂ I₂ hI₁ hI₂
  obtain ⟨i, hi⟩ := StageCompression.fixed hW.2.1 A.block.2.1 hW.1 A.block.1 hΛ hΓ hX
    hR₁ hI₁ hR₂ hI₂ J ht
  let U := i.symm.toLinearMap.comp (A.U.comp J.toLinearMap)
  have hfac : ∀ R₀ I, SameRestriction C.baseChart e π R₀ → Induces C.baseChart e π R₀ I →
      (I.integrated X.D.dg 0 f).val = W.incl.comp U := by
    intro R₀ I hR hI
    have h₁ := u₁.unique hR hR₁
    subst R₀
    have h₂ := (i₁ _ hR₁).1.unique hI hI₁
    subst I
    apply LinearMap.ext
    intro x
    have h := DFunLike.congr_fun (hf f) (J x)
    rw [A.factors R₂ I₂ hR₂ hI₂] at h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, J.symm_apply_apply] at h
    apply J.injective
    rw [LinearMap.comp_apply, ← hi]
    exact h.symm.trans (by simp [U])
  have htest (x : W.H) : i (U (W.incl x)) = A.testOp (i x) := by
    change i (i.symm (A.U (J (W.incl x)))) = A.U (A.D.incl (i x))
    rw [hi, i.apply_symm_apply]
  refine ⟨i, U, hfac, ?_, htest, fun ha hw h => ?_⟩
  · intro x k hk
    have hk' : k ∈ G.A.baseChart.L.chart.K := by
      rw [RationalChambers.baseChart, G.compact]
      exact hk
    rw [hi, ← hR₂ ν _ k hk', hJ, hR₁ 0 _ k hk]
  · exact StageOperators.compares A ⟨A.level, W, S, hW, U, hfac⟩ i htest ha hw h

end Langlands.Stabilization.Local.WeightedPadic
