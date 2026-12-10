import Langlands.Covering.CentralCoverIntertwiningAbsoluteConvergence
import Langlands.Covering.CentralCoverEisensteinCompactAverage
import Langlands.Covering.CentralCoverIntertwiningRadicalInvariance

/-! # Compact averages of covering intertwining integrals

On a finite central covering, right averaging over a compact subgroup lying over the Iwasawa
maximal compact subgroup `K` commutes with the intertwining operator wherever the intertwining
integrand has an integrable majorant uniform on the compact set `x B`
(`coverRightCompactKernelAverage_intertwiningOperator`): the Iwasawa heights are right
`K`-invariant and the two integrals may be interchanged (Fubini). An integrable majorant uniform
on a neighbourhood of a parameter makes the intertwining integral continuous in the parameter
there (`continuousAt_intertwiningIntegral`). With the majorant of
`exists_coverIntertwiningIntegrand_majorant`, both hold on one region of regular parameters
(`exists_regular_compactAverage_intertwiningOperator`).
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Set Topology
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints

section Lift

variable {F : Type u} [Field F] [NumberField F] {G Q V : GroupScheme (Spec (CommRingCat.of F))}
  {E : Type v} [Group E] [TopologicalSpace E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}

/-- A lift of the image of `V(𝔸)` in the parabolic `Q`, restricted to the image of `V(𝔸)`
under `iV ≫ q`, is again a unipotent lift. -/
theorem IsUnipotentLift.comp_inclusion_adelicPointsRange (q : Q ⟶ G) (iV : V ⟶ Q)
    {jV : parabolicUnipotentImage F q iV →* E}
    (hjV : IsUnipotentLift π σ (parabolicUnipotentImage F q iV) jV) :
    IsUnipotentLift π σ (AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q)))
      (jV.comp (Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F q iV))) where
  continuous := hjV.continuous.comp (continuous_subtype_val.subtype_mk _)
  lift _ := hjV.lift _
  rational _ hu := hjV.rational _ hu

end Lift

section Interchange

variable {F : Type u} [Field F] [NumberField F]
  {G P U V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact p K) {iU : U ⟶ P} {j : V ⟶ G} [IsClosedImmersion j.hom.hom.left]
  (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jU : parabolicUnipotentImage F p iU →* E}
  {jV : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  (hjU : IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU)
  (hjV : IsUnipotentLift π σ (AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j)) jV)
  (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)

include hπ hσ hjU hjV hU in
/-- For a continuous `φ` left invariant under the lifted source radical, the intertwining
integrand is jointly continuous in a continuously varying point of the covering and the class
in the quotient. -/
theorem continuous_intertwiningIntegrand_comp {φ : E → ℂ} (hφc : Continuous φ)
    (hφ : ∀ n e, φ (jU n * e) = φ e) (lam : ComplexCharacterParameter F P)
    {T : Type*} [TopologicalSpace T] {g : T → E} (hg : Continuous g) :
    Continuous (fun z : T × LeftCosetSpace
        (intertwiningRationalSubgroup F p iU j (innerAdelicPoint F G w)) =>
      intertwiningIntegrand hK π σ iU j jV w φ lam (g z.1) z.2) := by
  refine (IsOpenQuotientMap.id.prodMap
    (LeftCosetSpace.isOpenQuotientMap_mk _)).isQuotientMap.continuous_iff.mpr ?_
  change Continuous (fun z : T × AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) =>
    intertwiningIntegrand hK π σ iU j jV w φ lam (g z.1) (LeftCosetSpace.mk _ z.2))
  have hfun : (fun z : T × AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) =>
      intertwiningIntegrand hK π σ iU j jV w φ lam (g z.1) (LeftCosetSpace.mk _ z.2)) =
      fun z => parameterTwist hK π φ lam ((σ (rationalInnerPoint F G w))⁻¹ * jV z.2 * g z.1) :=
    funext fun z => coverIntertwiningIntegrand_mk hK iU j w hπ hσ hjU hjV hU hφ lam _ _
  rw [hfun]
  have hTwist : Continuous (parameterTwist hK π φ lam) :=
    hφc.mul ((hK.continuous_heightPower lam).comp hπ.isCoveringMap.continuous)
  exact hTwist.comp ((continuous_const.mul (hjV.continuous.comp continuous_snd)).mul
    (hg.comp continuous_fst))

include hπ hσ hjU hjV hU in
/-- Right averaging over a compact subgroup lying over `K` commutes with the intertwining
integral at `x`, given an integrable majorant of the integrand uniform on `x B`. -/
theorem coverRightCompactKernelAverage_intertwiningIntegral {φ : E → ℂ} (hφc : Continuous φ)
    (hφ : ∀ n e, φ (jU n * e) = φ e)
    (B : Subgroup E) [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    (ν : Measure B) [IsFiniteMeasure ν] (hBK : ∀ k : B, π k ∈ K) (a : C(B, ℂ))
    (lam : ComplexCharacterParameter F P) (x : E)
    {b : LeftCosetSpace (intertwiningRationalSubgroup F p iU j (innerAdelicPoint F G w)) → ℝ}
    (hb : Integrable b (intertwiningMeasure F p iU j (innerAdelicPoint F G w)))
    (hbound : ∀ y, ∀ k : B,
      ‖intertwiningIntegrand hK π σ iU j jV w φ lam (x * k) y‖ ≤ b y) :
    coverRightCompactKernelAverage B ν a (intertwiningIntegral hK π σ iU j jV w φ lam) x =
      intertwiningIntegral hK π σ iU j jV w (coverRightCompactKernelAverage B ν a φ) lam x := by
  let Γ := intertwiningRationalSubgroup F p iU j (innerAdelicPoint F G w)
  let μI := intertwiningMeasure F p iU j (innerAdelicPoint F G w)
  have hclosed := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  let : PolishSpace (AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j)) :=
    hclosed.polishSpace
  let : BorelSpace (LeftCosetSpace Γ) := LeftCosetSpace.discreteQuotientBorelSpace Γ
    (isDiscrete_intertwiningRationalSubgroup F p iU j (innerAdelicPoint F G w))
  let : SFinite μI := by
    unfold μI intertwiningMeasure AdelicSubgroupPoints.normalizedHaarMeasure
      LeftCosetSpace.discreteQuotientMeasure LeftCosetSpace.quotientMeasure
    infer_instance
  let f (k : B) (y : LeftCosetSpace Γ) : ℂ :=
    a k * intertwiningIntegrand hK π σ iU j jV w φ lam (x * k) y
  have hf : Continuous (Function.uncurry f) :=
    (a.continuous.comp continuous_fst).mul (continuous_intertwiningIntegrand_comp hK w hπ hσ hjU
      hjV hU hφc hφ lam (continuous_const.mul continuous_subtype_val))
  have hprod : Integrable (Function.uncurry f) (ν.prod μI) := by
    refine ((a.continuous.norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).mul_prod hb).mono' hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    change ‖a z.1 * intertwiningIntegrand hK π σ iU j jV w φ lam (x * z.1) z.2‖ ≤
      ‖a z.1‖ * b z.2
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbound z.2 z.1) (norm_nonneg _)
  unfold coverRightCompactKernelAverage intertwiningIntegral
  calc
    _ = ∫ k, ∫ y, f k y ∂μI ∂ν :=
      integral_congr_ae (Filter.Eventually.of_forall fun k => (integral_const_mul _ _).symm)
    _ = ∫ y, ∫ k, f k y ∂ν ∂μI := integral_integral_swap hprod
    _ = _ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      change _ = parameterTwist hK π (coverRightCompactKernelAverage B ν a φ) lam
        ((σ (rationalInnerPoint F G w))⁻¹ * jV (Quotient.out y) * x)
      rw [← coverRightCompactKernelAverage_parameterTwist hK B ν hBK]
      unfold coverRightCompactKernelAverage
      refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
      simp only [f, intertwiningIntegrand, mul_assoc]

include hπ hσ hjU hjV hU in
/-- An integrable majorant of the intertwining integrand at `x`, uniform for the parameters in a
neighbourhood of `s₀`, makes the intertwining integral at `x` continuous at `s₀` in linear
coordinates. -/
theorem continuousAt_intertwiningIntegral {φ : E → ℂ} (hφc : Continuous φ)
    (hφ : ∀ n e, φ (jU n * e) = φ e) {n : ℕ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) (x : E) {s₀ : Fin n → ℂ}
    {Λ : Set (Fin n → ℂ)} (hΛ : Λ ∈ 𝓝 s₀)
    {b : LeftCosetSpace (intertwiningRationalSubgroup F p iU j (innerAdelicPoint F G w)) → ℝ}
    (hb : Integrable b (intertwiningMeasure F p iU j (innerAdelicPoint F G w)))
    (hbound : ∀ y, ∀ s ∈ Λ, ‖intertwiningIntegrand hK π σ iU j jV w φ (e s) x y‖ ≤ b y) :
    ContinuousAt (fun s => intertwiningIntegral hK π σ iU j jV w φ (e s) x) s₀ := by
  let Γ := intertwiningRationalSubgroup F p iU j (innerAdelicPoint F G w)
  have hclosed := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  let : PolishSpace (AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j)) :=
    hclosed.polishSpace
  let : BorelSpace (LeftCosetSpace Γ) := LeftCosetSpace.discreteQuotientBorelSpace Γ
    (isDiscrete_intertwiningRationalSubgroup F p iU j (innerAdelicPoint F G w))
  refine continuousAt_of_dominated ?_ ?_ hb ?_
  · refine Filter.Eventually.of_forall fun s => ?_
    exact ((continuous_intertwiningIntegrand_comp hK w hπ hσ hjU hjV hU hφc hφ (e s)
      (T := Unit) (g := fun _ => x) continuous_const).comp
        ((continuous_const : Continuous fun _ : LeftCosetSpace Γ => ()).prodMk
          continuous_id)).aestronglyMeasurable
  · exact Filter.eventually_of_mem hΛ fun s hs => Filter.Eventually.of_forall fun y =>
      hbound y s hs
  · refine Filter.Eventually.of_forall fun y => ?_
    exact ((hK.differentiable_heightPower e.toLinearMap _).const_mul _).continuous.continuousAt

end Interchange

section Operator

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left] [IsAffine Q.X.left]
  [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  (hK' : IsIwasawaCompact q K) {iU : U ⟶ P} {l : M ⟶ P} {iV : V ⟶ Q}
  [IsClosedImmersion (iV ≫ q).hom.hom.left] (c : M' ⟶ M) (π' : Q ⟶ M')
  (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jU : parabolicUnipotentImage F p iU →* E} {jV : parabolicUnipotentImage F q iV →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  (hjU : IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU)
  (hjV : IsUnipotentLift π σ (parabolicUnipotentImage F q iV) jV)
  (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)

include hπ hσ hjU hjV hU in
/-- Right averaging over a compact subgroup lying over `K` commutes with the intertwining
operator at `x`, given an integrable majorant of the integrand uniform on `x B`. -/
theorem coverRightCompactKernelAverage_intertwiningOperator {φ : E → ℂ} (hφc : Continuous φ)
    (hφ : ∀ n e, φ (jU n * e) = φ e)
    (B : Subgroup E) [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    (ν : Measure B) [IsFiniteMeasure ν] (hBK : ∀ k : B, π k ∈ K) (a : C(B, ℂ))
    (lam : ComplexCharacterParameter F P) (x : E)
    {b : LeftCosetSpace
      (intertwiningRationalSubgroup F p iU (iV ≫ q) (innerAdelicPoint F G w)) → ℝ}
    (hb : Integrable b (intertwiningMeasure F p iU (iV ≫ q) (innerAdelicPoint F G w)))
    (hbound : ∀ y, ∀ k : B,
      ‖intertwiningIntegrand hK π σ iU (iV ≫ q)
        (jV.comp (Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F q iV)))
        w φ lam (x * k) y‖ ≤ b y) :
    coverRightCompactKernelAverage B ν a
        (intertwiningOperator hK hK' π σ iU l iV jV c π' w φ lam) x =
      intertwiningOperator hK hK' π σ iU l iV jV c π' w
        (coverRightCompactKernelAverage B ν a φ) lam x := by
  have hint := coverRightCompactKernelAverage_intertwiningIntegral hK w hπ hσ hjU
    (hjV.comp_inclusion_adelicPointsRange q iV) hU hφc hφ B ν hBK a lam x hb hbound
  have hheight : ∀ k : B, hK'.heightPower (-weylParameter l c π' lam) (π (x * k)) =
      hK'.heightPower (-weylParameter l c π' lam) (π x) := fun k => by
    rw [map_mul]
    unfold IsIwasawaCompact.heightPower
    rw [hK'.height_mul_right _ (hBK k)]
  unfold intertwiningOperator
  rw [← hint]
  unfold coverRightCompactKernelAverage
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  simp only [hheight k]
  ring

end Operator

section Regular

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left]
  [IsAffine Q.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left] {iV : V ⟶ Q} {l' : M' ⟶ Q}
  [IsClosedImmersion (iV ≫ q).hom.hom.left]
  {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {c : M' ⟶ M} (π' : Q ⟶ M')
  (hG : IsConnectedReductive G) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
  (hq : IsParabolicSubgroup q) (hV : LeviSubgroup.IsGeometricUnipotentRadical iV)
  (hmul : IsIso (subgroupMultiplication l' iV)) (hw : IsWeylConjugation p l q l' w c)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jU : parabolicUnipotentImage F p iU →* E} {jV : parabolicUnipotentImage F q iV →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  (hjU : IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU)
  (hjV : IsUnipotentLift π σ (parabolicUnipotentImage F q iV) jV)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  (hK' : IsIwasawaCompact q K) {N : ℕ} (rho : MatrixRepresentation G (Fin N))

include r hA hT hG hU hq hV hmul hw hπ hσ hjU hjV in
/-- In one regular region depending on `φ`, right averaging over every compact subgroup lying
over `K` commutes with the intertwining operator of `φ`, and the intertwining operator of `φ`
at each point of the covering is continuous in the parameter, in every linear coordinate
system. -/
theorem exists_regular_compactAverage_intertwiningOperator {φ : E → ℂ}
    (hφc : Continuous φ) (hφinv : IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ)
    (hφgrowth : HasModerateGrowth rho π φ) :
    ∃ R : ℝ, (∀ lam, r.IsRegularParameter hA hT R lam →
      ∀ (B : Subgroup E) [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
        (ν : Measure B) [IsFiniteMeasure ν], (∀ k : B, π k ∈ K) → ∀ a : C(B, ℂ),
        coverRightCompactKernelAverage B ν a
            (intertwiningOperator hK hK' π σ iU l iV jV c π' w φ lam) =
          intertwiningOperator hK hK' π σ iU l iV jV c π' w
            (coverRightCompactKernelAverage B ν a φ) lam) ∧
      ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) (x : E),
        ContinuousOn (fun s => intertwiningOperator hK hK' π σ iU l iV jV c π' w φ (e s) x)
          {s | r.IsRegularParameter hA hT R (e s)} := by
  have hjV' := hjV.comp_inclusion_adelicPointsRange q iV
  have hφ : ∀ n e, φ (jU n * e) = φ e := fun n e => hφinv _ (Subgroup.mem_sup_left ⟨n, rfl⟩) e
  obtain ⟨R, hR⟩ := exists_coverIntertwiningIntegrand_majorant r hA hT hG hU hq hV hmul hw hπ hσ
    hjU hjV' hK rho hφinv hφgrowth
  refine ⟨R, fun lam hlam B _ _ _ ν _ hBK a' => funext fun x => ?_, fun n e x s₀ hs₀ => ?_⟩
  · obtain ⟨n, ⟨e⟩⟩ := exists_complexParameterEquiv hG r.isCompatible.parabolic
    obtain ⟨b, hb, hbound⟩ := hR (Set.range fun k : B => x * (k : E))
      (isCompact_range (continuous_const.mul continuous_subtype_val)) n e {e.symm lam}
      isCompact_singleton (by
        rintro s rfl
        simpa only [LinearEquiv.apply_symm_apply] using hlam)
    refine coverRightCompactKernelAverage_intertwiningOperator hK hK' c π' w hπ hσ hjU hjV hU
      hφc hφ B ν hBK a' lam x hb fun y k => ?_
    simpa only [LinearEquiv.apply_symm_apply] using hbound y (x * k) ⟨k, rfl⟩ (e.symm lam) rfl
  · obtain ⟨ε, hε, hball⟩ :=
      Metric.isOpen_iff.mp (isOpen_setOf_isRegularParameter r hA hT hG R e) s₀ hs₀
    obtain ⟨b, hb, hbound⟩ := hR {x} isCompact_singleton n e
      (Metric.closedBall s₀ (ε / 2)) (isCompact_closedBall s₀ (ε / 2))
      ((Metric.closedBall_subset_ball (half_lt_self hε)).trans hball)
    have hcont := continuousAt_intertwiningIntegral hK w hπ hσ hjU hjV' hU hφc hφ e x
      (Metric.closedBall_mem_nhds s₀ (half_pos hε)) hb fun y s hs => hbound y x rfl s hs
    unfold intertwiningOperator
    exact (((hK'.differentiable_heightPower
      ((-weylParameter l c π').comp e.toLinearMap) _).continuous.continuousAt).mul
        hcont).continuousWithinAt

end Regular

end Langlands.Covering.CentralCover
