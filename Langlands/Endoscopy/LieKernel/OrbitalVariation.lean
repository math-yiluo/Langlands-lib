import Langlands.Endoscopy.LieKernel.OrbitalConvergence
import Langlands.Endoscopy.LieKernel.CartanCompactness
import Langlands.Endoscopy.LieKernel.OrbitalBound

/-! # Variation of regular orbital integrals from compactness and boundedness -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory MulAction
open QuotientIntegration Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

section Uniform

variable {E : Type*} [TopologicalSpace E] [AddGroup E] [IsTopologicalAddGroup E]

/-- A locally constant function with compact support is invariant under all
translations by a neighborhood of zero. -/
theorem eventually_add_eq {f : E → ℂ} (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    ∀ᶠ w in 𝓝 (0 : E), ∀ y, f (y + w) = f y := by
  have h1 : ∀ᶠ w in 𝓝 (0 : E), ∀ y ∈ tsupport f, f (y + w) = f y := by
    refine hc.isCompact.eventually_forall_of_forall_eventually fun y _ => ?_
    have ho : ∀ᶠ z in 𝓝 y, f z = f y := (hf.isOpen_fiber (f y)).mem_nhds rfl
    have hadd : Tendsto (fun z : E × E => z.2 + z.1) (𝓝 ((0 : E), y)) (𝓝 y) :=
      (continuous_snd.add continuous_fst : Continuous fun z : E × E => z.2 + z.1).tendsto' _ _
        (add_zero y)
    have hsnd : Tendsto (fun z : E × E => z.2) (𝓝 ((0 : E), y)) (𝓝 y) :=
      continuous_snd.tendsto _
    filter_upwards [hadd.eventually ho, hsnd.eventually ho] with z h1 h2
    exact h1.trans h2.symm
  have hneg : Tendsto (fun w : E => -w) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : E))
  filter_upwards [h1, hneg.eventually h1] with w hw hw'
  intro y
  by_cases hy : y ∈ tsupport f
  · exact hw y hy
  · by_cases hyw : y + w ∈ tsupport f
    · have h := hw' (y + w) hyw
      rw [add_neg_cancel_right] at h
      exact h.symm
    · rw [image_eq_zero_of_notMem_tsupport hy, image_eq_zero_of_notMem_tsupport hyw]

end Uniform

section Transport

variable {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]
variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]

/-- Equal stabilizers have the same orbit quotient. -/
def orbitQuotientCongr {x y : X} (h : stabilizer Γ x = stabilizer Γ y) :
    LeftQuotient (stabilizer Γ x) ≃ₜ LeftQuotient (stabilizer Γ y) :=
  Homeomorph.Quotient.congr (Homeomorph.refl Γ) (by
    intro a b
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change b * a⁻¹ ∈ stabilizer Γ x ↔ b * a⁻¹ ∈ stabilizer Γ y
    rw [h])

omit [IsTopologicalGroup Γ] in
@[simp] theorem orbitQuotientCongr_mk {x y : X} (h : stabilizer Γ x = stabilizer Γ y) (a : Γ) :
    orbitQuotientCongr h (Quotient.mk _ a) = Quotient.mk _ a := rfl

omit [IsTopologicalGroup Γ] in
theorem orbitalIntegral_map_orbitQuotientCongr {x y : X} (h : stabilizer Γ x = stabilizer Γ y)
    [MeasurableSpace (LeftQuotient (stabilizer Γ x))] [BorelSpace (LeftQuotient (stabilizer Γ x))]
    [MeasurableSpace (LeftQuotient (stabilizer Γ y))] [BorelSpace (LeftQuotient (stabilizer Γ y))]
    (ν : Measure (LeftQuotient (stabilizer Γ x))) (f₁ f₂ : X → ℂ)
    (hf : ∀ a : Γ, f₂ (a⁻¹ • y) = f₁ (a⁻¹ • x)) :
    ActionOrbital.orbitalIntegral Γ y (ν.map (orbitQuotientCongr h)) f₂ =
      ActionOrbital.orbitalIntegral Γ x ν f₁ := by
  unfold ActionOrbital.orbitalIntegral
  rw [show (orbitQuotientCongr h : _ → _) = (orbitQuotientCongr h).toMeasurableEquiv from rfl,
    integral_map_equiv]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  induction q using Quotient.inductionOn with
  | h a =>
    change f₂ (a⁻¹ • y) = f₁ (a⁻¹ • x)
    exact hf a

variable [MeasurableSpace Γ] [BorelSpace Γ]

private theorem quotientAverage_orbitQuotientCongr {x y : X}
    (h : stabilizer Γ x = stabilizer Γ y)
    (hH : IsClosed (stabilizer Γ x : Set Γ)) (hK : IsClosed (stabilizer Γ y : Set Γ))
    (μH : Measure (stabilizer Γ x)) [Measure.IsMulRightInvariant μH]
    (μK : Measure (stabilizer Γ y)) [Measure.IsMulRightInvariant μK]
    (hμ : μH.map Subtype.val = μK.map Subtype.val)
    (f : Γ → ℂ) (q : LeftQuotient (stabilizer Γ x)) :
    quotientAverage (stabilizer Γ y) μK f (orbitQuotientCongr h q) =
      quotientAverage (stabilizer Γ x) μH f q := by
  induction q using Quotient.inductionOn with
  | h a =>
    rw [orbitQuotientCongr_mk, quotientAverage_mk, quotientAverage_mk]
    calc
      (∫ k : stabilizer Γ y, f (k.val * a) ∂μK) =
          ∫ z, f (z * a) ∂(μK.map Subtype.val) :=
        ((MeasurableEmbedding.subtype_coe hK.measurableSet :
          MeasurableEmbedding (Subtype.val : stabilizer Γ y → Γ)).integral_map
          (fun z => f (z * a))).symm
      _ = ∫ z, f (z * a) ∂(μH.map Subtype.val) := by rw [hμ]
      _ = ∫ k : stabilizer Γ x, f (k.val * a) ∂μH :=
        (MeasurableEmbedding.subtype_coe hH.measurableSet :
          MeasurableEmbedding (Subtype.val : stabilizer Γ x → Γ)).integral_map
          (fun z => f (z * a))

/-- A compatible quotient measure for `x` is one for `y` when the stabilizers and
their measures agree. -/
theorem isCompatible_map_orbitQuotientCongr {x y : X} (h : stabilizer Γ x = stabilizer Γ y)
    [MeasurableSpace (LeftQuotient (stabilizer Γ x))] [BorelSpace (LeftQuotient (stabilizer Γ x))]
    [MeasurableSpace (LeftQuotient (stabilizer Γ y))] [BorelSpace (LeftQuotient (stabilizer Γ y))]
    (hH : IsClosed (stabilizer Γ x : Set Γ)) (hK : IsClosed (stabilizer Γ y : Set Γ))
    (dg : Measure Γ)
    (μH : Measure (stabilizer Γ x)) [Measure.IsMulRightInvariant μH]
    (μK : Measure (stabilizer Γ y)) [Measure.IsMulRightInvariant μK]
    (hμ : μH.map Subtype.val = μK.map Subtype.val)
    (ν : Measure (LeftQuotient (stabilizer Γ x)))
    (hν : IsCompatible (stabilizer Γ x) dg μH ν) :
    IsCompatible (stabilizer Γ y) dg μK (ν.map (orbitQuotientCongr h)) where
  nonzero := (Measure.map_ne_zero_iff
    (orbitQuotientCongr h).continuous.measurable.aemeasurable).2 hν.nonzero
  regular := by
    let := hν.regular
    exact Measure.Regular.map (orbitQuotientCongr h)
  right_invariant k := by
    let e := orbitQuotientCongr h
    let source := rightTranslate (stabilizer Γ x) k
    let target := rightTranslate (stabilizer Γ y) k
    refine ⟨target.continuous.measurable, ?_⟩
    have hcomm : target ∘ e = e ∘ source := by
      funext q
      induction q using Quotient.inductionOn with
      | h a =>
        simp only [e, source, target, Function.comp_apply, rightTranslate_mk,
          orbitQuotientCongr_mk]
    change Measure.map target (Measure.map e ν) = Measure.map e ν
    rw [Measure.map_map target.continuous.measurable e.continuous.measurable,
      hcomm, ← Measure.map_map e.continuous.measurable source.continuous.measurable]
    exact congrArg (Measure.map e) (hν.right_invariant k).map_eq
  averaging_integrable f hf hfc := by
    apply (integrable_map_equiv (orbitQuotientCongr h).toMeasurableEquiv _).2
    change Integrable (fun q => quotientAverage _ μK f (orbitQuotientCongr h q)) ν
    simp_rw [quotientAverage_orbitQuotientCongr h hH hK μH μK hμ]
    exact hν.averaging_integrable f hf hfc
  integral_formula f hf hfc := by
    let e := orbitQuotientCongr h
    calc
      (∫ q, quotientAverage _ μK f q ∂Measure.map e ν) =
          ∫ q, quotientAverage _ μK f (e q) ∂ν := integral_map_equiv e.toMeasurableEquiv _
      _ = ∫ q, quotientAverage _ μH f q ∂ν := by
        simp_rw [e, quotientAverage_orbitQuotientCongr h hH hK μH μK hμ]
      _ = ∫ a, f a ∂dg := hν.integral_formula f hf hfc

end Transport

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] in
/-- If conjugation by `g` sends the torus of `x` to that of `y`, then `g⁻¹ • y` has
the torus of `x`. -/
theorem torus_inv_smul_of_sendsTorus {x y : Space G} {g : rationalPoints G}
    (h : SendsTorus G x y g) : torus G (g⁻¹ • y) = torus G x := by
  ext t
  rw [h t, mem_stabilizer_iff, mem_stabilizer_iff]
  constructor
  · intro ht
    calc (g * t * g⁻¹) • y = g • t • g⁻¹ • y := by rw [mul_smul, mul_smul]
      _ = y := by rw [ht, smul_inv_smul]
  · intro ht
    calc t • g⁻¹ • y = g⁻¹ • (g * t * g⁻¹) • y := by
          rw [mul_smul, mul_smul, inv_smul_smul]
      _ = g⁻¹ • y := by rw [ht]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] in
/-- Every point lies in its own Lie centralizer. -/
theorem self_mem_cartan (x : Space G) : x ∈ Cartan G x := by
  change x ∈ LinearMap.ker _
  rw [LinearMap.mem_ker, LieModule.toEnd_apply_apply, lie_self]

variable {ψ : UnitaryAdditiveCharacter F}

namespace Kernel

/-- For coherent measures, regular points with the same torus have quotient measures
identified by the identity of the quotient. -/
theorem measures_congr_ν (P : Kernel G ψ) (hcoh : CoherentMeasures G P.dg P.measures)
    {x y : Space G} (hx : Regular G x) (hy : Regular G y) (h : torus G x = torus G y) :
    (P.measures y hy).ν = (P.measures x hx).ν.map (orbitQuotientCongr h) := by
  have := P.dg.prop
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  have hS : SendsTorus G x y 1 := fun t => by
    rw [one_mul, inv_one, mul_one, h]
  have hμ := hcoh x y hx hy 1 hS
  simp only [one_mul, inv_one, mul_one] at hμ
  exact IsCompatible.unique (P.measures y hy).closed (P.measures y hy).compat
    (isCompatible_map_orbitQuotientCongr h (P.measures x hx).closed
      (P.measures y hy).closed P.dg.val _ _ hμ _ (P.measures x hx).compat)

/-- Two regular points with the same torus, the same discriminant factor and the same
values of `f` along the orbit maps have the same normalized orbital integral. -/
theorem J_eq_of_torus_eq (P : Kernel G ψ) (hcoh : CoherentMeasures G P.dg P.measures)
    {x y : Space G} (hx : Regular G x) (hy : Regular G y) (h : torus G x = torus G y)
    (hD : lieDiscriminantFactor F y = lieDiscriminantFactor F x)
    (f : SchwartzBruhat (Space G))
    (hf : ∀ a : rationalPoints G, f.val (a⁻¹ • y) = f.val (a⁻¹ • x)) :
    P.J y f = P.J x f := by
  unfold Kernel.J
  rw [dite_eq_left_of_eq_true (eq_true hy), dite_eq_left_of_eq_true (eq_true hx),
    measures_congr_ν P hcoh hx hy h, orbitalIntegral_map_orbitQuotientCongr h _ f.val f.val hf,
    hD]

/-- Harish-Chandra's bound on each Cartan, together with a finite set of Cartan
representatives, bounds a normalized orbital integral on the whole regular locus. -/
theorem J_bounded (hB : OrbitalBoundStatement.{u}) [CharZero F] (hG : IsConnectedReductive G)
    (C : Cartans G) (P : Kernel G ψ) (hcoh : CoherentMeasures G P.dg P.measures)
    (f : SchwartzBruhat (Space G)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, Regular G x → ‖P.J x f‖ ≤ c := by
  have hc : ∀ i, ∃ c : ℝ, 0 < c ∧
      ∀ y, Regular G y → torus G y = torus G (C.point i) → ‖P.J y f‖ ≤ c :=
    fun i => hB G hG ψ P hcoh f (C.point i) (C.regular i)
  choose c hc0 hc using hc
  refine ⟨1 + ∑ i, c i,
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => (hc0 j).le), fun x hx => ?_⟩
  obtain ⟨i, g, hg⟩ := C.covers x hx
  have h1 := hc i (g⁻¹ • x) (regular_smul g⁻¹ hx) (torus_inv_smul_of_sendsTorus hg)
  rw [J_smul P hcoh g⁻¹ x f] at h1
  calc ‖P.J x f‖ ≤ c i := h1
    _ ≤ ∑ j, c j := Finset.single_le_sum (fun j _ => (hc0 j).le) (Finset.mem_univ i)
    _ ≤ 1 + ∑ j, c j := le_add_of_nonneg_left zero_le_one

/-- Properness on a regular Cartan gives compact support there. -/
theorem J_cartan_hasCompactSupport (hP : CartanPropernessStatement.{u}) [CharZero F]
    (hG : IsConnectedReductive G) (P : Kernel G ψ) (f : SchwartzBruhat (Space G))
    {x : Space G} (hx : Regular G x) :
    HasCompactSupport (fun v : Cartan G x => P.J v.val f) := by
  obtain ⟨C, hC, hCK⟩ := hP G hG x hx (tsupport f.val) f.hasCompactSupport.isCompact
  obtain ⟨_, _⟩ := space_t2_locallyCompact (G := G)
  refine HasCompactSupport.intro hC fun v hv => ?_
  unfold Kernel.J
  split_ifs with hreg
  · have h0 : ActionOrbital.orbitFunction (rationalPoints G) v.val f.val = 0 := by
      funext q
      induction q using Quotient.inductionOn with
      | h a =>
        change f.val (a⁻¹ • v.val) = 0
        by_contra hne
        exact hv (hCK v a⁻¹ (subset_tsupport _ hne))
    simp only [ActionOrbital.orbitalIntegral, h0, Pi.zero_apply, integral_zero, mul_zero]
  · rfl

/-- Harish-Chandra's compactness lemma makes the normalized orbital integral
constant near a regular point along its Cartan. -/
theorem J_eventually_cartan (hK : CompactnessLemmaStatement.{u}) [CharZero F]
    (hG : IsConnectedReductive G) (P : Kernel G ψ) (hcoh : CoherentMeasures G P.dg P.measures)
    (f : SchwartzBruhat (Space G)) {x : Space G} (hx : Regular G x)
    (hL : ∀ v : Cartan G x, Regular G v.val → torus G v.val = torus G x)
    (hD : ∀ᶠ y in 𝓝 x, Regular G y ∧ lieDiscriminantFactor F y = lieDiscriminantFactor F x) :
    ∃ U ∈ 𝓝 x, ∀ v : Cartan G x, v.val ∈ U → P.J v.val f = P.J x f := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : IsTopologicalAddGroup (Space G) := IsModuleTopology.isTopologicalAddGroup F _
  have : ContinuousSMul (rationalPoints G) (Space G) := RationalLie.adjoint_continuous G
  obtain ⟨U, hU, hUK⟩ := hK G hG x hx
  obtain ⟨C, hC, hCK⟩ := hUK (tsupport f.val) f.hasCompactSupport.isCompact
  have hW := eventually_add_eq f.locallyConstant f.hasCompactSupport
  have hT : ∀ᶠ w in 𝓝 (0 : Space G), ∀ c ∈ C, ∀ z, f.val (z + c • w) = f.val z := by
    refine hC.eventually_forall_of_forall_eventually fun c _ => ?_
    have ht : Tendsto (fun z : Space G × rationalPoints G => z.2 • z.1)
        (𝓝 ((0 : Space G), c)) (𝓝 0) :=
      (continuous_snd.smul continuous_fst :
        Continuous fun z : Space G × rationalPoints G => z.2 • z.1).tendsto' _ _
        (show c • (0 : Space G) = 0 from (RationalLie.conjugation G c).map_zero)
    exact ht.eventually hW
  have hsub : Tendsto (fun y : Space G => y - x) (𝓝 x) (𝓝 0) :=
    (continuous_id.sub continuous_const : Continuous fun y : Space G => y - x).tendsto' _ _
      (sub_self x)
  have hev : ∀ᶠ y in 𝓝 x, y ∈ U ∧
      (Regular G y ∧ lieDiscriminantFactor F y = lieDiscriminantFactor F x) ∧
      ∀ c ∈ C, ∀ z, f.val (z + c • (y - x)) = f.val z :=
    (Filter.eventually_of_mem hU fun _ h => h).and (hD.and (hsub.eventually hT))
  refine ⟨_, hev, fun v hv => ?_⟩
  obtain ⟨hvU, ⟨hvreg, hvD⟩, hvf⟩ := hv
  have htor := hL v hvreg
  refine J_eq_of_torus_eq P hcoh hx hvreg htor.symm hvD f fun a => ?_
  have key : ∀ c ∈ C, ∀ t ∈ torus G x, a⁻¹ = c * t →
      f.val (a⁻¹ • v.val) = f.val (a⁻¹ • x) := by
    intro c hc t ht he
    have htv : t • v.val = v.val := by
      rw [← htor] at ht
      exact mem_stabilizer_iff.mp ht
    have htx : t • x = x := mem_stabilizer_iff.mp ht
    rw [he, mul_smul, mul_smul, htv, htx]
    have hlin : c • v.val = c • x + c • (v.val - x) := by
      have h := (RationalLie.conjugation G c).map_add x (v.val - x)
      rw [add_sub_cancel] at h
      exact h
    rw [hlin]
    exact hvf c hc (c • x)
  by_cases h1 : a⁻¹ • v.val ∈ tsupport f.val
  · obtain ⟨c, hc, t, ht, he⟩ := hCK v a⁻¹ hvU h1
    exact key c hc t ht he
  · by_cases h2 : a⁻¹ • x ∈ tsupport f.val
    · obtain ⟨c, hc, t, ht, he⟩ := hCK ⟨x, self_mem_cartan x⟩ a⁻¹ (mem_of_mem_nhds hU) h2
      exact key c hc t ht he
    · rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2]

/-- Local constancy near a regular point, when nearby points are conjugate into its
Cartan. -/
theorem J_eventually (hK : CompactnessLemmaStatement.{u}) [CharZero F]
    (hG : IsConnectedReductive G) (P : Kernel G ψ) (hcoh : CoherentMeasures G P.dg P.measures)
    (f : SchwartzBruhat (Space G)) {x : Space G} (hx : Regular G x)
    (hL : ∀ v : Cartan G x, Regular G v.val → torus G v.val = torus G x)
    (hD : ∀ᶠ y in 𝓝 x, Regular G y ∧ lieDiscriminantFactor F y = lieDiscriminantFactor F x)
    (hS : ∀ U ∈ 𝓝 x, ∀ᶠ y in 𝓝 x, ∃ (g : rationalPoints G) (v : Cartan G x),
      v.val ∈ U ∧ g • v.val = y) :
    ∀ᶠ y in 𝓝 x, P.J y f = P.J x f := by
  obtain ⟨U, hU, hUJ⟩ := J_eventually_cartan hK hG P hcoh f hx hL hD
  filter_upwards [hS U hU] with y ⟨g, v, hv, hgv⟩
  rw [← hgv, J_smul P hcoh g v.val f, hUJ v hv]

end Kernel

end Langlands.Endoscopy.LieKernel
