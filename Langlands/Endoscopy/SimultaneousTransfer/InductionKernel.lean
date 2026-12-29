import Langlands.Endoscopy.SimultaneousTransfer.InductionTrace
import Langlands.Representation.Hecke.CommonInvarianceProof
import Langlands.BaseChange.TwistedVanDijk.Measures
import Langlands.BaseChange.TwistedVanDijk.BlockTrace
import Langlands.Analysis.Local.InvolutiveHaarCharacter

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer.ParabolicChart
open MeasureTheory HarmonicAnalysis BaseChange _root_.Topology Filter

universe u v w z

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  {M : Type v} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  {θ : MulAut G} {τ : MulAut M}
  (P : ParabolicChart (TwistedSpace.ofAut θ) (TwistedSpace.ofAut τ))

/-- A level of the test, including right invariance under the twisted level. -/
structure TraceLevel (θ : MulAut G) (f : SchwartzBruhat G) where
  J : OpenSubgroup G
  bi : f ∈ Hecke.TestFunction.biInvariant J.toSubgroup J.toSubgroup
  right : ∀ x j, j ∈ J → f (x * θ j) = f x

variable {f : SchwartzBruhat G} (L : TraceLevel θ f)

omit [IsTopologicalGroup G] [BorelSpace G] [IsTopologicalGroup M] in
include P in
theorem continuous_traceTwist : Continuous θ := by
  have h : Continuous (fun a : G => (1 : G) * θ a) :=
    P.ambient.continuous_right.comp (continuous_const.prodMk continuous_id)
  simpa only [one_mul] using h

omit [BorelSpace G] [IsTopologicalGroup M] in
include P in
theorem traceLevel_nonempty [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (f : SchwartzBruhat G) : Nonempty (TraceLevel θ f) := by
  classical
  obtain ⟨K, _, _, hk⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G {f} ⊤
  have hf := hk f (Finset.mem_singleton_self _)
  let J := K ⊓ OpenSubgroup.comap θ.toMonoidHom P.continuous_traceTwist K
  exact ⟨J, ⟨fun j => hf.1 ⟨j.val, j.property.1⟩, fun j => hf.2 ⟨j.val, j.property.1⟩⟩,
    fun x j hj => hf.2 ⟨θ j, hj.2⟩ x⟩

/-- The kernel before integration, in coordinates ordered by Levi, radical and compact factor. -/
def tracePoint (g k : G) (q : M × P.U) : G := g⁻¹ * (P.i q.1 * θ q.2.val) * θ k

omit [BorelSpace G] [IsTopologicalGroup M] in
theorem tracePoint_closed (hj : ∀ m, P.j m = P.i m) (g k : G) :
    IsClosedEmbedding (P.tracePoint g k) := by
  have he : IsClosedEmbedding (fun q : M × P.U => P.i q.1 * θ q.2.val) := by
    simpa only [TwistedSpace.ofAut, hj] using P.product
  exact (Homeomorph.mulRight (θ k)).isClosedEmbedding.comp
    ((Homeomorph.mulLeft g⁻¹).isClosedEmbedding.comp he)

/-- The normalized kernel test on the Levi. -/
def traceKernel [T2Space M] (L : TraceLevel θ f) (hj : ∀ m, P.j m = P.i m) (g k : G) : SchwartzBruhat M := by
  let F := fun m : M => (P.root m : ℂ) * ∫ u : P.U, f (P.tracePoint g k (m,u)) ∂P.du
  refine ⟨F, ?_, ?_⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro a
    let b := fun m => g⁻¹ * P.i m * (P.i a)⁻¹ * g
    have hc : Continuous b := by unfold b; fun_prop
    have he : ∀ᶠ m in 𝓝 a, b m ∈ L.J :=
      (hc.continuousAt (x := a)) (L.J.isOpen.mem_nhds (by simp [b, mul_assoc]))
    filter_upwards [he, P.smooth.eventually_eq a] with m hm hr
    have heq (u : P.U) : f (P.tracePoint g k (m,u)) = f (P.tracePoint g k (a,u)) := by
      refine Eq.trans ?_ (L.bi.1 ⟨b m, hm⟩ (P.tracePoint g k (a,u)))
      apply congrArg f.val
      simp only [tracePoint, b]
      group
    simp only [F, heq, hr]
  · have hc := (P.tracePoint_closed hj g k).isCompact_preimage f.hasCompactSupport
    apply HasCompactSupport.intro (hc.image continuous_fst)
    intro m hm
    have he (u : P.U) : f (P.tracePoint g k (m,u)) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hm ⟨(m,u),h,rfl⟩)
    simp [F, he]

variable [T2Space M]

omit [BorelSpace G] in
theorem traceKernel_left (hj : ∀ m, P.j m = P.i m) (g k j : G) (hj' : j ∈ L.J) :
    P.traceKernel L hj (g * j) k = P.traceKernel L hj g k := by
  have he (q : M × P.U) : f (P.tracePoint (g * j) k q) = f (P.tracePoint g k q) := by
    simpa only [tracePoint, mul_inv_rev, mul_assoc] using
      L.bi.1 ⟨j⁻¹, L.J.inv_mem hj'⟩ (P.tracePoint g k q)
  apply Subtype.ext
  funext m
  simp only [traceKernel, he]

omit [BorelSpace G] in
theorem traceKernel_right (hj : ∀ m, P.j m = P.i m) (g k j : G) (hj' : j ∈ L.J) :
    P.traceKernel L hj g (k * j) = P.traceKernel L hj g k := by
  have he (q : M × P.U) : f (P.tracePoint g (k * j) q) = f (P.tracePoint g k q) := by
    simpa only [tracePoint, map_mul, mul_assoc] using L.right (P.tracePoint g k q) j hj'
  apply Subtype.ext
  funext m
  simp only [traceKernel, he]

theorem traceKernel_covariance (hj : ∀ m, P.j m = P.i m)
    (hr : ∀ m n, (P.root (m * n) : ℂ) = (P.root m : ℂ) * P.root n)
    (a : M) (u : P.U) (g k : G) :
    P.traceKernel L hj (P.i a * u.val * g) k = (P.root a : ℂ) •
      Hecke.TestFunction.leftTranslate a (P.traceKernel L hj g k) := by
  apply Subtype.ext
  funext m
  let b := a⁻¹ * m
  let t := (P.adU b).symm u⁻¹
  have ht : P.i b * θ t.val = (u.val)⁻¹ * P.i b := by
    have h : (TwistedSpace.ofAut θ).ad (P.j b) t.val = (u.val)⁻¹ := by
      rw [← P.restrict, show P.adU b t = u⁻¹ from (P.adU b).apply_symm_apply _]
      rfl
    rw [hj] at h
    exact ((TwistedSpace.ofAut θ).chart (P.i b)).apply_symm_apply
      ((TwistedSpace.ofAut θ).right (P.i b) t.val) |>.symm.trans
        (congrArg (fun y => y * P.i b) h)
  have he (v : P.U) : P.tracePoint (P.i a * u.val * g) k (m,v) =
      P.tracePoint g k (b,t * v) := by
    simp only [tracePoint, Subgroup.coe_mul, map_mul]
    rw [← mul_assoc (P.i b), ht]
    simp only [b, map_mul, map_inv]
    group
  change (P.root m : ℂ) * (∫ v : P.U, f (P.tracePoint _ k (m,v)) ∂P.du) =
    (P.root a : ℂ) * ((P.root b : ℂ) * ∫ v : P.U, f (P.tracePoint g k (b,v)) ∂P.du)
  have hab : a * b = m := mul_inv_cancel_left _ _
  have hroot := hr a b
  rw [hab] at hroot
  simp_rw [he, hroot]
  rw [← mul_assoc, integral_mul_left_eq_self (fun v => f (P.tracePoint g k (b,v))) t]

/-- Cosets in the compact subgroup, at the level of the ambient test. -/
abbrev traceSubgroup := L.J.toSubgroup.subgroupOf P.K
abbrev TraceCosets := P.K ⧸ P.traceSubgroup L

noncomputable instance traceCosetsFintype : Fintype (P.TraceCosets L) := by
  let : CompactSpace P.K := isCompact_iff_compactSpace.mp P.compact
  let : Finite (P.TraceCosets L) := Subgroup.quotient_finite_of_isOpen _
    (L.J.isOpen.preimage continuous_subtype_val)
  exact Fintype.ofFinite _

def traceRep (x : P.TraceCosets L) : G := (Quotient.out x).val

def traceMass : ℂ := P.dk.real (P.traceSubgroup L : Set P.K)

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]

theorem traceKernel_diag (hj : ∀ m, P.j m = P.i m) (φ : SchwartzBruhat M)
    (hφ : ∀ m, φ m = P.constant 1 f m) :
    ∑ x, P.traceMass L • P.traceKernel L hj (P.traceRep L x) (P.traceRep L x) = φ := by
  let : SecondCountableTopology P.U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology P.K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : CompactSpace P.K := isCompact_iff_compactSpace.mp P.compact
  let : LocallyCompactSpace P.U := P.closed.locallyCompactSpace
  apply Subtype.ext
  funext m
  rw [Submodule.coe_sum, Finset.sum_apply, hφ, constant,
    integral_prod_symm _ (P.integrable_constant 1 continuous_const f m), ← integral_const_mul]
  let b := fun k : P.K => P.traceKernel L hj k.val k.val m
  have he : (∫ k, b k ∂P.dk) = ∑ x : P.TraceCosets L, P.traceMass L * b (Quotient.out x) := by
    apply TwistedVanDijk.integral_eq_sum_quotient_out P.dk (P.traceSubgroup L)
      (L.J.isOpen.preimage continuous_subtype_val).measurableSet
    intro k j hj'
    simp only [b, Subgroup.coe_mul]
    rw [P.traceKernel_left L hj k.val _ j.val hj', P.traceKernel_right L hj k.val k.val j.val hj']
  refine he.symm.trans ?_
  congr 1
  funext k
  simp only [b, traceKernel, tracePoint, TwistedSpace.conj, TwistedSpace.ofAut, hj,
    MonoidHom.one_apply, Units.val_one, one_mul]

variable [MeasurableSpace M] [BorelSpace M] [LocallyCompactSpace M] [SecondCountableTopology M]

private theorem preserving_twist (θ : MulAut G) (hc : Continuous θ)
    (h : Function.Involutive θ) (dg : Measure G) [dg.IsHaarMeasure] :
    MeasurePreserving θ dg dg := by
  let e : G ≃ₜ* G := { θ with
    continuous_toFun := hc
    continuous_invFun := by
      have he : ⇑θ.symm = ⇑θ := funext fun g => θ.injective ((θ.apply_symm_apply g).trans (h g).symm)
      change Continuous θ.symm
      rwa [he] }
  have h1 := RankinSelberg.TwoBlockFirstBlockLaurent.mulEquivHaarChar_eq_one_of_involutive e h
  refine ⟨hc.measurable, ?_⟩
  change dg.map e = dg
  simpa only [h1, one_smul] using mulEquivHaarChar_smul_map dg e

/-- Apply the twist to the ambient Iwasawa decomposition and change back the Levi
coordinate. This keeps the original integration domain even when the compact subgroup moves. -/
theorem traceIwasawa (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M) [dm.IsHaarMeasure]
    (hθ : Function.Involutive θ) (hj : ∀ m, P.j m = P.i m) (hi : P.Iwasawa dg dm) :
    MeasurePreserving (fun q : (M × P.U) × P.K => P.i q.1.1 * θ q.1.2.val * θ q.2.val)
      ((dm.prod P.du).prod P.dk) dg := by
  let : SecondCountableTopology P.U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology P.K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace P.U := P.closed.locallyCompactSpace
  let : CompactSpace P.K := isCompact_iff_compactSpace.mp P.compact
  have he (m : M) : P.i (τ m) = θ (P.i m) := by
    have h : P.j (1 * τ m) = P.j 1 * θ (P.i m) := P.right 1 m
    simpa only [one_mul, hj, map_one] using h
  have hτ : Function.Involutive τ := fun m => P.inj (by rw [he, he, hθ])
  have hc : Continuous τ := by
    have h : Continuous (fun m : M => (1 : M) * τ m) :=
      P.levi.continuous_right.comp (continuous_const.prodMk continuous_id)
    simpa only [one_mul] using h
  have hp : MeasurePreserving (fun q : M × (P.U × P.K) => P.i q.1 * P.uk q.2)
      (dm.prod (P.du.prod P.dk)) dg := ⟨(show Continuous _ by unfold uk; fun_prop).measurable, hi.symm⟩
  have hm := ((preserving_twist θ P.continuous_traceTwist hθ dg).comp hp).comp
    (((preserving_twist τ hc hτ dm).prod (MeasurePreserving.id (P.du.prod P.dk))).comp
      (measurePreserving_prodAssoc dm P.du P.dk))
  convert hm using 1
  funext q
  change _ = θ (P.i (τ q.1.1) * (q.1.2.val * q.2.val))
  rw [he, map_mul, hθ, map_mul, mul_assoc]

variable {V : Type w} [AddCommGroup V] [Module ℂ V]
  {W : Type z} [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ M V} {π : Representation ℂ G W}
  {A : Module.End ℂ V} {T : Module.End ℂ W}
  (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M) [dm.IsHaarMeasure]
  (hσ : IsAdmissible σ) (hπ : IsAdmissible π)
  (I : P.InducedModel σ π A T)

/-- Apply the normalized kernel to arbitrary values on the finite quotient. -/
def traceSection (hj : ∀ m, P.j m = P.i m) (A : Module.End ℂ V)
    (v : P.TraceCosets L → V) (g : G) : V :=
  ∑ x, P.traceMass L • Hecke.integratedAction dm σ hσ.1
    (P.traceKernel L hj g (P.traceRep L x)) (A (v x))

include I in
theorem eval_traceSection (hθ : Function.Involutive θ) (hj : ∀ m, P.j m = P.i m)
    (hi : P.Iwasawa dg dm) (w : W) (hw : w ∈ fixedVectors π L.J.toSubgroup) (g : G) :
    I.ev g (Hecke.integratedAction dg π hπ.1 f (T w)) =
      P.traceSection L dm hσ hj A (fun x => I.ev (P.traceRep L x) w) g := by
  let : SecondCountableTopology P.U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology P.K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace P.U := P.closed.locallyCompactSpace
  let : CompactSpace P.K := isCompact_iff_compactSpace.mp P.compact
  apply Module.eval_apply_injective ℂ
  apply LinearMap.ext
  intro ℓ
  let Λ := ℓ ∘ₗ I.ev g
  let H := fun x : G => f (g⁻¹ * x) * Λ (π (g⁻¹ * x) (T w))
  let F := fun q : (M × P.U) × P.K => P.i q.1.1 * θ q.1.2.val * θ q.2.val
  have hm : MeasurePreserving F ((dm.prod P.du).prod P.dk) dg := P.traceIwasawa dg dm hθ hj hi
  have hF : Continuous F := by
    have hc := P.continuous_traceTwist
    unfold F
    fun_prop
  have hc : Continuous H := (f.continuous.mul
    (matrixCoefficient_isLocallyConstant π Λ (T w) (hπ.1 _)).continuous).comp
    (continuous_const.mul continuous_id)
  have hint : Integrable H dg := hc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro ((Homeomorph.mulLeft g⁻¹).isCompact_preimage.mpr f.hasCompactSupport)
      (fun _ h => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport h) _))
  have hcov (y : M × P.U) (k : P.K) : H (F (y,k)) = f (P.tracePoint g k.val y) *
      ((P.root y.1 : ℂ) * ℓ (σ y.1 (A (I.ev k.val w)))) := by
    simp only [H, F, Λ, LinearMap.comp_apply, I.translate, mul_inv_cancel_left]
    have hh := I.covariance y.1 (P.adU 1 y.2) (θ k.val) (T w)
    have hu : (P.adU 1 y.2).val = θ y.2.val := by
      rw [P.restrict, hj, map_one]
      apply ((TwistedSpace.ofAut θ).chart 1).injective
      refine (((TwistedSpace.ofAut θ).chart 1).apply_symm_apply
        ((TwistedSpace.ofAut θ).right 1 y.2.val)).trans ?_
      change 1 * θ y.2.val = θ y.2.val * 1
      rw [one_mul, mul_one]
    rw [hu, I.twist] at hh
    rw [hh, map_smul, smul_eq_mul]
    simp only [tracePoint, mul_assoc]
  let b := fun k : P.K => ℓ (Hecke.integratedAction dm σ hσ.1
    (P.traceKernel L hj g k.val) (A (I.ev k.val w)))
  have hinner (k : P.K) : (∫ y, H (F (y,k)) ∂dm.prod P.du) = b k := by
    have hsec : Integrable (fun y => H (F (y,k))) (dm.prod P.du) := by
      apply (hc.comp (hF.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
      refine HasCompactSupport.intro ((P.tracePoint_closed hj g k.val).isCompact_preimage
        f.hasCompactSupport) ?_
      intro y hy
      change H (F (y,k)) = 0
      rw [hcov, image_eq_zero_of_notMem_tsupport hy, zero_mul]
    rw [integral_prod _ hsec]
    unfold b
    rw [Hecke.integratedAction_dual]
    congr 1
    funext m
    simp only [hcov, traceKernel]
    rw [← integral_const_mul, ← integral_mul_const]
    congr 1
    funext u
    ring
  have hK : (∫ k, b k ∂P.dk) = ∑ x : P.TraceCosets L, P.traceMass L * b (Quotient.out x) := by
    apply TwistedVanDijk.integral_eq_sum_quotient_out P.dk (P.traceSubgroup L)
      (L.J.isOpen.preimage continuous_subtype_val).measurableSet
    intro k j hj'
    have hev : I.ev (k.val * j.val) w = I.ev k.val w :=
      (I.translate _ _ _).symm.trans (congrArg (I.ev k.val) (hw ⟨j.val, hj'⟩))
    simp only [b, Subgroup.coe_mul, hev, P.traceKernel_right L hj g k.val j.val hj']
  change Λ (Hecke.integratedAction dg π hπ.1 f (T w)) = ℓ (P.traceSection L dm hσ hj A _ g)
  rw [Hecke.integratedAction_dual,
    ← integral_mul_left_eq_self (fun x => f x * Λ (π x (T w))) g⁻¹]
  change (∫ x, H x ∂dg) = _
  have hp : (∫ x, H x ∂dg) = ∫ q, H (F q) ∂((dm.prod P.du).prod P.dk) := by
    conv_lhs => rw [← hm.map_eq]
    exact integral_map hm.measurable.aemeasurable hc.aestronglyMeasurable
  have hcomp : Integrable (fun q => H (F q)) ((dm.prod P.du).prod P.dk) := by
    apply (integrable_map_measure hc.aestronglyMeasurable hm.measurable.aemeasurable).mp
    rwa [hm.map_eq]
  rw [hp, integral_prod_symm _ hcomp]
  simp_rw [hinner]
  rw [hK]
  simp only [traceSection, _root_.map_sum, map_smul, smul_eq_mul]
  rfl

include I in
omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [LocallyCompactSpace M] [SecondCountableTopology M] in
theorem traceSection_lift (hj : ∀ m, P.j m = P.i m)
    (hr : ∀ m n, (P.root (m * n) : ℂ) = (P.root m : ℂ) * P.root n) :
    ∃ S : (P.TraceCosets L → V) →ₗ[ℂ] fixedVectors π L.J.toSubgroup,
      ∀ v g, I.ev g (S v).val = P.traceSection L dm hσ hj A v g := by
  classical
  have h (v : P.TraceCosets L → V) : ∃ w : fixedVectors π L.J.toSubgroup,
      ∀ g, I.ev g w.val = P.traceSection L dm hσ hj A v g := by
    let F := P.traceSection L dm hσ hj A v
    have hfix (j : L.J) (g : G) : F (g * j.val) = F g := by
      unfold F traceSection
      apply Finset.sum_congr rfl
      intro x _
      rw [P.traceKernel_left L hj g _ j.val j.property]
    have hcov (a : M) (u : P.U) (g : G) : F (P.i a * u.val * g) = (P.root a : ℂ) • σ a (F g) := by
      simp only [F, traceSection, _root_.map_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [P.traceKernel_covariance L hj hr, map_smul, LinearMap.smul_apply,
        Hecke.integratedAction_leftTranslate, map_smul, smul_comm]
    obtain ⟨w, hw⟩ := I.full F hcov L.J hfix
    refine ⟨⟨w, ?_⟩, hw⟩
    intro j
    apply I.injective
    funext g
    change I.ev g (π j.val w) = I.ev g w
    rw [I.translate, hw, hw]
    exact hfix j g
  choose S hS using h
  refine ⟨{ toFun := S, map_add' := ?_, map_smul' := ?_ }, hS⟩
  · intro v w
    apply Subtype.ext
    apply I.injective
    funext g
    simp only [Submodule.coe_add, map_add, hS, traceSection, Pi.add_apply, smul_add,
      Finset.sum_add_distrib]
  · intro c v
    apply Subtype.ext
    apply I.injective
    funext g
    change I.ev g (S (c • v)).val = I.ev g (c • (S v).val)
    simp only [map_smul, hS, traceSection, Pi.smul_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro x _
    exact smul_comm _ _ _

/-- The trace of a normalized induced section model, twisted by an involution. -/
theorem inductionTrace : InductionTraceStatement.{u,v,w,z} := by
  classical
  intro G _ _ _ _ _ _ _ _ _ M _ _ _ _ _ _ _ _ _ θ τ P dg _ dm _ hθ hj hi hr
    V _ _ W _ _ σ π hσ hπ A T I f φ hφ
  obtain ⟨L⟩ := P.traceLevel_nonempty f
  obtain ⟨S,hS⟩ := P.traceSection_lift L dm hσ I hj hr
  let Z := fixedVectors π L.J.toSubgroup
  let : FiniteDimensional ℂ Z := hπ.2 L.J
  let R : Z →ₗ[ℂ] (P.TraceCosets L → V) :=
    { toFun := fun w x => I.ev (P.traceRep L x) w.val
      map_add' := by intro a b; ext x; simp
      map_smul' := by intro c a; ext x; simp }
  let B := Hecke.integratedAction dg π hπ.1 f ∘ₗ T
  have hb : B.range ≤ Z := (LinearMap.range_comp_le_range _ _).trans
    (Hecke.integratedAction_range_le_fixedVectors dg π hπ.1 L.bi)
  rw [twistedDistribution_apply, FiniteRankEnd.trace_eq_subspace _ Z hb]
  have hfact : FiniteRankEnd.onSubspace B Z hb = S ∘ₗ R := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    apply I.injective
    funext g
    change I.ev g (Hecke.integratedAction dg π hπ.1 f (T w.val)) = I.ev g (S (R w)).val
    rw [hS]
    exact P.eval_traceSection L dg dm hσ hπ I hθ hj hi w.val w.property g
  refine (congrArg (LinearMap.trace ℂ Z) hfact).trans ?_
  rw [← FiniteRankEnd.trace_ofFactorization S R]
  let C := Character.finiteRankIntegratedAction dm σ hσ
  let K : P.TraceCosets L → P.TraceCosets L → finiteRankEnd V := fun x y =>
    P.traceMass L • ⟨(C (P.traceKernel L hj (P.traceRep L x) (P.traceRep L y))).val ∘ₗ A,
      (C _).property.comp_right _⟩
  have hblock : FiniteRankEnd.ofFactorization S R = FiniteRankEnd.blockOperator K := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    funext x
    rw [FiniteRankEnd.blockOperator_apply]
    exact hS v (P.traceRep L x)
  rw [hblock, FiniteRankEnd.trace_blockOperator, ← _root_.map_sum, twistedDistribution_apply]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  rw [Submodule.coe_sum, ← P.traceKernel_diag L hj φ hφ]
  apply LinearMap.ext
  intro v
  simp only [K, C, _root_.map_sum, map_smul, Submodule.coe_smul, Submodule.coe_sum,
    LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply]

end Langlands.Endoscopy.SimultaneousTransfer.ParabolicChart
