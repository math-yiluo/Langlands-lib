import Langlands.Stabilization.Local.InductionKernel
import Langlands.Representation.Hecke.IntegratedConvolution
import Langlands.Representation.MatrixCoefficient.LawsProof

/-! # Evaluation by the twisted section kernel -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Local.InductionKernel

open GroupScheme Endoscopy.SimultaneousTransfer Weighted WeightedPadic Spectral
open HarmonicAnalysis Hecke.TestFunction
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

private theorem rearrange {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] {a : Measure A} {b : Measure B}
    {c : Measure C} {d : Measure D} [SFinite a] [SFinite b] [SFinite c]
    {p : A × B × C → D} (hp : MeasurePreserving p (a.prod (b.prod c)) d)
    {h : D → ℂ} (hh : Integrable h d) :
    (∫ x, h x ∂d) = ∫ z, ∫ x, ∫ y, h (p (x,y,z)) ∂b ∂a ∂c := by
  let q : (A × B) × C ≃ᵐ A × B × C := MeasurableEquiv.prodAssoc
  have ht := hp.comp (measurePreserving_prodAssoc a b c)
  have hi := ht.integrable_comp_of_integrable hh
  have he : (∫ x, h x ∂d) = ∫ x, (h ∘ (p ∘ q)) x ∂((a.prod b).prod c) := by
    have hm : AEStronglyMeasurable h (((a.prod b).prod c).map (p ∘ q)) := by
      change AEStronglyMeasurable h (((a.prod b).prod c).map (p ∘ MeasurableEquiv.prodAssoc))
      rw [ht.map_eq]
      exact hh.aestronglyMeasurable
    exact (congrArg (fun r => ∫ x, h x ∂r) ht.map_eq.symm).trans
      (integral_map ht.measurable.aemeasurable hm)
  rw [he, integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_left_ae] with z hz
  exact integral_prod _ hz

universe u
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
    {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (L : SourceLevi X M) (e : HeightImage M.α ≃+ Λ) (τ : TemperedOmega.{u} M)
    (R : ∀ s, sections L e τ 0 ≃ₗ[ℂ] sections L e τ s)
    (P : InducedAction Λ (rationalPoints X.G) (sections L e τ 0))
    (ν : RealTorus Λ)

private def modulate : Module.End ℂ (SchwartzBruhat (rationalPoints M.G)) :=
  let D := heightCoordinates (twistedHeight M.α) e 0
  heightMultiply D.linear D.loc D.origin (fun y => phase y ν)

private theorem modulate_apply (b : SchwartzBruhat (rationalPoints M.G)) (m : rationalPoints M.G) :
    modulate e ν b m = phase (e ((twistedHeight M.α).height m)) ν * b m := by
  let D := heightCoordinates (twistedHeight M.α) e 0
  change phase (D.origin + D.linear (Additive.ofMul m)) ν * b m = _
  change phase ((0 + e (twistedHeight M.α).origin) +
    e ((twistedHeight M.α).linear (Additive.ofMul m))) ν * b m = _
  rw [zero_add, HeightChart.height, map_add]

private theorem phase_mul (a m : rationalPoints M.G) :
    phase (e ((twistedHeight M.α).height (a * m))) ν =
      phase (e ((twistedHeight M.α).height a)) ν *
      phase (e ((twistedHeight M.α).height m)) ν := by
  have h : (twistedHeight M.α).height (a * m) =
      (twistedHeight M.α).height a + (twistedHeight M.α).height m := by
    let D := twistedHeight M.α
    change 0 + D.linear (Additive.ofMul a + Additive.ofMul m) =
      (0 + D.linear (Additive.ofMul a)) + (0 + D.linear (Additive.ofMul m))
    rw [map_add, zero_add, zero_add, zero_add]
  simp only [h, map_add, phase, AddSubgroup.coe_add, Complex.ofReal_add,
    add_mul, Complex.exp_add]

variable (f : SchwartzBruhat (rationalPoints X.G))
  (B : rationalPoints X.G → L.L.chart.K → SchwartzBruhat (rationalPoints M.G))
  (hB : InductionEntries.Values L f B) [CharZero F]

include hB in
private theorem columns (he : InductionEntries.Statement) :
    ∃ col : L.L.chart.K → τ.π →ₗ[ℂ] sections L e τ 0,
      ∀ k v x, (R ν (col k v)).val x = entry e τ ν (B x k) v := by
  obtain ⟨⟨J, -, hJ, -⟩, hcov, -⟩ := (he L f).2.2 B hB
  let T (k : L.L.chart.K) : τ.π →ₗ[ℂ] (rationalPoints X.G → τ.π) :=
    LinearMap.pi fun x => entry e τ ν (B x k)
  have hT (k : L.L.chart.K) (v : τ.π) : T k v ∈ sections L e τ ν := by
    constructor
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      have ho := J.isOpen.preimage (continuous_const.mul continuous_id :
        Continuous (fun y : rationalPoints X.G => x⁻¹ * y))
      filter_upwards [ho.mem_nhds (show x ∈ (fun y => x⁻¹ * y) ⁻¹'
        (J : Set (rationalPoints X.G)) by simp)] with y hy
      change entry e τ ν (B y k) v = entry e τ ν (B x k) v
      have eq := hJ x k (x⁻¹ * y) hy
      rw [mul_inv_cancel_left] at eq
      rw [eq]
    · intro a u x
      have h : modulate e ν (B (L.L.chart.i a * u.val * x) k) =
          inducingFactor L e ν a • leftTranslate a (modulate e ν (B x k)) := by
        apply Subtype.ext
        funext y
        obtain ⟨m, rfl⟩ : ∃ m, y = a * m := ⟨a⁻¹ * y, (mul_inv_cancel_left a y).symm⟩
        change modulate e ν (B (L.L.chart.i a * u.val * x) k) (a * m) =
          inducingFactor L e ν a * modulate e ν (B x k) (a⁻¹ * (a * m))
        rw [inv_mul_cancel_left, modulate_apply, modulate_apply, hcov, phase_mul, inducingFactor]
        ring
      let A := Hecke.integratedAction M.D.dg τ.π.representation τ.admissible.1
      change A (modulate e ν (B (L.L.chart.i a * u.val * x) k)) (τ.A v) =
        inducingFactor L e ν a • τ.π.representation a (A (modulate e ν (B x k)) (τ.A v))
      rw [h, map_smul, LinearMap.smul_apply]
      exact congrArg (inducingFactor L e ν a • ·) (Hecke.integratedAction_leftTranslate
        M.D.dg τ.π.representation τ.admissible.1 a _ (τ.A v))
  refine ⟨fun k => (R ν).symm.toLinearMap.comp ((T k).codRestrict _ (hT k)), ?_⟩
  intro k v x
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

omit [CharZero F] in
private theorem unipotent (w : sections L e τ ν) (u : L.L.chart.U) (k : L.L.chart.K) :
    w.val (u.val * k.val) = w.val k.val := by
  have h := w.property.2 1 u k.val
  have h₁ : inducingFactor L e ν 1 = 1 := by
    have hr : (L.L.chart.root 1 : ℂ) ≠ 0 := by exact_mod_cast (L.L.chart.positive 1).ne'
    have hh : (twistedHeight M.α).height 1 = 0 := by
      change 0 + (twistedHeight M.α).linear 0 = 0
      rw [map_zero, zero_add]
    simp [inducingFactor, hr, hh, phase]
  simpa only [map_one, one_mul, h₁, one_smul, Module.End.one_apply] using h

private def testDual (x : rationalPoints X.G) (ℓ : τ.π →ₗ[ℂ] ℂ) :
    sections L e τ 0 →ₗ[ℂ] ℂ where
  toFun w := ℓ ((R ν w).val x)
  map_add' a b := by rw [map_add]; exact map_add ℓ _ _
  map_smul' a b := by rw [map_smul]; exact map_smul ℓ _ _

omit [CharZero F] in
private theorem at_chart (hP : Induces L e τ R P)
    (w : sections L e τ 0) (x : rationalPoints X.G) (ℓ : τ.π →ₗ[ℂ] ℂ)
    (m : rationalPoints M.G) (k : L.L.chart.K) (u : L.L.chart.U) :
    testDual L e τ R ν x ℓ
      (P.ρ ν (x⁻¹ * (rationalTwist X.α).right (L.L.chart.j m) (u.val * k.val)) (P.origin ν w)) =
      ((X.D.ω k.val : ℂ) * (L.L.chart.root m : ℂ) *
        phase (e ((twistedHeight M.α).height m)) ν) *
          ℓ (τ.π.representation m (τ.A ((R ν w).val k.val))) := by
  have hu : X.D.ω u.val = 1 := L.measures.radical u.property
  change ℓ ((R ν (P.ρ ν _ (P.origin ν w))).val x) = _
  rw [hP.2 ν _ w x m (u.val * k.val) (mul_inv_cancel_left _ _),
    map_mul, hu, one_mul, unipotent, map_smul, smul_eq_mul]

include hB in
private theorem evaluate (hP : Induces L e τ R P) (hi : TwistedIwasawa.Statement)
    (w : sections L e τ 0) (x : rationalPoints X.G) (ℓ : τ.π →ₗ[ℂ] ℂ) :
    ℓ ((R ν ((P.integrated X.D.dg ν f).val w)).val x) =
      ∫ k : L.L.chart.K, (X.D.ω k.val : ℂ) *
        ℓ (entry e τ ν (B x k) ((R ν w).val k.val)) ∂L.L.chart.dk := by
  let ψ := testDual L e τ R ν x ℓ
  let v := P.origin ν w
  let H (g : rationalPoints X.G) := f g * ψ (P.ρ ν g v)
  have hc : Continuous H :=
    f.locallyConstant.continuous.mul
      (matrixCoefficient_isLocallyConstant (P.ρ ν) ψ v ((P.admissible ν).1 v)).continuous
  have hint : Integrable H X.D.dg :=
    hc.integrable_of_hasCompactSupport (f.hasCompactSupport.mul_right)
  have : SecondCountableTopology L.L.chart.U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology L.L.chart.K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : LocallyCompactSpace L.L.chart.U := L.L.chart.closed.locallyCompactSpace
  have : CompactSpace L.L.chart.K := isCompact_iff_compactSpace.mp L.L.chart.compact
  refine (Hecke.integratedAction_dual X.D.dg (P.ρ ν) (P.admissible ν).1 f v ψ).trans ?_
  refine (rearrange ((hi X).2.2 L x) hint).trans ?_
  apply integral_congr_ae
  filter_upwards with k
  change _ = (X.D.ω k.val : ℂ) * ℓ (Hecke.integratedAction M.D.dg
    τ.π.representation τ.admissible.1 (modulate e ν (B x k)) (τ.A ((R ν w).val k.val)))
  rw [Hecke.integratedAction_dual, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with m
  rw [modulate_apply, hB]
  let d (u : L.L.chart.U) := x⁻¹ * (rationalTwist X.α).right (L.L.chart.j m) (u.val * k.val)
  change (∫ u, f (d u) * testDual L e τ R ν x ℓ (P.ρ ν (d u) (P.origin ν w)) ∂L.L.chart.du) = _
  simp only [d, at_chart L e τ R P ν hP, integral_mul_const]
  ring

/-- Evaluation of the integrated twisted action by its columns. -/
theorem inductionKernel : Statement.{u} := by
  intro he hi F _ _ _ _ _ X M L E _ _ Λ e τ R P hP ν f B hB
  obtain ⟨col, hc⟩ := columns L e τ R ν f B hB he
  refine ⟨col, hc, ?_⟩
  intro w x ℓ
  simp only [hc]
  exact evaluate L e τ R P ν f B hB hP hi w x ℓ

end Langlands.Stabilization.Local.InductionKernel
