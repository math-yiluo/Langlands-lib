import Langlands.Covering.KazhdanPatterson.KPUnipotentLiftConjugation
import Langlands.Group.GL.InversionUnipotentHaar
import Mathlib.MeasureTheory.Integral.Prod

/-! # Length-additive composition in a local central cover -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.GeneralLinear

universe u v w

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F] {r : ℕ}
  {W : Type v} [Group W] {E : Type w} [Group E]

/-- The lift of an inverse Weyl element followed by its lifted inversion unipotent. -/
def kpCoveredLocalInversionArgument (L : upperUnipotent r F →* W)
    (s : Equiv.Perm (Fin r)) (b : W) (x : InversionRoot s → F) : W :=
  let a := (inversionCoordinates (F := F) s).symm x
  b * L ⟨a.val, inversionUnipotent_le_upperUnipotent s a.property⟩

/-- The local inversion-coordinate integrand with a supplied inverse Weyl lift. -/
def kpCoveredLocalIntertwiningIntegrand (L : upperUnipotent r F →* W) (ι : W →* E)
    (s : Equiv.Perm (Fin r)) (b : W) (f : E → ℂ) (g : E) (x : InversionRoot s → F) : ℂ :=
  let a := (inversionCoordinates (F := F) s).symm x
  f (ι (b * L ⟨a.val, inversionUnipotent_le_upperUnipotent s a.property⟩) * g)

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

/-- The integral of the lifted local intertwining integrand for product additive measure. -/
def kpCoveredLocalIntertwiningIntegral (μ : Measure F) (L : upperUnipotent r F →* W)
    (ι : W →* E) (s : Equiv.Perm (Fin r)) (b : W) (f : E → ℂ) (g : E) : ℂ :=
  ∫ x, kpCoveredLocalIntertwiningIntegrand L ι s b f g x ∂(Measure.pi fun _ : InversionRoot s => μ)

variable {n : ℕ} (hn : (n : F) ≠ 0) {q : W →* GeneralLinear r F} (hq : Function.Surjective q)
  (hc : q.ker ≤ Subgroup.center W) (hk : ∀ z ∈ q.ker, z ^ n = 1)
  (μ : Measure F) [SigmaFinite μ] [μ.IsAddLeftInvariant]

/-- Under length additivity and absolute convergence, composition at a local place uses the
product of the inverse Weyl lifts in reverse order. The unipotent lift is the canonical splitting
in the central cover. -/
def KPCoveredLocalIntertwiningCompositionStatement
    {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F] {r : ℕ} {W : Type v} [Group W]
    {E : Type w} [Group E] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {n : ℕ}
    (hn : (n : F) ≠ 0) {q : W →* GeneralLinear r F} (hq : Function.Surjective q)
    (hc : q.ker ≤ Subgroup.center W) (hk : ∀ z ∈ q.ker, z ^ n = 1) (μ : Measure F) [SigmaFinite μ]
    [μ.IsAddLeftInvariant] : Prop :=
  let L := (glUpperUnipotentSplitting n hn q hq hc hk).default.val
  ∀ (ι : W →* E) (w₁ w₂ : Equiv.Perm (Fin r)),
    permutationInversionCount r (w₁ * w₂) =
      permutationInversionCount r w₁ + permutationInversionCount r w₂ →
    ∀ (b₁ b₂ : W), q b₁ = (permutation r F w₁)⁻¹ → q b₂ = (permutation r F w₂)⁻¹ →
    ∀ (f : E → ℂ) (g : E),
      Integrable (kpCoveredLocalIntertwiningIntegrand L ι (w₁ * w₂) (b₂ * b₁) f g)
        (Measure.pi fun _ : InversionRoot (w₁ * w₂) => μ) →
      kpCoveredLocalIntertwiningIntegral μ L ι (w₁ * w₂) (b₂ * b₁) f g =
        kpCoveredLocalIntertwiningIntegral μ L ι w₁ b₁
          (kpCoveredLocalIntertwiningIntegral μ L ι w₂ b₂ f) g

/-- The length-additive inversion product lifts to the product of the
two local inversion arguments in reverse order. -/
def KPCoveredLocalInversionArgumentMultiplicationStatement : Prop :=
  let L := (glUpperUnipotentSplitting n hn q hq hc hk).default.val
  ∀ (w₁ w₂ : Equiv.Perm (Fin r))
    (h : permutationInversionCount r (w₁ * w₂) =
      permutationInversionCount r w₁ + permutationInversionCount r w₂)
    (b₁ b₂ : W), q b₁ = (permutation r F w₁)⁻¹ →
    ∀ (x₂ : InversionRoot w₂ → F) (x₁ : InversionRoot w₁ → F),
    kpCoveredLocalInversionArgument L (w₁ * w₂) (b₂ * b₁)
      (inversionCoordinates (w₁ * w₂) (inversionProduct h
        ((inversionCoordinates w₂).symm x₂) ((inversionCoordinates w₁).symm x₁))) =
      kpCoveredLocalInversionArgument L w₂ b₂ x₂ * kpCoveredLocalInversionArgument L w₁ b₁ x₁

omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
theorem kpCoveredLocalInversionArgument_mul :
    KPCoveredLocalInversionArgumentMultiplicationStatement hn hq hc hk := by
  intro w₁ w₂ h b₁ b₂ hb₁ x₂ x₁
  let L := (glUpperUnipotentSplitting n hn q hq hc hk).default.val
  let a₂ := (inversionCoordinates (F := F) w₂).symm x₂
  let a₁ := (inversionCoordinates (F := F) w₁).symm x₁
  let A₂ : upperUnipotent r F := ⟨a₂.val, inversionUnipotent_le_upperUnipotent w₂ a₂.property⟩
  let A₁ : upperUnipotent r F := ⟨a₁.val, inversionUnipotent_le_upperUnipotent w₁ a₁.property⟩
  let a₂' : upperUnipotent r F :=
    ⟨permutation r F w₁ * a₂.val * (permutation r F w₁)⁻¹,
      inversionUnipotent_le_upperUnipotent (w₁ * w₂)
        (permutation_conj_mem_inversionUnipotent_mul h a₂.property)⟩
  have hq₁ : q b₁⁻¹ = permutation r F w₁ := by rw [map_inv, hb₁, inv_inv]
  have hm : q b₁⁻¹ * A₂.val * (q b₁⁻¹)⁻¹ ∈ upperUnipotent r F := by
    rw [hq₁]
    exact a₂'.property
  have hconj : (⟨q b₁⁻¹ * A₂.val * (q b₁⁻¹)⁻¹, hm⟩ : upperUnipotent r F) = a₂' := by
    apply Subtype.ext
    change q b₁⁻¹ * A₂.val * (q b₁⁻¹)⁻¹ = a₂'.val
    rw [hq₁]
  have hL : b₁⁻¹ * L A₂ * b₁ = L a₂' := by
    have h := conj_glUpperUnipotentSplitting hn hq hc hk b₁⁻¹ A₂ hm
    change b₁⁻¹ * L A₂ * (b₁⁻¹)⁻¹ = L ⟨_, hm⟩ at h
    simpa only [inv_inv, hconj] using h
  let a := (inversionCoordinates (F := F) (w₁ * w₂)).symm
    (inversionCoordinates (w₁ * w₂) (inversionProduct h a₂ a₁))
  have hprod :
      (⟨a.val, inversionUnipotent_le_upperUnipotent (w₁ * w₂) a.property⟩ :
          upperUnipotent r F) = a₂' * A₁ := by
    apply Subtype.ext
    exact congrArg (fun y : inversionUnipotent F (w₁ * w₂) => y.val)
      ((inversionCoordinates (F := F) (w₁ * w₂)).symm_apply_apply (inversionProduct h a₂ a₁))
  change b₂ * b₁ * L ⟨a.val, _⟩ = (b₂ * L A₂) * (b₁ * L A₁)
  rw [hprod, map_mul L, ← hL]
  group

theorem kpCoveredLocalIntertwiningComposition :
    KPCoveredLocalIntertwiningCompositionStatement (E := E) hn hq hc hk μ := by
  intro ι w₁ w₂ h b₁ b₂ hb₁ _ f g hint
  let L := (glUpperUnipotentSplitting n hn q hq hc hk).default.val
  let Φ (x : (InversionRoot w₂ → F) × (InversionRoot w₁ → F)) :=
    inversionCoordinates (w₁ * w₂)
      (inversionProduct h ((inversionCoordinates w₂).symm x.1) ((inversionCoordinates w₁).symm x.2))
  have hΦ := inversionProduct_measurePreserving (F := F) h μ
  let φ := kpCoveredLocalIntertwiningIntegrand L ι (w₁ * w₂) (b₂ * b₁) f g
  have hpt (x : (InversionRoot w₂ → F) × (InversionRoot w₁ → F)) :
      φ (Φ x) = kpCoveredLocalIntertwiningIntegrand L ι w₂ b₂ f
        (ι (kpCoveredLocalInversionArgument L w₁ b₁ x.2) * g) x.1 := by
    have harg : kpCoveredLocalInversionArgument L (w₁ * w₂) (b₂ * b₁) (Φ x) =
        kpCoveredLocalInversionArgument L w₂ b₂ x.1 *
          kpCoveredLocalInversionArgument L w₁ b₁ x.2 :=
      kpCoveredLocalInversionArgument_mul hn hq hc hk w₁ w₂ h b₁ b₂ hb₁ x.1 x.2
    change f (ι (kpCoveredLocalInversionArgument L (w₁ * w₂) (b₂ * b₁) (Φ x)) * g) =
      f (ι (kpCoveredLocalInversionArgument L w₂ b₂ x.1) *
        (ι (kpCoveredLocalInversionArgument L w₁ b₁ x.2) * g))
    rw [harg, map_mul, mul_assoc]
  let μ₂ := Measure.pi fun _ : InversionRoot w₂ => μ
  let μ₁ := Measure.pi fun _ : InversionRoot w₁ => μ
  have hInt : Integrable (fun x => φ (Φ x)) (μ₂.prod μ₁) :=
    (hΦ.integrable_comp hint.aestronglyMeasurable).mpr hint
  change (∫ x, φ x ∂(Measure.pi fun _ : InversionRoot (w₁ * w₂) => μ)) = _
  calc
    _ = ∫ x, φ (Φ x) ∂(μ₂.prod μ₁) := by
      change MeasurePreserving Φ _ _ at hΦ
      rw [← hΦ.map_eq]
      exact integral_map hΦ.measurable.aemeasurable (by rw [hΦ.map_eq]; exact hint.aestronglyMeasurable)
    _ = ∫ x₁, ∫ x₂, φ (Φ (x₂, x₁)) ∂μ₂ ∂μ₁ := integral_prod_symm _ hInt
    _ = _ := by
      simp_rw [hpt]
      rfl

end Langlands.KazhdanPatterson
