import Langlands.Covering.KazhdanPatterson.KPTraceComparisonStatement
import Langlands.Covering.KazhdanPatterson.KPTraceCharacterProjection
import Langlands.BaseChange.EllipticCharacterCentralProduct
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.Classification.UnitaryWeylRigidityProof

/-! # Restriction of the local trace identity to prescribed scalar powers -/

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis

attribute [local instance] trivialCoefficientAction

private theorem normalized_centerAverage {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]
    (μ : Measure (Subgroup.center G)) [μ.IsHaarMeasure] (ω : Subgroup.center G →* ℂˣ)
    (z : Subgroup.center G) (f : SchwartzBruhat G) :
    centerAverage μ ω ((ω z : ℂ)⁻¹ • Hecke.TestFunction.leftTranslate z.val f : SchwartzBruhat G) =
      centerAverage μ ω f := by
  funext g
  let y : SchwartzBruhat G := (ω z : ℂ)⁻¹ • Hecke.TestFunction.leftTranslate z.val f
  unfold centerAverage
  rw [← integral_mul_left_eq_self (μ := μ) (fun u : Subgroup.center G => y (u.val * g) * (ω u : ℂ)) z]
  apply integral_congr_ae
  filter_upwards with u
  change ((ω z : ℂ)⁻¹ * f (z.val⁻¹ * (↑(z * u) * g))) * (ω (z * u) : ℂ) = _
  rw [Subgroup.coe_mul, mul_assoc z.val, inv_mul_cancel_left, map_mul, Units.val_mul]
  field_simp

private theorem unitary_central_character {G W : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ G W)
    (ha : IsAdmissible τ) (hi : τ.IsIrreducible) (hu : IsUnitarizable τ) :
    ∃ χ : Subgroup.center G →* ℂˣ, (∀ z x, τ z.val x = (χ z : ℂ) • x) ∧
      ∀ z, ‖(χ z : ℂ)‖ = 1 := by
  obtain ⟨χ, ⟨_, hχ⟩, _⟩ := admissibleSchur_centralCharacter τ ha hi
  let := hi
  let : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) τ.asModule
  obtain ⟨x, hx⟩ := exists_ne (0 : W)
  exact ⟨χ, hχ, fun z => UnitaryWeylRigidity.norm_eq_one_of_isUnitarizable hu (hχ z) hx⟩

/-- The weighted local trace identity can be restricted to the terms with the prescribed
scalar-power action simultaneously for every matching pair. -/
def KPTraceScalarRestrictionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r n : ℕ} (hn : (n : F) ≠ 0) (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    let σ := K.pointwiseMul (determinantTwist H c)
    ∀ [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension] [T2Space σ.Extension]
      [LocallyCompactSpace σ.Extension] [TotallyDisconnectedSpace σ.Extension]
      [MeasurableSpace σ.Extension] [BorelSpace σ.Extension] [MeasurableSpace Fˣ]
      (μ : Measure σ.Extension) [μ.IsHaarMeasure] (μZ : Measure Fˣ)
      (μZt : Measure (Subgroup.center σ.Extension)) [μZt.IsHaarMeasure] (ω : Fˣ →* ℂˣ),
      (∀ z, ‖(ω z : ℂ)‖ = 1) →
    ∀ (L : SchwartzBruhat (GeneralLinear r F) → ℂ) {ι : Type} {W : ι → Type}
      [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
      (τ : ∀ i, Representation ℂ σ.Extension (W i)) (hτ : ∀ i, IsAdmissible (τ i)) (m : ι → ℂ),
      (∀ i, (τ i).IsIrreducible ∧ IsUnitarizable (τ i)) →
      (∀ (f : SchwartzBruhat (GeneralLinear r F)) (ft : SchwartzBruhat σ.Extension),
        AreKPCentralAverageMatching hn K H c ε μZ μZt ω f ft →
        Summable (fun i => m i * Character.distribution μ (τ i) (hτ i) ft) ∧
        L f = ∑' i, m i * Character.distribution μ (τ i) (hτ i) ft) →
      ∃ s : Set ι, (∀ i ∈ s, ∀ z x, τ i (scalarPowerLift σ n z) x = (ω z : ℂ) • x) ∧
        ∀ (f : SchwartzBruhat (GeneralLinear r F)) (ft : SchwartzBruhat σ.Extension),
          AreKPCentralAverageMatching hn K H c ε μZ μZt ω f ft →
          Summable (fun i : s => m i.val * Character.distribution μ (τ i.val) (hτ i.val) ft) ∧
          L f = ∑' i : s, m i.val * Character.distribution μ (τ i.val) (hτ i.val) ft

theorem kpTraceScalarRestriction : KPTraceScalarRestrictionStatement := by
  classical
  intro F _ _ _ _ r n hn K H c ε σ _ _ _ _ _ _ _ _ μ _ μZ μZt _ ω hω L ι W _ _ τ hτ m hu h
  choose χ hχ hnorm using fun i => unitary_central_character (τ i) (hτ i) (hu i).1 (hu i).2
  let Z : Fˣ → Subgroup.center σ.Extension := fun z =>
    ⟨_, scalarPowerLift_mem_center σ n (fun a => Subtype.ext a.property) z⟩
  let phase := fun z i => (ω z : ℂ)⁻¹ * (χ i (Z z) : ℂ)
  let X := {p : SchwartzBruhat (GeneralLinear r F) × SchwartzBruhat σ.Extension //
    AreKPCentralAverageMatching hn K H c ε μZ μZt ω p.1 p.2}
  let a := fun x : X => fun i => m i * Character.distribution μ (τ i) (hτ i) x.val.2
  have hphase (z i) : ‖phase z i‖ = 1 := by simp [phase, hnorm, hω]
  have ht (z) (x : X) : ∃ y : X, L y.val.1 = L x.val.1 ∧ ∀ i, a y i = phase z i * a x i := by
    let y := (ω z : ℂ)⁻¹ • Hecke.TestFunction.leftTranslate (Z z).val x.val.2
    have hy : AreKPCentralAverageMatching hn K H c ε μZ μZt ω x.val.1 y := by
      intro η hε hη
      have he : centerAverage μZt η y = centerAverage μZt η x.val.2 := by
        unfold y
        rw [← hη z (Z z).property]
        exact normalized_centerAverage μZt η (Z z) x.val.2
      rw [he]
      exact x.property η hε hη
    refine ⟨⟨(x.val.1, y), hy⟩, rfl, fun i => ?_⟩
    change m i * Character.distribution μ (τ i) (hτ i) y = _
    unfold y phase a
    rw [map_smul, smul_eq_mul, BaseChange.distribution_leftTranslate_of_scalar μ (τ i) (hτ i)
      (Z z).val (χ i (Z z)) (hχ i (Z z))]
    ring
  let s := {i | ∀ z, phase z i = 1}
  refine ⟨s, ?_, ?_⟩
  · intro i hi z x
    have he : (χ i (Z z) : ℂ) = ω z := ((inv_mul_eq_one₀ (ω z).ne_zero).mp (hi z)).symm
    exact (hχ i (Z z) x).trans (congrArg (· • x) he)
  · intro f ft hf
    refine ⟨(h f ft hf).1.subtype (· ∈ s), ?_⟩
    exact kpTraceCharacterProjection (fun x : X => L x.val.1) a phase hphase ht
      (fun x => (h _ _ x.property).1) (fun x => (h _ _ x.property).2) ⟨(f, ft), hf⟩

end Langlands.KazhdanPatterson
