import Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaActions

/-! # Scalar comparison of the two cuspidal zeta actions -/

noncomputable section

set_option autoImplicit false

namespace Langlands.GodementJacquet.SimpleAlgebra

open MeasureTheory MeasureTheory.Measure Set Filter _root_.Topology
open Langlands.Automorphic.DivisionHeckeClass Langlands.HarmonicAnalysis Langlands.RankinSelberg

universe u

section SubgroupTest

variable {B : Type*} [Ring B] [TopologicalSpace B] [T2Space B] [MeasurableSpace Bˣ]

/-- The extension of a compact open subgroup's Haar-normalized characteristic test. -/
def normalizedSubgroupTest (η : Measure Bˣ) (hval : IsOpenEmbedding (Units.val : Bˣ → B))
    (K : OpenSubgroup Bˣ) (hK : IsCompact (K : Set Bˣ)) : SchwartzBruhat B :=
  let C := Units.val '' (K : Set Bˣ)
  have hc : IsCompact C := hK.image hval.continuous
  have ho : IsOpen C := hval.isOpenMap _ K.isOpen
  (η.real (K : Set Bˣ) : ℂ)⁻¹ • Hecke.TestFunction.characteristic ⟨hc.isClosed, ho⟩ hc

omit [TopologicalSpace B] [T2Space B] [MeasurableSpace Bˣ] in
private theorem units_val_mem_image_iff (S : Set Bˣ) (g : Bˣ) :
    (g : B) ∈ Units.val '' S ↔ g ∈ S := by
  constructor
  · rintro ⟨h, hh, he⟩
    exact (Units.ext he : h = g) ▸ hh
  · exact fun hg => ⟨g, hg, rfl⟩

@[simp] theorem normalizedSubgroupTest_apply (η : Measure Bˣ)
    (hval : IsOpenEmbedding (Units.val : Bˣ → B))
    (K : OpenSubgroup Bˣ) (hK : IsCompact (K : Set Bˣ)) (g : Bˣ) :
    normalizedSubgroupTest η hval K hK (g : B) =
      (K : Set Bˣ).indicator (fun _ => (η.real (K : Set Bˣ) : ℂ)⁻¹) g := by
  classical
  change (η.real (K : Set Bˣ) : ℂ)⁻¹ * (Units.val '' (K : Set Bˣ)).indicator
    (1 : B → ℂ) (g : B) = _
  rw [Set.indicator_apply, units_val_mem_image_iff, Set.indicator_apply]
  by_cases hg : g ∈ (K : Set Bˣ) <;> simp [hg]

end SubgroupTest

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)
  {B : Type u} [Ring B] [Algebra F.Carrier B] [FiniteDimensional F.Carrier B]
  [Algebra.IsCentral F.Carrier B] [IsSimpleRing B] {n : ℕ}
  [TopologicalSpace B] [T2Space B] [IsTopologicalRing B]
  [MeasurableSpace Bˣ] [BorelSpace Bˣ]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

omit [FiniteDimensional F.Carrier B] [Algebra.IsCentral F.Carrier B] [IsSimpleRing B]
  [IsTopologicalRing B] in
/-- A function constant on a normalized subgroup test has its constant value as integral
at every exponent, provided the norm order of the subgroup is zero. -/
theorem integral_normalizedSubgroupTest (η : Measure Bˣ) [η.IsHaarMeasure]
    (hval : IsOpenEmbedding (Units.val : Bˣ → B))
    (K : OpenSubgroup Bˣ) (hK : IsCompact (K : Set Bˣ)) (hKn : ∀ g ∈ K, simpleNormOrder T n g = 0)
    (f : Bˣ → ℂ) (c : ℂ) (hf : ∀ g ∈ K, f g = c) (s : ℂ) :
    (∫ g, unitMellinTest T n (normalizedSubgroupTest η hval K hK) s g * f g ∂η) = c := by
  have he (g : Bˣ) : unitMellinTest T n (normalizedSubgroupTest η hval K hK) s g * f g =
      (K : Set Bˣ).indicator (fun _ => (η.real (K : Set Bˣ) : ℂ)⁻¹ * c) g := by
    simp only [unitMellinTest, normalizedSubgroupTest_apply]
    by_cases hg : g ∈ K
    · simp [Set.indicator_of_mem hg, simpleWeight, hKn g hg, hf g hg]
    · simp [Set.indicator_of_notMem hg]
  have hη : (η.real (K : Set Bˣ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact ENNReal.toReal_ne_zero.mpr ⟨K.isOpen.measure_ne_zero _ ⟨1, K.one_mem⟩, hK.measure_ne_top⟩
  simp_rw [he]
  rw [integral_indicator_const _ K.isOpen.measurableSet, Complex.real_smul, ← mul_assoc,
    mul_inv_cancel₀ hη, one_mul]

omit [T2Space B] [BorelSpace Bˣ] in
private theorem ordinary_action_translate (hn : Module.finrank F.Carrier B = n ^ 2)
    (η : Measure Bˣ) [MeasurableMul Bˣ] [η.IsMulLeftInvariant]
    (ρ : Representation ℂ Bˣ V) (hρ : IsSmooth ρ)
    (hcofinal : ∀ K : OpenSubgroup Bˣ, ∃ L : OpenSubgroup Bˣ, IsCompact (L : Set Bˣ) ∧ L ≤ K)
    (s : ℂ) (P : SchwartzBruhat B → Module.End ℂ V)
    (hP : ∀ Φ : SchwartzBruhat B, HasWeakAction ρ η (unitMellinTest T n Φ s) id (P Φ))
    (g : Bˣ) (Φ : SchwartzBruhat B) :
    P (Hecke.TestFunction.pullback (unitLeftHomeomorph g⁻¹) Φ) =
      simpleWeight T n g s • ((ρ g).comp (P Φ)) := by
  let Ψ := Hecke.TestFunction.pullback (unitLeftHomeomorph g⁻¹) Φ
  apply LinearMap.ext
  intro v
  apply eq_of_smoothDual_eval_eq ρ hρ hcofinal
  intro ℓ
  let ℓg := smoothContragredient ρ g⁻¹ ℓ
  have ha (w : V) : ℓ.val (ρ g w) = ℓg.val w := by
    change _ = smoothDualPairing ρ (smoothContragredient ρ g⁻¹ ℓ) w
    rw [smoothDualPairing_action, inv_inv]
    rfl
  change ℓ.val (P Ψ v) = ℓ.val (simpleWeight T n g s • ρ g (P Φ v))
  rw [map_smul, smul_eq_mul, ha, hP Ψ ℓ v, hP Φ ℓg v, ← integral_const_mul]
  rw [← integral_mul_left_eq_self (fun k => unitMellinTest T n Ψ s k * ℓ.val (ρ (id k) v)) g]
  apply integral_congr_ae
  filter_upwards [] with k
  have hΨ : Ψ ((g * k : Bˣ) : B) = Φ (k : B) := by
    change Φ ((g⁻¹ : Bˣ).val * ((g : B) * (k : B))) = Φ (k : B)
    rw [← mul_assoc, Units.inv_mul, one_mul]
  simp only [unitMellinTest, hΨ, simpleWeight_mul T hn, id_eq, map_mul, Module.End.mul_apply, ha]
  ring

variable [MeasurableSpace B] [BorelSpace B]

/-- On the common strip, the operator exchange and compact subgroup projectors make the
transformed zeta action a scalar multiple of the ordinary action. -/
theorem exists_zetaAction_scalar (hn : Module.finrank F.Carrier B = n ^ 2)
    (μ : Measure B) [μ.IsAddHaarMeasure]
    (ρ : Representation ℂ Bˣ V) (hρ : IsAdmissible ρ) (hi : ρ.IsIrreducible)
    (s : ℂ) (Φhat : SchwartzBruhat B → B → ℂ)
    (P Q : SchwartzBruhat B → Module.End ℂ V)
    (hPQ : HasZetaActionPair T n μ ρ s Φhat P Q) :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B], ∃ c : ℂ, ∀ Φ, Q Φ = c • P Φ := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  have := T.fieldT2
  intro _
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F.Carrier) (A := B)
  have : SecondCountableTopology B := secondCountableTopology_of_finiteDimensional F.Carrier B
  have : SecondCountableTopology Bˣ := hval.isEmbedding.secondCountableTopology
  let η := simpleUnitHaar T μ
  have : η.IsHaarMeasure := simpleUnitHaar_isHaarMeasure T μ
  obtain ⟨hP, hQ, hcross⟩ := hPQ
  have hcofinal : ∀ K : OpenSubgroup Bˣ, ∃ L : OpenSubgroup Bˣ, IsCompact (L : Set Bˣ) ∧ L ≤ K :=
    fun K => simpleUnit_compactOpen_cofinal T K
  let U := simpleNormKernel T hn
  let C := {K : OpenSubgroup Bˣ // IsCompact (K : Set Bˣ) ∧ K ≤ U}
  let e (K : C) := normalizedSubgroupTest η hval K.val K.property.1
  let Fix (K : C) (v : V) := ∀ g ∈ K.val, ρ g v = v
  have existsFix (v : V) : ∃ K : C, Fix K v := by
    obtain ⟨K, hKv⟩ := hρ.1 v
    obtain ⟨L, hL, hLK⟩ := hcofinal (K ⊓ U)
    exact ⟨⟨L, hL, hLK.trans inf_le_right⟩, fun g hg => hKv ⟨g, (hLK hg).1⟩⟩
  have orderZero (K : C) (g : Bˣ) (hg : g ∈ K.val) : simpleNormOrder T n g = 0 :=
    (mem_simpleNormKernel T hn g).mp (K.property.2 hg)
  have fixes (K : C) (v : V) (hv : Fix K v) : P (e K) v = v := by
    apply eq_of_smoothDual_eval_eq ρ hρ.1 hcofinal
    intro ℓ
    rw [hP (e K) ℓ v]
    exact integral_normalizedSubgroupTest T η hval K.val K.property.1 (orderZero K)
      (fun g => ℓ.val (ρ g v)) (ℓ.val v) (fun g hg => congrArg ℓ.val (hv g hg)) s
  have imageFixed (K : C) (v : V) : Fix K (P (e K) v) := by
    intro k hk
    apply eq_of_smoothDual_eval_eq ρ hρ.1 hcofinal
    intro ℓ
    let ℓk := smoothContragredient ρ k⁻¹ ℓ
    have hl (w : V) : ℓ.val (ρ k w) = ℓk.val w := by
      change _ = smoothDualPairing ρ (smoothContragredient ρ k⁻¹ ℓ) w
      rw [smoothDualPairing_action, inv_inv]
      rfl
    rw [hl, hP (e K) ℓk v, hP (e K) ℓ v]
    let m := unitMellinTest T n (e K) s
    have hm (g : Bˣ) : m (k * g) = m g := by
      classical
      have hg : k * g ∈ (K.val : Set Bˣ) ↔ g ∈ (K.val : Set Bˣ) :=
        ⟨fun h => by simpa using K.val.mul_mem (K.val.inv_mem hk) h, K.val.mul_mem hk⟩
      have hw : simpleWeight T n k s = 1 := by simp [simpleWeight, orderZero K k hk]
      simp only [m, e, unitMellinTest, normalizedSubgroupTest_apply, simpleWeight_mul T hn, hw,
        one_mul]
      rw [Set.indicator_apply, hg, Set.indicator_apply]
    change (∫ g, m g * ℓk.val (ρ g v) ∂η) = ∫ g, m g * ℓ.val (ρ g v) ∂η
    calc
      _ = ∫ g, m (k * g) * ℓ.val (ρ (k * g) v) ∂η := by
        apply integral_congr_ae
        filter_upwards [] with g
        simp only [hm, map_mul, Module.End.mul_apply, hl]
      _ = _ := integral_mul_left_eq_self (fun g => m g * ℓ.val (ρ g v)) k
  have Qfixed (K : C) (v : V) (hv : Fix K v) : Fix K (Q (e K) v) := by
    have he := congrArg (fun A : Module.End ℂ V => A v) (hcross (e K) (e K))
    rw [Module.End.mul_apply, Module.End.mul_apply, fixes K v hv] at he
    rw [he]
    exact imageFixed K _
  have consistent (J K : C) (hJK : J.val ≤ K.val) (v : V) (hv : Fix K v) :
      Q (e J) v = Q (e K) v := by
    have he := congrArg (fun A : Module.End ℂ V => A v) (hcross (e J) (e K))
    rw [Module.End.mul_apply, Module.End.mul_apply, fixes K v hv,
      fixes J _ (fun g hg => Qfixed K v hv g (hJK hg))] at he
    exact he
  let inter (J K : C) : C := ⟨J.val ⊓ K.val, J.property.1.of_isClosed_subset
    (J.val ⊓ K.val).isClosed inf_le_left, inf_le_left.trans J.property.2⟩
  have eqChoice (J K : C) (v : V) (hJv : Fix J v) (hKv : Fix K v) : Q (e J) v = Q (e K) v :=
    (consistent (inter J K) J inf_le_left v hJv).symm.trans
      (consistent (inter J K) K inf_le_right v hKv)
  choose K hK using existsFix
  let Y (v : V) := Q (e (K v)) v
  have Y_apply (v : V) (J : C) (hJv : Fix J v) : Y v = Q (e J) v :=
    eqChoice (K v) J v (hK v) hJv
  let L : Module.End ℂ V :=
    { toFun := Y
      map_add' := by
        intro v w
        let J := inter (K v) (K w)
        have hv : Fix J v := fun g hg => hK v g hg.1
        have hw : Fix J w := fun g hg => hK w g hg.2
        have hadd : Fix J (v + w) := fun g hg => by rw [map_add, hv g hg, hw g hg]
        exact (Y_apply (v + w) J hadd).trans (by rw [Y_apply v J hv, Y_apply w J hw, map_add])
      map_smul' := by
        intro c v
        have hcv : Fix (K v) (c • v) := fun g hg => by rw [map_smul, hK v g hg]
        exact (Y_apply (c • v) (K v) hcv).trans (map_smul (Q (e (K v))) c v) }
  have Q_eq_P_L (Φ : SchwartzBruhat B) (v : V) : Q Φ v = P Φ (L v) := by
    have he := congrArg (fun A : Module.End ℂ V => A v) (hcross Φ (e (K v)))
    rw [Module.End.mul_apply, Module.End.mul_apply, fixes _ _ (hK v)] at he
    exact he
  have L_eq_Q (Φ : SchwartzBruhat B) (v : V) : L (P Φ v) = Q Φ v := by
    let J := inter (K (P Φ v)) (K (Q Φ v))
    have he := congrArg (fun A : Module.End ℂ V => A v) (hcross (e J) Φ)
    rw [Module.End.mul_apply, Module.End.mul_apply,
      fixes J _ (fun g hg => hK (Q Φ v) g hg.2)] at he
    exact (Y_apply (P Φ v) J (fun g hg => hK (P Φ v) g hg.1)).trans he
  let A : ρ.IntertwiningMap ρ :=
    { toLinearMap := L
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        intro v
        let Φ := Hecke.TestFunction.pullback (unitLeftHomeomorph g⁻¹) (e (K v))
        have hL : L (P Φ v) = P Φ (L v) := (L_eq_Q Φ v).trans (Q_eq_P_L Φ v)
        have hp : P Φ = simpleWeight T n g s • ((ρ g).comp (P (e (K v)))) :=
          ordinary_action_translate T hn η ρ hρ.1 hcofinal s P hP g (e (K v))
        rw [hp, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.comp_apply,
          LinearMap.comp_apply, fixes _ _ (hK v), fixes (K v) (L v) (Qfixed _ _ (hK v)), map_smul] at hL
        exact (smul_right_injective V (simpleWeight_ne_zero T g s)) hL }
  obtain ⟨c, hc, _⟩ := admissibleSchur_scalarEndomorphism ρ hρ hi A
  refine ⟨c, fun Φ => LinearMap.ext fun v => ?_⟩
  have hw : L v = c • v := congrArg (fun f : ρ.IntertwiningMap ρ => f v) hc
  rw [Q_eq_P_L, hw, map_smul]
  rfl

end Langlands.GodementJacquet.SimpleAlgebra
