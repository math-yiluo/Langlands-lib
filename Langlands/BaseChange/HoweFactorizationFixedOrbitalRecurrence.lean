import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.BaseChange.HoweFactorizationLowerOrbitalTransport
import Langlands.BaseChange.HoweFactorizationRotationOrbitalRecurrence

/-! # The rotation-parahoric orbital recurrence in fixed coordinates -/

noncomputable section

namespace Langlands.BaseChange

open BushnellKutzko BushnellKutzko.SplitTypeJacquet GeneralLinear IntermediateField
open LocalClassField MeasureTheory QuotientIntegration TraceFormula
open SubfieldCommutantGroup SubfieldCommutantParahoric SubfieldOrbitalDescent SubfieldOrbitalReduction
open Unramified ValuativeRel
open scoped IntermediateField Matrix

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
  [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
  [FiniteDimensional F.Carrier K.Carrier]

private local instance (L : IntermediateField F.Carrier K.Carrier) :
    FiniteDimensional (Padic p) L := FiniteDimensional.trans (Padic p) F.Carrier L

private local instance (L : IntermediateField F.Carrier K.Carrier) :
    IsScalarTower (Padic p) L K.Carrier := IsScalarTower.of_algebraMap_eq fun _ => rfl

private abbrev intermediatePadicField (L : IntermediateField F.Carrier K.Carrier) : PadicField p :=
  ⟨L⟩

private local instance (L : IntermediateField F.Carrier K.Carrier) : TopologicalSpace L :=
  (intermediatePadicField F K L).canonicalTopologicalData.topology

private local instance (L : IntermediateField F.Carrier K.Carrier) : ValuativeRel L :=
  (intermediatePadicField F K L).canonicalTopologicalData.valuativeRel

private local instance (L : IntermediateField F.Carrier K.Carrier) : IsNonarchimedeanLocalField L :=
  (intermediatePadicField F K L).canonicalTopologicalData.localField

private local instance (E D : IntermediateField F.Carrier K.Carrier) : Algebra D ↥(E ⊔ D) :=
  (inclusion le_sup_right).toAlgebra

private local instance (E D : IntermediateField F.Carrier K.Carrier) :
    IsScalarTower D ↥(E ⊔ D) K.Carrier := IsScalarTower.of_algebraMap_eq fun _ => rfl

private local instance (E D : IntermediateField F.Carrier K.Carrier) :
    IsScalarTower (Padic p) D ↥(E ⊔ D) := IsScalarTower.of_algebraMap_eq fun _ => rfl

private local instance (E D : IntermediateField F.Carrier K.Carrier) :
    FiniteDimensional D ↥(E ⊔ D) :=
  FiniteDimensional.right (Padic p) D ↥(E ⊔ D)

open Classical in
/-- The normalized rotation-parahoric tests in the upper group vanish outside
shapes divisible by the relative residue-degree factor. In the divisible case
the lower orbital integrals use one restriction representative and one pair of
compatible measures for all shapes. -/
def HoweFactorizationFixedOrbitalRecurrenceStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
    [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
    [FiniteDimensional F.Carrier K.Carrier]
    (E : IntermediateField F.Carrier K.Carrier) [IsGalois F.Carrier E]
    (κ : F.Carrierˣ →* Circle) (δ : K.Carrierˣ) (y : (subfieldIntegers F.Carrier K.Carrier)ˣ)
    (π : F.canonicalTopologicalData.Integers) (hπ : Irreducible π)
    (n : ℕ) (b : K.Carrier ≃ₗ[F.Carrier] (Fin (n + 1) → F.Carrier)),
    F.canonicalTopologicalData.ramificationIndex =
      (intermediatePadicField F K E).canonicalTopologicalData.ramificationIndex →
    κ.ker = normSubgroup F.Carrier E →
    (y : subfieldIntegers F.Carrier K.Carrier) - 1 ∈ subfieldMaximalIdeal F.Carrier K.Carrier →
    n + 1 < p →
    let D := F.Carrier⟮(δ : K.Carrier)⟯
    let δ₀ := AdjoinSimple.gen F.Carrier (δ : K.Carrier)
    let δD : Dˣ := Units.mk0 δ₀ (fun h => δ.ne_zero (congrArg Subtype.val h))
    let M := E ⊔ D
    let e := subfieldRamificationIndex F.Carrier D
    let f := subfieldResidueDegree F.Carrier D
    let r := Module.finrank F.Carrier E
    let m := Module.finrank E K.Carrier
    let r' := Module.finrank D ↥M
    let m' := Module.finrank ↥M K.Carrier
    let f' := f / Nat.gcd r f
    let s := r * (m / e)
    let a := (intermediatePadicField F K E).canonicalTopologicalData.ord
      (determinant (multiplicationMatrix (Module.finBasis E K.Carrier)
        (δ * subfieldIntegerUnits K.Carrier y)) : E)
    let κ' := κ.comp (normUnits F.Carrier D)
    IsMinimalOver F.Carrier D δ₀ →
    κ'.ker = normSubgroup D ↥M ∧
    ∃ (hN : e * s = n + 1) (b₁ : K.Carrier ≃ₗ[F.Carrier] (Fin (n + 1) → F.Carrier)),
      (∀ x, x ∈ subfieldIntegers F.Carrier K.Carrier ↔ ∀ j, b₁ x j ∈ 𝒪[F.Carrier]) ∧
      ((∀ x, x ∈ subfieldIntegers F.Carrier K.Carrier ↔ ∀ j, b x j ∈ 𝒪[F.Carrier]) →
        Matrix.GeneralLinearGroup.toLin.symm
          (LinearMap.GeneralLinearGroup.ofLinearEquiv (b.symm.trans b₁)) ∈ Kint F.Carrier n) ∧
      let V := Fin (n + 1) → F.Carrier
      let : Module D V := b₁.symm.toAddEquiv.module D
      let : IsScalarTower F.Carrier D V := b₁.symm.isScalarTower D
      let C := subfieldCommutant F.Carrier D (n + 1)
      let G := GL (Fin (n + 1)) F.Carrier
      let H := GL (Fin (Module.finrank D V)) D
      let γ := Matrix.GeneralLinearGroup.toLin.symm
        (unitsConj b₁ (subfieldUnits F.Carrier K.Carrier K.Carrier
          (Units.map (algebraMap D K.Carrier).toMonoidHom δD * subfieldIntegerUnits K.Carrier y)))
      let T := twistedCentralizer (MonoidHom.id G) γ
      let Q := LeftQuotient T
      let ω := κ.comp (Matrix.GeneralLinearGroup.det : G →* F.Carrierˣ)
      let t := Module.finrank D V
      let bD : V ≃ₗ[D] K.Carrier := b₁.symm.toAddEquiv.linearEquiv D
      ∀ (c : Module.Basis (Fin r') D ↥M) (d : Module.Basis (Fin m') ↥M K.Carrier),
        (∀ x : ↥M, x ∈ 𝒪[↥M] ↔ ∀ i, c.repr x i ∈ 𝒪[D]) →
        (∀ x : K.Carrier, x ∈ 𝒪[K.Carrier] ↔ ∀ i, d.repr x i ∈ 𝒪[↥M]) →
        ∃ ht : t = m' * r',
        let B₀ := ((restrictionTowerBasis c d).map bD.symm).reindex (finCongr ht).symm
        let θ₀ := subfieldCommutantEquiv.trans (Matrix.GeneralLinearGroup.toLin' B₀).symm
        let z₀ := restrictionEmbeddingAtRank c ht (multiplicationMatrix d (subfieldIntegerUnits K.Carrier y))
        let T₀ := glCentralizer z₀
        let Q₀ := LeftQuotient T₀
        ((γ : Matrix (Fin (n + 1)) (Fin (n + 1)) F.Carrier).charpoly.Separable →
        ∀ [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
          (μ : Measure G) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
          (μ' : Measure H) [μ'.IsHaarMeasure] [μ'.IsMulRightInvariant]
          [MeasurableSpace T] [BorelSpace T] (μT : Measure T)
          [μT.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μT] [μT.IsOpenPosMeasure]
          (μT₀ : Measure T₀) [μT₀.IsHaarMeasure] [μT₀.IsMulRightInvariant],
        μT.map Subtype.val = μT₀.map (fun x : T₀ => ((θ₀.symm x.val : C) : G)) →
        ∀ [MeasurableSpace Q] [BorelSpace Q] (ν : Measure Q)
          (ν₀ : @Measure Q₀ (leftQuotientMeasurableSpace T₀)),
        IsCompatible T μ μT ν → IsCompatible T₀ μ' μT₀ ν₀ →
        ∀ (hω : ∀ x ∈ T, ω x = 1) (α : BlockShape (m / e)),
        let β := scaleBlockShape r Module.finrank_pos α
        let A := repeatShape β e (n + 1) hN
        let test : G → ℂ := fun x => ((μ (J0 F.Carrier (blkOf A))).toReal⁻¹ : ℝ) *
          rotationCosetIndicator hπ A ((r : ℤ) * a) x
        ((¬ ∀ i, f' ∣ α.size i) → weightedOrbitalIntegral ω γ hω ν test = 0) ∧
        ((∀ i, f' ∣ α.size i) →
          ∃ (α' : BlockShape m') (β' : BlockShape t),
            α'.length = α.length ∧ β'.length = α'.length ∧
            (∀ (i : Fin α'.length) (j : Fin α.length), (i : ℕ) = j → f' * α'.size i = α.size j) ∧
            (∀ (i : Fin β'.length) (j : Fin α'.length), (i : ℕ) = j → β'.size i = r' * α'.size j) ∧
            (Integrable (weightedOrbitFunction ω γ hω test) ν →
              weightedOrbitalIntegral ω γ hω ν test = kappaOrbitalIntegral κ' z₀ ν₀ (fun x =>
                ((μ' (J0 D (blkOf β'))).toReal⁻¹ : ℝ) * if x ∈ J0 D (blkOf β') then 1 else 0))))

set_option maxHeartbeats 2400000 in
/-- Proof of `HoweFactorizationFixedOrbitalRecurrenceStatement`. -/
theorem howeFactorizationFixedOrbitalRecurrence :
    HoweFactorizationFixedOrbitalRecurrenceStatement.{u, v} := by
  classical
  intro p _ F K _ _ _ E _ κ δ y π hπ n b he hκ hy hp D δ₀ δD M e f r m r' m' f' s a κ' hmin
  obtain ⟨hNorm, hN, b₁, hb₁, hchange, hrec⟩ :=
    howeFactorizationRotationOrbitalRecurrence p F K E κ δ y π hπ n b he hκ hy hp hmin
  refine ⟨hNorm, hN, b₁, hb₁, hchange, ?_⟩
  intro V _ _ C G H γ T Q ω t bD c d hc hd
  obtain ⟨ht, htransport⟩ := howeFactorizationLowerOrbitalTransportInBases p F K E D κ
    (subfieldIntegerUnits K.Carrier y) (n + 1) b₁ he hκ hb₁ c d hc hd
  refine ⟨ht, ?_⟩
  intro B₀ θ₀ z₀ T₀ Q₀ hreg _ _ _ _ μ _ _ _ μ' _ _ _ _ μT _ _ _ μT₀ _ _ hmap
    _ _ ν ν₀ hν hν₀ hω α β A test
  have hθ₀ (x : C) : Matrix.toLin B₀ B₀ (θ₀ x).val = subfieldLinearMap x := by
    have hx : Matrix.GeneralLinearGroup.toLin' B₀ (θ₀ x) = subfieldCommutantEquiv x :=
      (Matrix.GeneralLinearGroup.toLin' B₀).apply_symm_apply _
    apply LinearMap.ext
    intro v
    rw [Matrix.toLin_apply]
    have heval := congrArg (fun u : (Module.End D V)ˣ => u.val v) hx
    change (Matrix.GeneralLinearGroup.toLin' B₀ (θ₀ x)).toLinearEquiv v = _ at heval
    rw [Matrix.GeneralLinearGroup.toLin'_apply, Fintype.linearCombination_apply] at heval
    exact heval
  obtain ⟨hzero, heq⟩ := hrec α
  refine ⟨fun hn => hzero hn ν _ hω, ?_⟩
  intro hf
  obtain ⟨α', θ, β', B, z, hlen, hlen', hsize, hsize', hB, hmat, hz, hOrb⟩ := heq hf
  obtain ⟨k, hcoord, hconj, -, htrans⟩ := htransport θ.toMulEquiv B z hB hmat hz
  refine ⟨α', β', hlen, hlen', hsize, hsize', ?_⟩
  intro hint
  let g := (GeneralLinear.reindex (R := D) (finCongr ht)).symm
    (Matrix.GeneralLinearGroup.map (𝒪[D]).subtype k)
  let φ : H → ℂ := fun x => ((μ' (J0 D (blkOf β'))).toReal⁻¹ : ℝ) *
    if x ∈ J0 D (blkOf β') then 1 else 0
  have hcomparison (w : H) (hw : w = twistedConj (MonoidHom.id H) g⁻¹ z) :
      ∀ (μw : Measure (glCentralizer w)) [μw.IsHaarMeasure] [μw.IsMulRightInvariant],
        μT.map Subtype.val = μw.map (fun x : glCentralizer w => ((θ₀.symm x.val : C) : G)) →
        ∀ (νw : @Measure (LeftQuotient (glCentralizer w)) (leftQuotientMeasurableSpace (glCentralizer w))),
          IsCompatible (glCentralizer w) μ' μw νw →
          weightedOrbitalIntegral ω γ hω ν test = kappaOrbitalIntegral κ' w νw φ := by
    subst w
    intro μw _ _ hmapw νw hνw
    let j := twistedCentralizerConj (MonoidHom.id H) g⁻¹ z
    let jQ := twistedQuotientConj (MonoidHom.id H) g⁻¹ z
    let μz := μw.map j.symm
    let : μz.IsMulRightInvariant := isMulRightInvariant_map j.symm μw
    let : μz.IsHaarMeasure := j.symm.isHaarMeasure_map μw
    have hmapz : μT.map Subtype.val = μz.map (fun x : glCentralizer z => ((θ.symm x.val : C) : G)) := by
      have hm : Measurable (fun x : glCentralizer z => ((θ.symm x.val : C) : G)) :=
        (continuous_subtype_val.comp (θ.symm.continuous.comp continuous_subtype_val)).measurable
      have hjm : Measurable (j.symm : _ → _) := j.symm.continuous.measurable
      rw [hmapw, show μz = μw.map j.symm from rfl, Measure.map_map hm hjm]
      congr 1
      funext x
      let cₓ : C := θ.symm (j.symm x).val
      have hx := congrArg Subtype.val (j.apply_symm_apply x)
      change g⁻¹⁻¹ * (j.symm x).val * g⁻¹ = x.val at hx
      rw [inv_inv] at hx
      have hxc : g * θ cₓ * g⁻¹ = x.val := by
        simpa only [cₓ, ContinuousMulEquiv.apply_symm_apply] using hx
      have hθxc : θ₀ cₓ = x.val := by
        apply Units.ext
        apply (Matrix.toLin B₀ B₀).injective
        rw [hθ₀, ← hxc]
        exact (hcoord cₓ).symm
      change (θ₀.symm x.val : G) = cₓ
      rw [← hθxc, θ₀.symm_apply_apply]
    let : T2Space H := LocalFieldTopology.generalLinear_t2Space D t
    let : LocallyCompactSpace H := LocalFieldTopology.generalLinear_locallyCompactSpace D t
    let : SecondCountableTopology H := LocalFieldTopology.generalLinear_secondCountableTopology D t
    have hzClosed := isClosed_twistedCentralizer (MonoidHom.id H) continuous_id z
    let : LocallyCompactSpace (glCentralizer z) := hzClosed.locallyCompactSpace
    let : SecondCountableTopology (glCentralizer z) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
    let : μ'.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ'
    let : μz.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μz
    let : MeasurableSpace (LeftQuotient (glCentralizer z)) := leftQuotientMeasurableSpace _
    let : BorelSpace (LeftQuotient (glCentralizer z)) := leftQuotient_borelSpace _
    let : MeasurableSpace (LeftQuotient (glCentralizer (twistedConj (MonoidHom.id H) g⁻¹ z))) :=
      leftQuotientMeasurableSpace _
    let : BorelSpace (LeftQuotient (glCentralizer (twistedConj (MonoidHom.id H) g⁻¹ z))) :=
      leftQuotient_borelSpace _
    obtain ⟨νz, hνz⟩ := compatibleMeasureExists _ hzClosed μ' μz
    obtain ⟨hω', hvalue⟩ := hOrb hreg μ μ' μT μz hmapz ν νz hν hνz hω hint
    obtain ⟨hνw', hOrb'⟩ := htrans μ' μz νz hνz
    have he : μz.map j = μw := MeasurableEquiv.map_map_symm j.toHomeomorph.toMeasurableEquiv
    have hνw'' : νw = νz.map jQ := by
      have hwClosed := isClosed_twistedCentralizer (MonoidHom.id H) continuous_id
        (twistedConj (MonoidHom.id H) g⁻¹ z)
      have h := IsCompatible.smul_eq_smul hwClosed hνw hνw' (a := 1) (b := 1)
        (one_smul _ _).symm (he.trans (one_smul _ _).symm)
      simpa only [one_smul] using h.symm
    rw [hνw'', hOrb' φ]
    have hk : ∀ x ∈ glCentralizer z, (κ'.comp GeneralLinear.determinant) x = 1 := hω'
    calc
      _ = weightedOrbitalIntegral (κ'.comp GeneralLinear.determinant) z hk νz φ := hvalue
      _ = kappaOrbitalIntegral κ' z νz φ := by
        unfold kappaOrbitalIntegral
        symm
        exact dite_eq_left hk
  exact hcomparison z₀ hconj.symm μT₀ hmap ν₀ hν₀

end Langlands.BaseChange
