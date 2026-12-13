import Langlands.Covering.KazhdanPatterson.KPLiftRingEquiv
import Langlands.Covering.KazhdanPatterson.KPExceptionalRingEquiv
import Langlands.Covering.KazhdanPatterson.KPScalarPowerLiftReduction

/-! # Transport of lift existence with scalar power actions -/

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)
open MeasureTheory

attribute [local instance] trivialCoefficientAction

/-- The lift existence conclusion at fixed data with only scalar power actions prescribed. -/
def HasKPScalarPowerLift {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ} (hn : (n : F) ≠ 0)
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (ω : Fˣ →* ℂˣ)
    {W : Type} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear r F) W) : Prop :=
    let G := K.pointwiseMul (determinantTwist H c)
    letI := D.topology
    letI := D.isTopologicalGroup
    let Q := G.Extension ⧸ Subgroup.center G.Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    let Rep := KPGenuineSmoothRep.{0, 0} G D.topology ε
    ∃ L : Rep,
      (∀ (μ : Measure Q) [μ.IsHaarMeasure], L.obj.IsEssentiallySquareIntegrableModuloCenter μ) ∧
      (∀ (a : Fˣ) (v : L.obj), L.obj.representation (scalarPowerLift G n a) v = (ω a : ℂ) • v) ∧
      IsKPCharacterLift hn K H c D ε L.obj.representation π

/-- An algebraic isomorphism over a change of local field is automatically continuous
in both directions for any two topologies coming from local splittings. -/
theorem continuous_cover_equiv_of_projection
    {F E : Type} [Field F] [Field E] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [TopologicalSpace E] [IsTopologicalRing E] {r n : ℕ} (hn : (n : F) ≠ 0)
    {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
    {τ : CentralTwoCocycle (GeneralLinear r E) (rootsOfUnity n E)}
    (D : LocalSplitData (projection σ)) (D' : LocalSplitData (projection τ))
    (Φ : σ.Extension ≃* τ.Extension) (θ : GeneralLinear r F ≃ₜ* GeneralLinear r E)
    (hp : ∀ y, projection τ (Φ y) = θ (projection σ y)) :
    @Continuous _ _ D.topology D'.topology Φ ∧ @Continuous _ _ D'.topology D.topology Φ.symm := by
  have hA (a : rootsOfUnity n F) : a ^ n = 1 := Subtype.ext a.property
  have ht := LocalSplitData.topology_eq_of_powerMapOpenAtOne
    (localFieldPowerMapOpenAtOne_generalLinear n hn r)
    σ.ker_projection_le_center (σ.ker_projection_pow n hA) D (LocalSplitData.comap Φ θ hp D')
  rw [ht]
  exact ⟨LocalSplitData.continuous_comap Φ θ hp D', LocalSplitData.continuous_comap_symm Φ θ hp D'⟩

/-- Pullback preserves essential square integrability for all quotient Haar measures. -/
theorem essentiallySquareIntegrableModuloCenter_comp_equiv
    {G G' : Type} [Group G] [Group G'] [TopologicalSpace G] [TopologicalSpace G']
    [IsTopologicalGroup G] [IsTopologicalGroup G']
    [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]
    [MeasurableSpace (G' ⧸ Subgroup.center G')] [BorelSpace (G' ⧸ Subgroup.center G')]
    (e : G ≃ₜ* G') (V : SmoothRep.{0, 0, 0} ℂ G') (ha : V.IsAdmissible)
    (hs : ∀ (ν : Measure (G' ⧸ Subgroup.center G')) [ν.IsHaarMeasure],
      V.IsEssentiallySquareIntegrableModuloCenter ν)
    (ν : Measure (G ⧸ Subgroup.center G)) [ν.IsHaarMeasure] :
    (SmoothRep.of (V.representation.comp e.toMonoidHom)
      (isAdmissible_comp_continuousMulEquiv V.representation e ha).1).IsEssentiallySquareIntegrableModuloCenter ν := by
  have hadm := isAdmissible_comp_continuousMulEquiv V.representation e ha
  rw [SmoothRep.isEssentiallySquareIntegrableModuloCenter_iff_of_isAdmissible
    (SmoothRep.of (V.representation.comp e.toMonoidHom) hadm.1) ν hadm]
  let := (centralQuotientCongr e).isHaarMeasure_map ν
  obtain ⟨χ, ho, hχ⟩ := (SmoothRep.isEssentiallySquareIntegrableModuloCenter_iff_of_isAdmissible
    V (ν.map (centralQuotientCongr e)) ha).mp (hs _)
  exact ⟨χ.comp e.toMonoidHom, ho.preimage e.continuous,
    isSquareIntegrableModCenter_comp_continuousMulEquiv (V.twist χ ho).representation e ν hχ⟩

/-- An isomorphism of covers identifying the diagonal pairings transports existence
of a lift with prescribed scalar power actions. -/
def KPScalarPowerLiftTransportStatement : Prop :=
  ∀ (F E : Type) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [CharZero E]
    (e : F ≃+* E), Continuous e → Continuous e.symm →
  ∀ (r n : ℕ) (μ : rootsOfUnity n F ≃* rootsOfUnity n E)
    (hn : (n : F) ≠ 0) (hn' : (n : E) ≠ 0)
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (K' : CentralTwoCocycle (GeneralLinear r E) (rootsOfUnity n E))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (H' : Eˣ →* Eˣ →* rootsOfUnity n E) (c : ℤ),
    (∀ a b, H' (Units.map e.toMonoidHom a) (Units.map e.toMonoidHom b) = μ (H a b)) →
    let σ := K.pointwiseMul (determinantTwist H c)
    let τ := K'.pointwiseMul (determinantTwist H' c)
    ∀ (D : LocalSplitData (projection σ)) (D' : LocalSplitData (projection τ))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (ε' : FaithfulCoefficientCharacter (rootsOfUnity n E)),
      (∀ a, ε'.val (μ a) = ε.val a) →
      (∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u) →
      (∀ t u : Fin r → Eˣ, τ (diagonalUnits t, diagonalUnits u) = torusPairing H' c t u) →
      ∀ Φ : σ.Extension ≃* τ.Extension,
        (∀ y, projection τ (Φ y) = generalLinearRingEquiv e (projection σ y)) →
        (∀ a, Φ (inl σ a) = inl τ (μ a)) →
      ∀ (ω : Fˣ →* ℂˣ) (ω' : Eˣ →* ℂˣ), (∀ a, ω' (Units.map e.toMonoidHom a) = ω a) →
      ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear r F) W),
        HasKPScalarPowerLift hn' K' H' c D' ε' ω' (π.comp (generalLinearRingEquiv e).symm.toMonoidHom) →
        HasKPScalarPowerLift hn K H c D ε ω π

theorem kpScalarPowerLiftTransport : KPScalarPowerLiftTransportStatement := by
  intro F E _ _ _ _ _ _ _ _ _ _ e he he' r n μ hn hn' K K' H H' c hH σ τ D D' ε ε' hε
    hσ hτ Φ hp hi ω ω' hω W _ _ π hl
  let : TopologicalSpace σ.Extension := D.topology
  let : TopologicalSpace τ.Extension := D'.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : IsTopologicalGroup τ.Extension := D'.isTopologicalGroup
  let : MeasurableSpace (σ.Extension ⧸ Subgroup.center σ.Extension) := borel _
  let : BorelSpace (σ.Extension ⧸ Subgroup.center σ.Extension) := ⟨rfl⟩
  let : MeasurableSpace (τ.Extension ⧸ Subgroup.center τ.Extension) := borel _
  let : BorelSpace (τ.Extension ⧸ Subgroup.center τ.Extension) := ⟨rfl⟩
  let k : GeneralLinear r F ≃* GeneralLinear r E := generalLinearRingEquiv e
  obtain ⟨hc, hc'⟩ := continuous_cover_equiv_of_projection hn D D' Φ
    (generalLinearContinuousEquiv e he he') hp
  let j : σ.Extension ≃ₜ* τ.Extension := { Φ with continuous_toFun := hc, continuous_invFun := hc' }
  obtain ⟨L, hs, hpow, hlift⟩ := hl
  have hadm : L.obj.IsAdmissible := hlift.2.2.2.choose
  have ht := kpLiftRingEquiv F E e he he' r n μ hn hn' K K' H H' c hH D D' ε ε' hε j hp hi
    L.obj W L.obj.representation (π.comp k.symm.toMonoidHom) hlift
  have hπ : (π.comp k.symm.toMonoidHom).comp k.toMonoidHom = π := by
    ext x v
    change π (k.symm (k x)) v = _
    rw [k.symm_apply_apply]
  rw [hπ] at ht
  let M : KPGenuineSmoothRep.{0, 0} σ D.topology ε :=
    ⟨SmoothRep.of (L.obj.representation.comp j.toMonoidHom)
      (isAdmissible_comp_continuousMulEquiv L.obj.representation j hadm).1, ht.2.1⟩
  refine ⟨M, essentiallySquareIntegrableModuloCenter_comp_equiv j L.obj hadm hs, ?_, ht⟩
  intro a v
  have hA (z : rootsOfUnity n E) : z ^ n = 1 := Subtype.ext z.property
  have hm := map_sectionMap_diagonalUnits_pow_of_exponent e μ hH Φ hp hi hσ hτ hA
    (fun _ : Fin r => a)
  simp only [show ∀ (A : Type) [Field A] (z : Aˣ), (fun _ : Fin r => z) ^ n =
      (fun _ => z ^ n) from fun A _ z => funext (fun _ => Pi.pow_apply _ _ _),
    diagonalUnits_const_eq_scalar] at hm
  change L.obj.representation (Φ (scalarPowerLift σ n a)) v = (ω a : ℂ) • v
  rw [show Φ (scalarPowerLift σ n a) = scalarPowerLift τ n (Units.map e.toMonoidHom a) from hm,
    hpow, hω]

end Langlands.KazhdanPatterson
