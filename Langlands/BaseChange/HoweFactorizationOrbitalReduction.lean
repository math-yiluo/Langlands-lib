import Langlands.BaseChange.PadicMinimalElementParahoricData
import Langlands.BaseChange.SubfieldCommutantIntegralCoordinates
import Langlands.BaseChange.SubfieldOrbitalLemma
import Langlands.BaseChange.SubfieldPrincipalUnitParahoric
import Langlands.LocalField.PadicTowerModuleTopology

/-! # Parahoric orbital descent for the minimal factor in a Howe factorization -/

noncomputable section

namespace Langlands.BaseChange

open ValuativeRel IsLocalRing IsDiscreteValuationRing Langlands.BushnellKutzko
open Langlands.BushnellKutzko.SplitTypeJacquet Langlands.GeneralLinear Langlands.Unramified
open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula
open SubfieldCommutantGroup SubfieldCommutantParahoric SubfieldOrbitalDescent
open SubfieldOrbitalReduction SubfieldOrbitalLemma

universe u v w

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

section BlockShape

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {D : Type v} [Field D] [Algebra F D] [FiniteDimensional F D]
  {K : Type w} [Field K] [Algebra F K] [Algebra D K] [IsScalarTower F D K] {m : ℕ}

private theorem exists_constant_blockShape (hn : Module.finrank F K = m + 1) :
    ∃ B : BlockShape (m + 1),
      B.length = subfieldRamificationIndex F D * Module.finrank D K ∧
      ∀ j, B.size j = subfieldResidueDegree F D := by
  let t := subfieldRamificationIndex F D * Module.finrank D K
  let f := subfieldResidueDegree F D
  have htf : t * f = m + 1 := by
    calc
      t * f = (subfieldRamificationIndex F D * f) * Module.finrank D K := by
        dsimp only [t]
        ac_rfl
      _ = Module.finrank F D * Module.finrank D K := by
        rw [show f = subfieldResidueDegree F D from rfl, subfieldRamificationIndex_mul_residueDegree]
      _ = m + 1 := (Module.finrank_mul_finrank F D K).trans hn
  have hf : 0 < f := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at htf
    omega
  refine ⟨⟨t, fun _ => f, fun _ => hf, ?_⟩, rfl, fun _ => rfl⟩
  simpa using htf

end BlockShape

private def withIntegralChainCoordinates {F : Type u} [Field F] [ValuativeRel F]
    {D : Type v} [Field D] [ValuativeRel D] {n : ℕ} [Module D (Fin n → F)]
    (retainIntegral : Bool) (B : Module.Basis (Fin (Module.finrank D (Fin n → F))) D (Fin n → F))
    (P : Prop) : Prop :=
  if retainIntegral then
    (∀ x : Fin n → F, (∀ j, x j ∈ 𝒪[F]) ↔ ∀ i, B.repr x i ∈ 𝒪[D]) ∧ P
  else P

open Classical in
private def howeFactorizationOrbitalReductionProp (retainIntegral : Bool) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (D : PadicField.{v} p)
    [Algebra F.Carrier D.Carrier] [IsScalarTower (Padic p) F.Carrier D.Carrier]
    [FiniteDimensional F.Carrier D.Carrier]
    (K : Type w) [Field K] [Algebra F.Carrier K] [Algebra D.Carrier K]
    [IsScalarTower F.Carrier D.Carrier K] [FiniteDimensional F.Carrier K]
    (m : ℕ) (b : K ≃ₗ[F.Carrier] (Fin (m + 1) → F.Carrier))
    (π : F.canonicalTopologicalData.Integers) (hπ : Irreducible π)
    (δ : D.Carrierˣ) (y : (subfieldIntegers F.Carrier K)ˣ),
    IsMinimalOver F.Carrier D.Carrier (δ : D.Carrier) →
    (y : subfieldIntegers F.Carrier K) - 1 ∈ subfieldMaximalIdeal F.Carrier K →
    m + 1 < p →
    ∃ e : K ≃ₗ[F.Carrier] (Fin (m + 1) → F.Carrier),
      (∀ x, x ∈ subfieldIntegers F.Carrier K ↔ ∀ j, e x j ∈ 𝒪[F.Carrier]) ∧
      ((∀ x, x ∈ subfieldIntegers F.Carrier K ↔ ∀ j, b x j ∈ 𝒪[F.Carrier]) →
        Matrix.GeneralLinearGroup.toLin.symm
          (LinearMap.GeneralLinearGroup.ofLinearEquiv (b.symm.trans e)) ∈ Kint F.Carrier m) ∧
      let V := Fin (m + 1) → F.Carrier
      let : Module D.Carrier V := e.symm.toAddEquiv.module D.Carrier
      let : IsScalarTower F.Carrier D.Carrier V := e.symm.isScalarTower D.Carrier
      let C := subfieldCommutant F.Carrier D.Carrier (m + 1)
      let G := GL (Fin (m + 1)) F.Carrier
      let H := GL (Fin (Module.finrank D.Carrier V)) D.Carrier
      let γ := Matrix.GeneralLinearGroup.toLin.symm
        (unitsConj e (subfieldUnits F.Carrier K K
          (Units.map (algebraMap D.Carrier K) δ * subfieldIntegerUnits K y)))
      let T := twistedCentralizer (MonoidHom.id G) γ
      let Q := LeftQuotient T
      let f := subfieldResidueDegree F.Carrier D.Carrier
      let d := D.canonicalTopologicalData.ord (δ : D.Carrier)
      ∀ (s : ℕ) (α : BlockShape s)
        (hN : subfieldRamificationIndex F.Carrier D.Carrier * s = m + 1),
      let A := repeatShape α (subfieldRamificationIndex F.Carrier D.Carrier) (m + 1) hN
      ((¬ ∀ i, f ∣ α.size i) →
        ∀ [MeasurableSpace Q] (ν : Measure Q) (c : ℂ) (ω : G →* Circle)
          (hω : ∀ x ∈ T, ω x = 1),
        weightedOrbitalIntegral ω γ hω ν (fun x => c * rotationCosetIndicator hπ A (d * s) x) =
          0) ∧
      ((∀ i, f ∣ α.size i) →
        ∃ (θ : C ≃ₜ* H) (α' : BlockShape (Module.finrank D.Carrier V))
          (B : Module.Basis (Fin (Module.finrank D.Carrier V)) D.Carrier V)
          (z : H),
        withIntegralChainCoordinates retainIntegral B (α'.length = α.length ∧
        (∀ (i : Fin α'.length) (j : Fin α.length), (i : ℕ) = j → f * α'.size i = α.size j) ∧
        (∀ g : C, Matrix.toLin B B (θ g : Matrix _ _ D.Carrier) = subfieldLinearMap g) ∧
        (∀ g : C, Matrix.GeneralLinearGroup.det (g : G) =
          Units.map (Algebra.norm F.Carrier : D.Carrier →* F.Carrier)
            (Matrix.GeneralLinearGroup.det (θ g))) ∧
        Matrix.GeneralLinearGroup.toLin ((θ.symm z : C) : G) =
          unitsConj e (subfieldUnits F.Carrier K K (subfieldIntegerUnits K y)) ∧
        ((γ : Matrix (Fin (m + 1)) (Fin (m + 1)) F.Carrier).charpoly.Separable →
        let T' := twistedCentralizer (MonoidHom.id H) z
        let Q' := LeftQuotient T'
        ∀ [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
          (μ : Measure G) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
          (μ' : Measure H) [μ'.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ'] [μ'.IsOpenPosMeasure]
          [MeasurableSpace T] [BorelSpace T] (μT : Measure T)
          [μT.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μT] [μT.IsOpenPosMeasure]
          (μT' : Measure T') [μT'.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μT']
          [μT'.IsOpenPosMeasure],
        μT.map Subtype.val = μT'.map (fun t : T' => ((θ.symm t.1 : C) : G)) →
        ∀ [MeasurableSpace Q] [BorelSpace Q] [MeasurableSpace Q'] [BorelSpace Q']
          (ν : Measure Q) (ν' : Measure Q'),
        IsCompatible T μ μT ν → IsCompatible T' μ' μT' ν' →
        ∀ (ω : G →* Circle), Continuous ω →
        ∀ (hω : ∀ x ∈ T, ω x = 1),
        (∀ k ∈ J0 F.Carrier (blkOf A), ω k = 1) →
        let test : G → ℂ := fun x => ((μ (J0 F.Carrier (blkOf A))).toReal⁻¹ : ℝ) *
          rotationCosetIndicator hπ A (d * s) x
        Integrable (weightedOrbitFunction ω γ hω test) ν →
        let ω' := (ω.comp C.subtype).comp (θ.symm : H →* C)
        ∃ hω' : ∀ x ∈ T', ω' x = 1,
          weightedOrbitalIntegral ω γ hω ν test =
            weightedOrbitalIntegral ω' z hω' ν' (fun x =>
              ((μ' (J0 D.Carrier (blkOf α'))).toReal⁻¹ : ℝ) *
                if x ∈ J0 D.Carrier (blkOf α') then 1 else 0))))

/-- For a minimal scalar of `D/F` times a principal unit of `K`, take the normalized
rotation-coset test of a repeated block shape. Its weighted orbital integral vanishes
unless the residue degree of `D/F` divides every block. In the divisible case it
descends to the normalized parahoric test at the principal unit, in coordinates over
`D` that give the determinant-norm identity. -/
def HoweFactorizationOrbitalReductionStatement : Prop :=
  howeFactorizationOrbitalReductionProp.{u, v, w} false

/-- The parahoric descent with the additional property that the basis over `D`
identifies the image of the integers of `K` with the standard integral lattice over `D`. -/
def HoweFactorizationIntegralOrbitalReductionStatement : Prop :=
  howeFactorizationOrbitalReductionProp.{u, v, w} true

set_option maxHeartbeats 1300000 in
private theorem howeFactorizationOrbitalReductionWithBasis (retainIntegral : Bool) :
    howeFactorizationOrbitalReductionProp.{u, v, w} retainIntegral := by
  classical
  intro p _ F D _ _ _ K _ _ _ _ _ m b π hπ δ y hmin hy hsmall
  have hn : Module.finrank F.Carrier K = m + 1 := by simpa using b.finrank_eq
  have hDsmall : Module.finrank F.Carrier D.Carrier < p := by
    apply lt_of_le_of_lt
      (Nat.le_of_dvd (show 0 < Module.finrank F.Carrier K by rw [hn]; omega)
        (Module.finrank_dvd_finrank_right F.Carrier D.Carrier K))
    rwa [hn]
  have htame := padicSubfieldRamificationIndex_coprime_of_finrank_lt F D hDsmall
  obtain ⟨A₀, hlen, hsize⟩ := exists_constant_blockShape (D := D.Carrier) hn
  let : IsDiscreteValuationRing (subfieldIntegers F.Carrier K) :=
    subfieldIntegers_isDiscreteValuationRing F.Carrier K
  obtain ⟨ϖK, hϖK⟩ := exists_irreducible (subfieldIntegers F.Carrier K)
  obtain ⟨e, k, he, heK, hk, hlow, hdiag, hcoord⟩ :=
    subfieldPrincipalUnitParahoric F.Carrier D.Carrier K π hπ m b A₀ hlen hsize ϖK hϖK y hy
  refine ⟨e, he, heK, ?_⟩
  intro V _ _ C G H γ T Q f d s α hN A
  obtain ⟨hstab, hkc⟩ := hcoord
  have hγ : γ = Matrix.GeneralLinearGroup.toLin.symm
      (subfieldUnits F.Carrier D.Carrier V δ *
        Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.map (𝒪[F.Carrier]).subtype k)) := by
    dsimp only [γ]
    rw [hk, map_mul, map_mul]
    congr 2
    apply Units.ext
    apply LinearMap.ext
    intro x
    change e (algebraMap D.Carrier K (δ : D.Carrier) * e.symm x) =
      e ((δ : D.Carrier) • e.symm x)
    rw [Algebra.smul_def]
  obtain ⟨ϖ, hϖ, b₀, a, hδ, ha, hares, hcop⟩ :=
    padicMinimalElementParahoricData p F D π hπ δ hmin
  refine ⟨?_, ?_⟩
  · intro hnDiv _ ν c ω hω
    exact weightedOrbitalIntegral_eq_zero_of_not_dvd F D.Carrier hπ hϖ δ d b₀ a hδ ha hares
      hcop htame k hlow hdiag hkc A₀ hsize hstab α hN hnDiv γ hγ ω hω ν c
  · intro hdiv
    have hAstab := SubfieldParahoricFactorization.subfieldUnits_mem_stabilizer_repeatShape
      hπ A₀ hsize hstab α hN hdiv
    let L := compositionChain hπ A
    let φ := padicSubfieldIntegerEquiv F D
    let hφ := padicSubfieldIntegerEquiv_coe F D
    let θ₀ := commutantCoordinates φ hφ L hAstab
    let α' := commutantShape φ hφ L hAstab
    obtain ⟨B, hB₀, hB⟩ := subfieldCommutantIntegralCoordinates F.Carrier D.Carrier φ hφ
      (m + 1) L hAstab
    have hBint :
        ∀ x : V, (∀ j, x j ∈ 𝒪[F.Carrier]) ↔ ∀ i, B.repr x i ∈ 𝒪[D.Carrier] := by
      intro x
      have hx := hB₀ x
      rw [show L = compositionChain hπ A from rfl, compositionChain,
        LatticeChain.blockChain_lattice_zero, LatticeChain.mem_standardLattice] at hx
      exact hx
    let : IsModuleTopology F.Carrier D.Carrier := PadicField.padicTowerModuleTopology p F D
    let θ : C ≃ₜ* H := SubfieldCommutantTopology.continuousMulEquivOfToLin F.Carrier B θ₀ hB
    let z := θ ⟨Matrix.GeneralLinearGroup.map (𝒪[F.Carrier]).subtype k, hkc⟩
    have hz : ((θ.symm z : C) : G) = Matrix.GeneralLinearGroup.map (𝒪[F.Carrier]).subtype k := by
      simp [z]
    have hkeep (P : Prop) : withIntegralChainCoordinates retainIntegral B P ↔ P := by
      cases retainIntegral
      · rfl
      · exact ⟨And.right, fun hP => ⟨hBint, hP⟩⟩
    refine ⟨θ, α', B, z, (hkeep _).mpr ?_⟩
    refine ⟨length_commutantShape_repeatShape φ hφ hπ α hN hAstab,
      residueDegree_mul_commutantShape_size φ hφ hπ α hN hAstab, hB,
      det_eq_map_norm_det φ hφ L hAstab, ?_, ?_⟩
    · rw [hz, hk]
    · intro hreg T' Q' _ _ _ _ μ _ _ _ μ' _ _ _ _ _ μT _ _ _ μT' _ _ _ hmap
        _ _ _ _ ν ν' hν hν' ω hωc hω hωJ test hint ω'
      exact ⟨comp_symm_eq_one_of_central θ δ z ω _ hz γ hγ hω,
        weightedOrbitalIntegral_normalized_eq F D.Carrier hπ hϖ δ d b₀ a hδ ha hares hcop htame
          k hlow hdiag hkc A₀ hsize hstab α hN hdiv θ α'
          (mem_J0_repeatShape_iff φ hφ hπ α hN hAstab) z hz γ hγ hreg hmap hν hν' ω hωc hω hωJ hint⟩

/-- Proof of `HoweFactorizationOrbitalReductionStatement`. -/
theorem howeFactorizationOrbitalReduction : HoweFactorizationOrbitalReductionStatement.{u, v, w} :=
  howeFactorizationOrbitalReductionWithBasis false

/-- Proof of `HoweFactorizationIntegralOrbitalReductionStatement`. -/
theorem howeFactorizationIntegralOrbitalReduction :
    HoweFactorizationIntegralOrbitalReductionStatement.{u, v, w} :=
  howeFactorizationOrbitalReductionWithBasis true

end Langlands.BaseChange
