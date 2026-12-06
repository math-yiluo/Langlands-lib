import Langlands.BaseChange.AuxiliaryUnramifiedIntegers
import Langlands.BaseChange.CyclicInductionRankTransport
import Langlands.BaseChange.HoweFactorizationNormCharacter
import Langlands.BaseChange.IntegralRestrictionMultiplication
import Langlands.BaseChange.KappaTwistedTemperedOrbitalDensityReduction
import Langlands.BaseChange.PadicSubfieldNormalization
import Langlands.BaseChange.SubfieldCommutantGroup
import Langlands.BushnellKutzko.StratumSemilinearTransport

/-! # The descended orbital integral in restriction coordinates -/

noncomputable section

namespace Langlands.BaseChange

open BushnellKutzko IntermediateField LocalClassField MeasureTheory QuotientIntegration
  SubfieldCommutantGroup TraceFormula Unramified ValuativeRel
open scoped Matrix

universe u v

attribute [local instance] heckeFieldValuativeRel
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
    FiniteDimensional D ↥(E ⊔ D) := FiniteDimensional.right (Padic p) D ↥(E ⊔ D)

/-- In the integral commutant coordinates, the lower multiplication operator can be replaced
by the restriction from the compositum. The conjugation preserves the determinant-weighted
orbital integral using the transported compatible measures. -/
def HoweFactorizationLowerOrbitalTransportStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
    [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
    [FiniteDimensional F.Carrier K.Carrier]
    (E D : IntermediateField F.Carrier K.Carrier) [IsGalois F.Carrier E]
    (κ : F.Carrierˣ →* Circle) (a : K.Carrierˣ)
    (n : ℕ) (b : K.Carrier ≃ₗ[F.Carrier] (Fin n → F.Carrier)),
    F.canonicalTopologicalData.ramificationIndex =
      (intermediatePadicField F K E).canonicalTopologicalData.ramificationIndex →
    κ.ker = normSubgroup F.Carrier E →
    (∀ x, x ∈ subfieldIntegers F.Carrier K.Carrier ↔ ∀ j, b x j ∈ 𝒪[F.Carrier]) →
    let M := E ⊔ D
    let r := Module.finrank D ↥M
    let m := Module.finrank ↥M K.Carrier
    let κ' := κ.comp (normUnits F.Carrier D)
    let V := Fin n → F.Carrier
    let : Module D V := b.symm.toAddEquiv.module D
    let : IsScalarTower F.Carrier D V := b.symm.isScalarTower D
    let t := Module.finrank D V
    let C := subfieldCommutant F.Carrier D n
    let H := GL (Fin t) D
    ∀ (θ : C ≃* H) (B : Module.Basis (Fin t) D V) (z : H),
      (∀ x : V, (∀ j, x j ∈ 𝒪[F.Carrier]) ↔ ∀ i, B.repr x i ∈ 𝒪[D]) →
      (∀ g : C, Matrix.toLin B B (θ g : Matrix _ _ D) = subfieldLinearMap g) →
      Matrix.GeneralLinearGroup.toLin ((θ.symm z : C) : GL (Fin n) F.Carrier) =
        unitsConj b (subfieldUnits F.Carrier K.Carrier K.Carrier a) →
      ∃ (c : Module.Basis (Fin r) D ↥M) (d : Module.Basis (Fin m) ↥M K.Carrier)
        (ht : t = m * r) (k : GL (Fin (m * r)) 𝒪[D]),
        (∀ x : ↥M, x ∈ 𝒪[↥M] ↔ ∀ i, c.repr x i ∈ 𝒪[D]) ∧
        (∀ x : K.Carrier, x ∈ 𝒪[K.Carrier] ↔ ∀ i, d.repr x i ∈ 𝒪[↥M]) ∧
        let g := (GeneralLinear.reindex (R := D) (finCongr ht)).symm
          (Matrix.GeneralLinearGroup.map (𝒪[D]).subtype k)
        let z' := twistedConj (MonoidHom.id H) g⁻¹ z
        z' = restrictionEmbeddingAtRank c ht (multiplicationMatrix d a) ∧
        (κ'.comp Matrix.GeneralLinearGroup.det) g = 1 ∧
        ∀ [MeasurableSpace H] [BorelSpace H]
          (μ : Measure H) [μ.IsMulLeftInvariant]
          (μT : Measure (glCentralizer z)) [μT.IsMulRightInvariant]
          (ν : Measure (LeftQuotient (glCentralizer z))),
          IsCompatible (glCentralizer z) μ μT ν →
          let μT' := μT.map (twistedCentralizerConj (MonoidHom.id H) g⁻¹ z)
          let ν' := ν.map (twistedQuotientConj (MonoidHom.id H) g⁻¹ z)
          IsCompatible (glCentralizer z') μ μT' ν' ∧
          ∀ φ : H → ℂ, kappaOrbitalIntegral κ' z' ν' φ = kappaOrbitalIntegral κ' z ν φ

/-- The lower transport in prescribed integral bases of `ED/D` and `K/ED`.
The conjugation carries the full commutant action into the same tower basis. -/
def HoweFactorizationLowerOrbitalTransportInBasesStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
    [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
    [FiniteDimensional F.Carrier K.Carrier]
    (E D : IntermediateField F.Carrier K.Carrier) [IsGalois F.Carrier E]
    (κ : F.Carrierˣ →* Circle) (a : K.Carrierˣ)
    (n : ℕ) (b : K.Carrier ≃ₗ[F.Carrier] (Fin n → F.Carrier)),
    F.canonicalTopologicalData.ramificationIndex =
      (intermediatePadicField F K E).canonicalTopologicalData.ramificationIndex →
    κ.ker = normSubgroup F.Carrier E →
    (∀ x, x ∈ subfieldIntegers F.Carrier K.Carrier ↔ ∀ j, b x j ∈ 𝒪[F.Carrier]) →
    let M := E ⊔ D
    let r := Module.finrank D ↥M
    let m := Module.finrank ↥M K.Carrier
    let κ' := κ.comp (normUnits F.Carrier D)
    let V := Fin n → F.Carrier
    let : Module D V := b.symm.toAddEquiv.module D
    let : IsScalarTower F.Carrier D V := b.symm.isScalarTower D
    let t := Module.finrank D V
    let C := subfieldCommutant F.Carrier D n
    let H := GL (Fin t) D
    ∀ (c : Module.Basis (Fin r) D ↥M) (d : Module.Basis (Fin m) ↥M K.Carrier),
      (∀ x : ↥M, x ∈ 𝒪[↥M] ↔ ∀ i, c.repr x i ∈ 𝒪[D]) →
      (∀ x : K.Carrier, x ∈ 𝒪[K.Carrier] ↔ ∀ i, d.repr x i ∈ 𝒪[↥M]) →
      ∃ ht : t = m * r,
        let bD : V ≃ₗ[D] K.Carrier := b.symm.toAddEquiv.linearEquiv D
        let B₀ := ((restrictionTowerBasis c d).map bD.symm).reindex (finCongr ht).symm
        ∀ (θ : C ≃* H) (B : Module.Basis (Fin t) D V) (z : H),
          (∀ x : V, (∀ j, x j ∈ 𝒪[F.Carrier]) ↔ ∀ i, B.repr x i ∈ 𝒪[D]) →
          (∀ g : C, Matrix.toLin B B (θ g : Matrix _ _ D) = subfieldLinearMap g) →
          Matrix.GeneralLinearGroup.toLin ((θ.symm z : C) : GL (Fin n) F.Carrier) =
            unitsConj b (subfieldUnits F.Carrier K.Carrier K.Carrier a) →
          ∃ k : GL (Fin (m * r)) 𝒪[D],
            let g := (GeneralLinear.reindex (R := D) (finCongr ht)).symm
              (Matrix.GeneralLinearGroup.map (𝒪[D]).subtype k)
            let z' := twistedConj (MonoidHom.id H) g⁻¹ z
            (∀ x : C, Matrix.toLin B₀ B₀ (g * θ x * g⁻¹).val = subfieldLinearMap x) ∧
            z' = restrictionEmbeddingAtRank c ht (multiplicationMatrix d a) ∧
            (κ'.comp Matrix.GeneralLinearGroup.det) g = 1 ∧
            ∀ [MeasurableSpace H] [BorelSpace H]
              (μ : Measure H) [μ.IsMulLeftInvariant]
              (μT : Measure (glCentralizer z)) [μT.IsMulRightInvariant]
              (ν : Measure (LeftQuotient (glCentralizer z))),
              IsCompatible (glCentralizer z) μ μT ν →
              let μT' := μT.map (twistedCentralizerConj (MonoidHom.id H) g⁻¹ z)
              let ν' := ν.map (twistedQuotientConj (MonoidHom.id H) g⁻¹ z)
              IsCompatible (glCentralizer z') μ μT' ν' ∧
              ∀ φ : H → ℂ, kappaOrbitalIntegral κ' z' ν' φ = kappaOrbitalIntegral κ' z ν φ

set_option maxHeartbeats 1500000 in
/-- Proof of `HoweFactorizationLowerOrbitalTransportInBasesStatement`. -/
theorem howeFactorizationLowerOrbitalTransportInBases :
    HoweFactorizationLowerOrbitalTransportInBasesStatement.{u, v} := by
  intro p _ F K _ _ _ E D _ κ a n b he hκ hb M r m κ' V _ _ t C H c d hc hd
  let DP := intermediatePadicField F K D
  let MP := intermediatePadicField F K M
  have hb' (x : K.Carrier) : x ∈ 𝒪[K.Carrier] ↔ ∀ j, b x j ∈ 𝒪[F.Carrier] := by
    have hx : x ∈ (subfieldIntegers F.Carrier K.Carrier).toSubring ↔
        ∀ j, b x j ∈ 𝒪[F.Carrier] := hb x
    rw [(padicSubfieldNormalization p F K).1] at hx
    exact hx
  let bD : V ≃ₗ[D] K.Carrier := b.symm.toAddEquiv.linearEquiv D
  let : Module.Free D ↥M := Module.Free.of_basis c
  have ht : t = m * r := bD.finrank_eq.trans
    ((Module.finrank_mul_finrank D ↥M K.Carrier).symm.trans (Nat.mul_comm r m))
  refine ⟨ht, ?_⟩
  intro _ B₀ θ B z hB hmat hz
  let BC := restrictionTowerBasis c d
  let B₁ := (B.map bD).reindex (finCongr ht)
  have hB₁ (x : K.Carrier) : x ∈ 𝒪[K.Carrier] ↔ ∀ i, B₁.repr x i ∈ 𝒪[D] := by
    rw [hb', hB]
    simp only [B₁, Module.Basis.repr_reindex_apply, Module.Basis.map_repr]
    change (∀ i : Fin t, B.repr (b x) i ∈ 𝒪[D]) ↔
      ∀ i : Fin (m * r), B.repr (b x) ((finCongr ht).symm i) ∈ 𝒪[D]
    exact (finCongr ht).symm.surjective.forall
  obtain ⟨k, hk⟩ :=
    exists_integralChangeOfBasis BC B₁ (restrictionTowerBasis_isIntegral c d hc hd) hB₁
  let ρ := GeneralLinear.reindex (R := D) (finCongr ht)
  let g₀ := Matrix.GeneralLinearGroup.map (𝒪[D]).subtype k
  let g := ρ.symm g₀
  have hg : g.val = B₀.toMatrix B := by
    apply Matrix.ext
    intro i j
    change g₀.val (finCongr ht i) (finCongr ht j) = B₀.repr (B j) i
    rw [hk]
    simp only [Module.Basis.toMatrix_apply, B₀, B₁, Module.Basis.repr_reindex_apply,
      Module.Basis.map_repr, Module.Basis.reindex_apply, Module.Basis.map_apply,
      Equiv.symm_apply_apply, Equiv.symm_symm]
    rfl
  have hcoord (x : C) :
      Matrix.toLin B₀ B₀ (g * θ x * g⁻¹).val = subfieldLinearMap x :=
    (toLin_conj_of_basisChange B₀ B hg).trans (hmat x)
  have hmatrix : (restrictionEmbeddingAtRank c ht (multiplicationMatrix d a)).val =
      LinearMap.toMatrix B₀ B₀ (subfieldLinearMap (θ.symm z)) := by
    rw [restrictionEmbeddingAtRank, MonoidHom.comp_apply, restrictionEmbedding_eq_multiplicationMatrix]
    apply Matrix.ext
    intro i j
    change Algebra.leftMulMatrix BC (a : K.Carrier) (finCongr ht i) (finCongr ht j) = _
    have hxa (v : V) : subfieldLinearMap (θ.symm z) v = b ((a : K.Carrier) * b.symm v) :=
      congrArg (fun u : (Module.End F.Carrier V)ˣ => (u : Module.End F.Carrier V) v) hz
    rw [Algebra.leftMulMatrix_eq_repr_mul, LinearMap.toMatrix_apply, hxa]
    simp only [B₀, Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply,
      Module.Basis.map_repr, Module.Basis.map_apply, Equiv.symm_symm, LinearEquiv.symm_symm]
    congr 2
    change BC.repr ((↑a : K.Carrier) * BC (finCongr ht j)) =
      BC.repr (b.symm (b ((↑a : K.Carrier) * b.symm (b (BC (finCongr ht j))))))
    simp only [LinearEquiv.symm_apply_apply]
  have hconj : twistedConj (MonoidHom.id H) g⁻¹ z =
      restrictionEmbeddingAtRank c ht (multiplicationMatrix d a) := by
    change g⁻¹⁻¹ * z * g⁻¹ = _
    rw [inv_inv]
    apply Units.ext
    apply (Matrix.toLin B₀ B₀).injective
    have hcz := hcoord (θ.symm z)
    rw [θ.apply_symm_apply] at hcz
    rw [hcz, hmatrix, Matrix.toLin_toMatrix]
  have hdet : Matrix.GeneralLinearGroup.det g =
      Units.map (𝒪[D]).subtype (Matrix.GeneralLinearGroup.det k) := by
    rw [← Matrix.GeneralLinearGroup.map_det]
    apply Units.ext
    exact Matrix.det_reindex_self (finCongr ht).symm g₀.val
  have hweight : (κ'.comp Matrix.GeneralLinearGroup.det) g = 1 := by
    change κ' (Matrix.GeneralLinearGroup.det g) = 1
    apply (kappa_eq_one_iff_dvd_order DP MP κ'
      (howeCompositum_ramificationIndex_eq F K E D he)
      (howeFactorizationNormCharacter p F K E D κ he hκ) _).mpr
    rw [hdet]
    change (r : ℤ) ∣ DP.canonicalTopologicalData.ord
      (((Matrix.GeneralLinearGroup.det k : 𝒪[D]ˣ) : 𝒪[D]) : D)
    rw [ord_coe_unit DP]
    exact dvd_zero _
  refine ⟨k, hcoord, hconj, hweight, ?_⟩
  intro _ _ μ _ μT _ ν hν μT' ν'
  refine ⟨isCompatible_twistedQuotientConj (MonoidHom.id H) g⁻¹ z μT μ ν hν, ?_⟩
  intro φ
  rw [kappaOrbitalIntegral_twistedQuotientConj κ' g⁻¹ z ν φ, inv_inv, hweight]
  simp

set_option maxHeartbeats 1500000 in
/-- Proof of `HoweFactorizationLowerOrbitalTransportStatement`. -/
theorem howeFactorizationLowerOrbitalTransport : HoweFactorizationLowerOrbitalTransportStatement.{u, v} := by
  intro p _ F K _ _ _ E D _ κ a n b he hκ hb M r m κ' V _ _ t C H θ B z hB hmat hz
  let DP := intermediatePadicField F K D
  let MP := intermediatePadicField F K M
  obtain ⟨c, hc⟩ := PadicField.TopologicalData.exists_integralBasis
    DP.canonicalTopologicalData MP.canonicalTopologicalData
  obtain ⟨d, hd⟩ := PadicField.TopologicalData.exists_integralBasis
    MP.canonicalTopologicalData K.canonicalTopologicalData
  obtain ⟨ht, h⟩ :=
    howeFactorizationLowerOrbitalTransportInBases p F K E D κ a n b he hκ hb c d hc hd
  obtain ⟨k, -, h⟩ := h θ B z hB hmat hz
  exact ⟨c, d, ht, k, hc, hd, h⟩

end Langlands.BaseChange
