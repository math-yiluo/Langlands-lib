import Langlands.BaseChange.HoweFactorizationDeterminantOrder
import Langlands.BaseChange.HoweFactorizationNormCharacter
import Langlands.BaseChange.HoweFactorizationOrbitalReduction
import Langlands.BaseChange.HoweFactorizationParahoricShapes

/-! # The rotation-parahoric orbital comparison in a tame Howe factorization -/

noncomputable section

namespace Langlands.BaseChange

open BushnellKutzko BushnellKutzko.SplitTypeJacquet GeneralLinear IntermediateField
open LocalClassField MeasureTheory QuotientIntegration TraceFormula
open SubfieldCommutantGroup SubfieldCommutantParahoric SubfieldOrbitalDescent SubfieldOrbitalReduction
open Unramified ValuativeRel
open scoped IntermediateField Matrix

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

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
/-- In the rotation-parahoric orbital comparison, the exponent is the upper
determinant order multiplied by `[E:F]`. The lower shape comes from division by
the residue-degree factor and multiplication by `[ED:D]`. The lower determinant
weight is given by the norm pullback. -/
def HoweFactorizationRotationOrbitalRecurrenceStatement : Prop :=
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
      let ω' := κ'.comp (Matrix.GeneralLinearGroup.det : H →* Dˣ)
      ∀ α : BlockShape (m / e),
        let β := scaleBlockShape r Module.finrank_pos α
        let A := repeatShape β e (n + 1) hN
        ((¬ ∀ i, f' ∣ α.size i) →
          ∀ [MeasurableSpace Q] (ν : Measure Q) (c : ℂ) (hω : ∀ x ∈ T, ω x = 1),
          weightedOrbitalIntegral ω γ hω ν (fun x =>
            c * rotationCosetIndicator hπ A ((r : ℤ) * a) x) = 0) ∧
        ((∀ i, f' ∣ α.size i) →
          ∃ (α' : BlockShape m') (θ : C ≃ₜ* H) (β' : BlockShape (Module.finrank D V))
            (B : Module.Basis (Fin (Module.finrank D V)) D V) (z : H),
          α'.length = α.length ∧ β'.length = α'.length ∧
          (∀ (i : Fin α'.length) (j : Fin α.length), (i : ℕ) = j → f' * α'.size i = α.size j) ∧
          (∀ (i : Fin β'.length) (j : Fin α'.length), (i : ℕ) = j → β'.size i = r' * α'.size j) ∧
          (∀ x : V, (∀ j, x j ∈ 𝒪[F.Carrier]) ↔ ∀ i, B.repr x i ∈ 𝒪[D]) ∧
          (∀ g : C, Matrix.toLin B B (θ g : Matrix _ _ D) = subfieldLinearMap g) ∧
          Matrix.GeneralLinearGroup.toLin ((θ.symm z : C) : G) =
            unitsConj b₁ (subfieldUnits F.Carrier K.Carrier K.Carrier
              (subfieldIntegerUnits K.Carrier y)) ∧
          ((γ : Matrix (Fin (n + 1)) (Fin (n + 1)) F.Carrier).charpoly.Separable →
          let T' := twistedCentralizer (MonoidHom.id H) z
          let Q' := LeftQuotient T'
          ∀ [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
            (μ : Measure G) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
            (μ' : Measure H) [μ'.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ'] [μ'.IsOpenPosMeasure]
            [MeasurableSpace T] [BorelSpace T] (μT : Measure T)
            [μT.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μT] [μT.IsOpenPosMeasure]
            (μT' : Measure T') [μT'.IsMulRightInvariant]
            [IsFiniteMeasureOnCompacts μT'] [μT'.IsOpenPosMeasure],
          μT.map Subtype.val = μT'.map (fun t : T' => ((θ.symm t.1 : C) : G)) →
          ∀ [MeasurableSpace Q] [BorelSpace Q] [MeasurableSpace Q'] [BorelSpace Q']
            (ν : Measure Q) (ν' : Measure Q'),
          IsCompatible T μ μT ν → IsCompatible T' μ' μT' ν' →
          ∀ (hω : ∀ x ∈ T, ω x = 1),
          let test : G → ℂ := fun x => ((μ (J0 F.Carrier (blkOf A))).toReal⁻¹ : ℝ) *
            rotationCosetIndicator hπ A ((r : ℤ) * a) x
          Integrable (weightedOrbitFunction ω γ hω test) ν →
          ∃ hω' : ∀ x ∈ T', ω' x = 1,
            weightedOrbitalIntegral ω γ hω ν test =
              weightedOrbitalIntegral ω' z hω' ν' (fun x =>
                ((μ' (J0 D (blkOf β'))).toReal⁻¹ : ℝ) * if x ∈ J0 D (blkOf β') then 1 else 0)))

set_option maxHeartbeats 2400000 in
/-- Proof of `HoweFactorizationRotationOrbitalRecurrenceStatement`. -/
theorem howeFactorizationRotationOrbitalRecurrence :
    HoweFactorizationRotationOrbitalRecurrenceStatement.{u, v} := by
  intro p _ F K _ _ _ E _ κ δ y π hπ n b he hκ hy hp D δ₀ δD M e f r m r' m' f' s a κ' hmin
  let EP := intermediatePadicField F K E
  let DP := intermediatePadicField F K D
  let d := DP.canonicalTopologicalData.ord (δD : D)
  have hrank : Module.finrank F.Carrier K.Carrier = n + 1 := by simpa using b.finrank_eq
  obtain ⟨hN, -, -, hExp, hShape⟩ := howeFactorizationParahoricShapes p F K E D he
  obtain ⟨-, hOrder, -, -⟩ := howeFactorizationDeterminantOrder p F K E
    (δ * subfieldIntegerUnits K.Carrier y) δ y he rfl hmin m m'
    (Module.finBasis E K.Carrier) (Module.finBasis ↥M K.Carrier)
  have hae : (e : ℤ) * a = (m : ℤ) * d := hOrder
  have hExp' : d * (s : ℤ) = (r : ℤ) * a := hExp a d hae
  have hN' : e * s = n + 1 := hN.trans hrank
  obtain ⟨b₁, hb₁, hchange, hdesc⟩ := howeFactorizationIntegralOrbitalReduction
    p F DP K.Carrier n b π hπ δD y hmin hy hp
  refine ⟨howeFactorizationNormCharacter p F K E D κ he hκ, hN', b₁, hb₁, hchange, ?_⟩
  intro V _ _ C G H γ T Q ω ω' α β A
  obtain ⟨hdiv, hLower⟩ := hShape α
  obtain ⟨hzero, heq⟩ := hdesc s β hN'
  constructor
  · intro hn _ ν c hω
    rw [← hExp']
    exact hzero (fun h => hn (hdiv.mp h)) ν c ω hω
  · intro hf
    obtain ⟨α', hlen, hsize, hexact⟩ := hLower hf
    obtain ⟨θ, β', B, z, hB, hlen', hsize', hmat, hdet, hz, hOrb⟩ := heq (hdiv.mpr hf)
    let bD : V ≃ₗ[D] K.Carrier := b₁.symm.toAddEquiv.linearEquiv D
    have hrankD : Module.finrank D V = Module.finrank D K.Carrier := bD.finrank_eq
    let βD : BlockShape (Module.finrank D K.Carrier) :=
      ⟨β'.length, β'.size, β'.positive, β'.sum_eq.trans hrankD⟩
    have hsize₁ (i : Fin α'.length) (j : Fin α.length) (hij : (i : ℕ) = j) :
        f' * α'.size i = α.size j := by
      rw [hsize i, show Fin.cast hlen i = j from Fin.ext hij]
    have hsize₂ (i : Fin β'.length) (j : Fin α'.length) (hij : (i : ℕ) = j) :
        β'.size i = r' * α'.size j := by
      exact hexact βD hlen' (fun i => hsize' i (Fin.cast hlen' i) rfl) i j hij
    refine ⟨α', θ, β', B, z, hlen, hlen'.trans hlen.symm, hsize₁, hsize₂, hB, hmat, hz, ?_⟩
    intro hreg T' Q' _ _ _ _ μ _ _ _ μ' _ _ _ _ _ μT _ _ _ μT' _ _ _ hmap
      _ _ _ _ ν ν' hν hν' hω test hint
    have hωc : Continuous ω :=
      (continuous_kappa_of_unramified F EP κ he hκ).comp Matrix.GeneralLinearGroup.continuous_det
    have hωJ : ∀ k ∈ J0 F.Carrier (blkOf A), ω k = 1 := fun k hk =>
      kappa_det_eq_one_of_mem_sphericalOpenSubgroup F EP κ he hκ (J0_le_Kint _ hk)
    have hint' : Integrable (weightedOrbitFunction ω γ hω (fun x =>
        ((μ (J0 F.Carrier (blkOf A))).toReal⁻¹ : ℝ) * rotationCosetIndicator hπ A (d * s) x)) ν := by
      rw [hExp']
      exact hint
    have hWeight : (ω.comp C.subtype).comp (θ.symm : H →* C) = ω' := by
      apply MonoidHom.ext
      intro g
      change κ (Matrix.GeneralLinearGroup.det (↑(θ.symm g) : G)) =
        κ (normUnits F.Carrier D (Matrix.GeneralLinearGroup.det g))
      rw [hdet (θ.symm g), θ.apply_symm_apply]
      rfl
    have hIntegral := hOrb hreg μ μ' μT μT' hmap ν ν' hν hν' ω hωc hω hωJ hint'
    rw [hWeight] at hIntegral
    dsimp only [test]
    rw [← hExp']
    exact hIntegral

end Langlands.BaseChange
