import Langlands.BaseChange.HoweFactorizationLowerOrbitalTransport
import Langlands.BaseChange.MultiplicationMatrixSlope

/-! # The compact slopes of the two Howe representatives -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko GeneralLinear IntermediateField LocalClassField ValuativeRel
open scoped IntermediateField Matrix

universe u v

private local instance {p : ℕ} [Fact p.Prime] (F : PadicField p) :
    ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel

private theorem multiplicationMatrix_eq_coordinates {F : Type u} [Field F]
    {K : Type v} [Field K] [Algebra F K] {n : ℕ}
    (b : K ≃ₗ[F] (Fin n → F)) (z : Kˣ) :
    Matrix.GeneralLinearGroup.toLin.symm (unitsConj b (subfieldUnits F K K z)) =
      multiplicationMatrix ((Pi.basisFun F (Fin n)).map b.symm) z := by
  let B := (Pi.basisFun F (Fin n)).map b.symm
  have hrepr (x : K) : (fun i => B.repr x i) = b x := by
    funext i
    simp [B]
  apply Matrix.GeneralLinearGroup.toLin.injective
  rw [MulEquiv.apply_symm_apply]
  apply Units.ext
  apply LinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := b.surjective v
  change b ((z : K) * b.symm (b x)) = (Algebra.leftMulMatrix B (z : K)).mulVec (b x)
  rw [b.symm_apply_apply, ← hrepr ((z : K) * x), ← hrepr x]
  exact (Algebra.leftMulMatrix_mulVec_repr B (z : K) x).symm

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
  [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
  [FiniteDimensional F.Carrier K.Carrier]

private local instance (L : IntermediateField F.Carrier K.Carrier) :
    FiniteDimensional (Padic p) L := FiniteDimensional.trans (Padic p) F.Carrier L

private local instance (L : IntermediateField F.Carrier K.Carrier) :
    IsScalarTower (Padic p) L K.Carrier := IsScalarTower.of_algebraMap_eq fun _ => rfl

private abbrev intermediatePadicField (L : IntermediateField F.Carrier K.Carrier) : PadicField p :=
  ⟨L⟩

private local instance (L : IntermediateField F.Carrier K.Carrier) : ValuativeRel L :=
  (intermediatePadicField F K L).canonicalTopologicalData.valuativeRel

private local instance (E D : IntermediateField F.Carrier K.Carrier) : Algebra D ↥(E ⊔ D) :=
  (inclusion le_sup_right).toAlgebra

private local instance (E D : IntermediateField F.Carrier K.Carrier) :
    IsScalarTower D ↥(E ⊔ D) K.Carrier := IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- In the ambient multiplication coordinates, rescale the `e`-th power
by a scalar of order `-d`. The lower restriction representative has
slope zero with exponent one and scalar one. -/
def HoweFactorizationCompactSlopesStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
    [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
    [FiniteDimensional F.Carrier K.Carrier]
    (E : IntermediateField F.Carrier K.Carrier)
    (δ : K.Carrierˣ) (y : (subfieldIntegers F.Carrier K.Carrier)ˣ)
    {n : ℕ} (b : K.Carrier ≃ₗ[F.Carrier] (Fin n → F.Carrier)),
    let D := F.Carrier⟮(δ : K.Carrier)⟯
    let δ₀ := AdjoinSimple.gen F.Carrier (δ : K.Carrier)
    let δD : Dˣ := Units.mk0 δ₀ (fun h => δ.ne_zero (congrArg Subtype.val h))
    let M := E ⊔ D
    let e := subfieldRamificationIndex F.Carrier D
    let d := (intermediatePadicField F K D).canonicalTopologicalData.ord δ₀
    let yK := subfieldIntegerUnits K.Carrier y
    let γ := Matrix.GeneralLinearGroup.toLin.symm
      (unitsConj b (subfieldUnits F.Carrier K.Carrier K.Carrier
        (Units.map (algebraMap D K.Carrier).toMonoidHom δD * yK)))
    ∀ c : F.Carrierˣ, F.canonicalTopologicalData.ord (c : F.Carrier) = -d →
    γ ∈ compactSlopeSet n c e ∧
      ∀ {r' m' t : ℕ} (ht : t = m' * r')
        (B : Module.Basis (Fin r') D ↥M) (B' : Module.Basis (Fin m') ↥M K.Carrier),
        restrictionEmbeddingAtRank B ht (multiplicationMatrix B' yK) ∈
          compactSlopeSet t (1 : Dˣ) 1

set_option maxHeartbeats 1300000 in
theorem howeFactorizationCompactSlopes : HoweFactorizationCompactSlopesStatement.{u,v} := by
  intro p _ F K _ _ _ E δ y n b D δ₀ δD M e d yK γ c hc
  let DP := intermediatePadicField F K D
  let TF := F.canonicalTopologicalData
  let TD := DP.canonicalTopologicalData
  let TK := K.canonicalTopologicalData
  let w := Units.map (algebraMap D K.Carrier).toMonoidHom δD * yK
  have hy : TK.ord (yK : K.Carrier) = 0 := ord_subfieldIntegerUnit F K y
  have hw : TK.ord (w : K.Carrier) = TK.ord (δ : K.Carrier) := by
    change TK.ord ((δ : K.Carrier) * (yK : K.Carrier)) = _
    rw [TK.ord_mul δ.ne_zero yK.ne_zero, hy, add_zero]
  have hFD : (TF.ramificationIndex : ℤ) * (e : ℤ) = TD.ramificationIndex := by
    exact_mod_cast subfieldRamificationIndex_mul_padicRamificationIndex F DP
  have hFK := ramificationIndex_mul_ord_relative_algebraMap F K TF TK (c : F.Carrier)
  have hDK : (TD.ramificationIndex : ℤ) * TK.ord (δ : K.Carrier) =
      (TK.ramificationIndex : ℤ) * d :=
    ramificationIndex_mul_ord_relative_algebraMap DP K TD TK δ₀
  have hcancel : (TF.ramificationIndex : ℤ) ≠ 0 := by
    exact_mod_cast TF.ramificationIndex_pos.ne'
  have hrescale : TK.ord (algebraMap F.Carrier K.Carrier (c : F.Carrier)) +
      (e : ℤ) * TK.ord (w : K.Carrier) = 0 := by
    apply mul_left_cancel₀ hcancel
    rw [mul_zero, mul_add, hw, ← mul_assoc, hFD, hDK, hFK, hc, mul_neg, neg_add_cancel]
  have hγ : γ = multiplicationMatrix ((Pi.basisFun F.Carrier (Fin n)).map b.symm) w :=
    multiplicationMatrix_eq_coordinates b w
  refine ⟨hγ.symm ▸ multiplicationMatrixSlope p F K _ w c e hrescale, ?_⟩
  intro r' m' t ht B B'
  subst t
  rw [restrictionEmbeddingAtRank_refl, restrictionEmbedding_eq_multiplicationMatrix]
  apply multiplicationMatrixSlope p DP K (restrictionTowerBasis B B') yK 1 1
  simp only [Units.val_one, map_one, Nat.cast_one, one_mul]
  change TK.ord (1 : K.Carrier) + TK.ord (yK : K.Carrier) = 0
  rw [TK.ord_one, hy, add_zero]

end Langlands.BaseChange
