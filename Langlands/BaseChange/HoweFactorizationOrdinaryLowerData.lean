import Langlands.BaseChange.AuxiliaryUnramifiedIntegers
import Langlands.BaseChange.CyclicInductionRankTransport
import Langlands.BaseChange.HoweFactorizationIntegralBasisTransport
import Langlands.BaseChange.HoweFactorizationSimpleCompositum
import Langlands.BaseChange.HoweFactorizationTrivialExtension

/-! # Common lower multiplication coordinates in Howe descent -/

noncomputable section

namespace Langlands.BaseChange

open IntermediateField Unramified
open scoped IntermediateField Matrix

universe u v

section Restriction

variable {B : Type u} {C : Type v} [Field B] [Field C] [Algebra B C]

/-- In degree one, restriction in the same rank applies the inverse field
isomorphism to each matrix entry. -/
theorem restrictionEmbeddingAtRank_eq_map_of_one
    (e : B ≃+* C) (he : ∀ a, e a = algebraMap B C a)
    {n d : ℕ} (hd : d = 1) (b : Module.Basis (Fin d) B C)
    (h : n = n * d) (g : GeneralLinear n C) :
    restrictionEmbeddingAtRank b h g = Matrix.GeneralLinearGroup.map e.symm.toRingHom g := by
  subst d
  let r : Fin n × Fin 1 ≃ Fin (n * 1) := finProdFinEquiv
  have hr (i : Fin n) : r.symm (finCongr h i) = (i, 0) := by
    apply r.injective
    rw [r.apply_symm_apply]
    apply Fin.ext
    simp [r, finProdFinEquiv]
  apply Units.ext
  ext i j
  change Algebra.leftMulMatrix b
    (g.val (r.symm (finCongr h i)).1 (r.symm (finCongr h j)).1)
      (r.symm (finCongr h i)).2 (r.symm (finCongr h j)).2 = e.symm (g.val i j)
  rw [hr, hr]
  have he' : algebraMap B C (e.symm (g.val i j)) = g.val i j :=
    (he _).symm.trans (e.apply_symm_apply _)
  have hMatrix := (Algebra.leftMulMatrix b).commutes (e.symm (g.val i j))
  rw [he'] at hMatrix
  rw [hMatrix]
  simp [Matrix.algebraMap_eq_diagonal]

omit [Algebra B C] in
private theorem map_matrix_cancel {D : Type*} [Field D] (ψ : B ≃+* C) (e₀ : B ≃+* D)
    {n : ℕ} (g : GeneralLinear n C) :
    Matrix.GeneralLinearGroup.map e₀.symm.toRingHom
        (Matrix.GeneralLinearGroup.map (ψ.symm.trans e₀).toRingHom g) =
      Matrix.GeneralLinearGroup.map ψ.symm.toRingHom g := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact e₀.symm_apply_apply (ψ.symm (g.val i j))

end Restriction

section Integral

variable {p : ℕ} [Fact p.Prime] (A D M M₀ : PadicField p)
  [Algebra M.Carrier A.Carrier] [Algebra M₀.Carrier A.Carrier] [Algebra D.Carrier M₀.Carrier]

private def HasCommonLowerCoordinates (ψ : D.Carrier ≃ₐ[Padic p] M.Carrier)
    {d : ℕ} (b : Module.Basis (Fin d) D.Carrier M₀.Carrier) : Prop :=
  let m := Module.finrank M.Carrier A.Carrier
  ∃ (c : Module.Basis (Fin m) M.Carrier A.Carrier)
      (c₀ : Module.Basis (Fin m) M₀.Carrier A.Carrier),
    (∀ i, c₀ i = c i) ∧
    (∀ x, x ∈ A.canonicalTopologicalData.Integers ↔
      ∀ i, c.repr x i ∈ M.canonicalTopologicalData.Integers) ∧
    (∀ x, x ∈ A.canonicalTopologicalData.Integers ↔
      ∀ i, c₀.repr x i ∈ M₀.canonicalTopologicalData.Integers) ∧
    ∀ (h : m = m * d) (a : A.Carrierˣ),
      restrictionEmbeddingAtRank b h (multiplicationMatrix c₀ a) =
        Matrix.GeneralLinearGroup.map ψ.symm.toRingHom (multiplicationMatrix c a)

private theorem hasCommonLowerCoordinates [Algebra D.Carrier A.Carrier]
    [IsScalarTower D.Carrier M₀.Carrier A.Carrier]
    [IsScalarTower (Padic p) M.Carrier A.Carrier] [FiniteDimensional M.Carrier A.Carrier]
    (ψ : D.Carrier ≃ₐ[Padic p] M.Carrier) (e₀ : D.Carrier ≃ₐ[Padic p] M₀.Carrier)
    (he₀ : ∀ a, e₀ a = algebraMap D.Carrier M₀.Carrier a)
    (hψ : ∀ x, algebraMap M.Carrier A.Carrier (ψ x) = algebraMap D.Carrier A.Carrier x)
    {d : ℕ} (hd : d = 1) (b : Module.Basis (Fin d) D.Carrier M₀.Carrier) :
    HasCommonLowerCoordinates A D M M₀ ψ b := by
  unfold HasCommonLowerCoordinates
  intro m
  let η := ψ.symm.trans e₀
  have hη (x : M.Carrier) : algebraMap M₀.Carrier A.Carrier (η x) =
      algebraMap M.Carrier A.Carrier x := by
    change algebraMap M₀.Carrier A.Carrier (e₀ (ψ.symm x)) = _
    rw [he₀, ← IsScalarTower.algebraMap_apply D.Carrier M₀.Carrier A.Carrier,
      ← hψ, ψ.apply_symm_apply]
  obtain ⟨c, hc⟩ := PadicField.TopologicalData.exists_integralBasis
    M.canonicalTopologicalData A.canonicalTopologicalData
  let c₀ := basisWithEquivalentCoefficients η.toRingEquiv hη c
  obtain ⟨hint, hmat⟩ := howeFactorizationIntegralBasisTransport p M M₀ A η hη m c
  refine ⟨c, c₀, fun i => Module.Basis.mapCoeffs_apply _ _ _ _, hc, hint.mp hc, ?_⟩
  intro h a
  have hres := restrictionEmbeddingAtRank_eq_map_of_one
    e₀.toRingEquiv he₀ hd b h (multiplicationMatrix c₀ a)
  have hmap := congrArg (Matrix.GeneralLinearGroup.map e₀.symm.toRingHom) (hmat a).symm
  exact hres.trans (hmap.trans (map_matrix_cancel ψ.toRingEquiv e₀.toRingEquiv
    (multiplicationMatrix c a)))

end Integral

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
  [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
  [FiniteDimensional F.Carrier K.Carrier]

local notation "B" => F.Carrier
local notation "A" => K.Carrier

private local instance (L : IntermediateField B A) :
    FiniteDimensional (Padic p) L := FiniteDimensional.trans (Padic p) B L

private local instance (L : IntermediateField B A) :
    IsScalarTower (Padic p) L A := IsScalarTower.of_algebraMap_eq fun _ => rfl

private abbrev intermediatePadicField (L : IntermediateField B A) : PadicField p := ⟨L⟩

private local instance (E : IntermediateField B A) (L : IntermediateField E A) :
    Algebra (Padic p) L := inferInstanceAs (Algebra (Padic p) (L.restrictScalars B))

private local instance (E : IntermediateField B A) (L : IntermediateField E A) :
    IsScalarTower (Padic p) E L := IsScalarTower.of_algebraMap_eq fun _ => rfl

private local instance (E : IntermediateField B A) (L : IntermediateField E A) :
    FiniteDimensional (Padic p) L := FiniteDimensional.trans (Padic p) E L

private abbrev relativePadicField (E : IntermediateField B A) (L : IntermediateField E A) :
    PadicField p := ⟨L⟩

private local instance {B' : Type*} [Field B'] [Algebra B' A]
    (E D : IntermediateField B' A) : Algebra D ↥(E ⊔ D) :=
  (inclusion le_sup_right).toAlgebra

private local instance {B' : Type*} [Field B'] [Algebra B' A]
    (E D : IntermediateField B' A) : IsScalarTower D ↥(E ⊔ D) A :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private local instance (E D : IntermediateField B A) : Algebra E ↥(E ⊔ D) :=
  (inclusion le_sup_left).toAlgebra

private local instance (E D : IntermediateField B A) : IsScalarTower (Padic p) E ↥(E ⊔ D) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The ordinary lower field and the lower inducing field as \(p\)-adic
fields, with the same inclusions in the ambient field. -/
def howeOrdinaryLowerFieldEquiv (E : IntermediateField B A) (δ : A) :
    E⟮δ⟯ ≃ₐ[Padic p] ↥(E ⊔ B⟮δ⟯) :=
  (howeSimpleCompositumEquiv E δ).restrictScalars (Padic p)

private def ordinaryBottomEquiv (E : IntermediateField B A) (Q : IntermediateField E A) :
    Q ≃ₐ[Padic p] ↥((⊥ : IntermediateField E A) ⊔ Q) :=
  { (howeBottomCompositumEquiv Q).toRingEquiv with commutes' := fun _ => rfl }

omit [FiniteDimensional F.Carrier K.Carrier] in
private theorem ordinaryBottomEquiv_apply (E : IntermediateField B A)
    (Q : IntermediateField E A) (x : Q) :
    ordinaryBottomEquiv F K E Q x =
      algebraMap Q ↥((⊥ : IntermediateField E A) ⊔ Q) x :=
  rfl

omit [FiniteDimensional F.Carrier K.Carrier] in
@[simp] theorem coe_howeOrdinaryLowerFieldEquiv (E : IntermediateField B A)
    (δ : A) (x : E⟮δ⟯) :
    (howeOrdinaryLowerFieldEquiv F K E δ x : A) = x :=
  coe_howeSimpleCompositumEquiv E δ x

/-- The ordinary and twisted recurrences admit integral upper bases with the
same vectors, and degree-one restriction of ordinary lower multiplication
agrees with coefficient transport from the twisted lower inducing field. -/
def HoweFactorizationOrdinaryLowerDataStatement : Prop :=
  ∀ (E : IntermediateField B A) (δ : A),
    let M := E ⊔ B⟮δ⟯
    let Q := E⟮δ⟯
    let M₀ := (⊥ : IntermediateField E A) ⊔ Q
    HasCommonLowerCoordinates K (relativePadicField F K E Q)
      (intermediatePadicField F K M) (relativePadicField F K E M₀)
      (howeOrdinaryLowerFieldEquiv F K E δ) (howeBottomCompositumBasis Q)

set_option maxHeartbeats 1500000 in
theorem howeFactorizationOrdinaryLowerData :
    HoweFactorizationOrdinaryLowerDataStatement.{u,v} F K := by
  intro E δ M Q M₀
  let : FiniteDimensional M A := FiniteDimensional.right B M A
  exact hasCommonLowerCoordinates K (relativePadicField F K E Q)
    (intermediatePadicField F K M) (relativePadicField F K E M₀)
    (howeOrdinaryLowerFieldEquiv F K E δ) (ordinaryBottomEquiv F K E Q)
    (ordinaryBottomEquiv_apply F K E Q) (coe_howeOrdinaryLowerFieldEquiv F K E δ)
    (howeBottomCompositum_finrank Q) (howeBottomCompositumBasis Q)

end Langlands.BaseChange
