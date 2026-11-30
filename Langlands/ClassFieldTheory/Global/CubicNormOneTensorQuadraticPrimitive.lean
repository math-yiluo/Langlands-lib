import Langlands.ClassFieldTheory.Global.TensorNormOnePrimitive
import Langlands.ClassFieldTheory.Global.ArchimedeanNormPowerApproximation
import Langlands.GaloisCohomology.Global.BrauerSequence.CubicFieldBrauerQuadraticRestriction
import Langlands.GroupScheme.Rational.CentralQuadraticSplittingLift
import Langlands.GroupScheme.Torus.WeilRestrictionTensorCompositum

/-! # Quadratic killing of a cubic norm-one tensor obstruction -/

noncomputable section

universe u

open CategoryTheory groupCohomology NumberField
open Langlands.Algebra Langlands.GroupScheme Langlands.GaloisCohomology
open Langlands.ClassFieldTheory.Local Langlands.ProfiniteCohomology
open scoped TensorProduct

namespace Langlands.ClassFieldTheory.Global.TensorUnitShapiro

set_option backward.isDefEq.respectTransparency false

section TensorCocycles

variable {F B L : Type u} [Field F] [Field B] [Field L] [Algebra F B] [Algebra F L]

/-- The multiplicative degree-two cocycle identity on the Weil coefficient tensor. -/
def IsTensorUnitCocycle₂ (c : Gal(L/F) × Gal(L/F) → (B ⊗[F] L)ˣ) : Prop :=
  ∀ σ τ υ : Gal(L/F),
    c (σ * τ, υ) * c (σ, τ) = tensorAction F B L σ (c (τ, υ)) * c (σ, τ * υ)

variable [Algebra B L] [IsScalarTower F B L]

private def diagonalUnit :
    (B ⊗[F] L)ˣ →* Lˣ :=
  Units.map (WeilGm.evaluationCoefficient F B L).toMonoidHom

private theorem diagonalUnit_action (σ : Gal(L/B)) (x : (B ⊗[F] L)ˣ) :
    diagonalUnit (tensorAction F B L (σ.restrictScalars F) x) = σ • diagonalUnit x := by
  apply Units.ext
  change WeilGm.evaluationCoefficient F B L
      (Algebra.TensorProduct.lTensor (S := B) B (σ.restrictScalars F).toAlgHom x.val) =
    σ (WeilGm.evaluationCoefficient F B L x.val)
  induction x.val using TensorProduct.inductionOn with
  | tmul b l =>
      simp [AlgEquiv.commutes]
  | add x y hx hy => simp only [map_add, hx, hy]

private def diagonalCocycle (c : Gal(L/F) × Gal(L/F) → (B ⊗[F] L)ˣ)
    (p : Gal(L/B) × Gal(L/B)) : Lˣ :=
  diagonalUnit (c (p.1.restrictScalars F, p.2.restrictScalars F))

private theorem diagonalCocycle_isMulCocycle₂
    {c : Gal(L/F) × Gal(L/F) → (B ⊗[F] L)ˣ} (hc : IsTensorUnitCocycle₂ c) :
    IsMulCocycle₂ (diagonalCocycle c) := by
  intro σ τ υ
  have h := congrArg diagonalUnit (hc (σ.restrictScalars F) (τ.restrictScalars F) (υ.restrictScalars F))
  simp only [map_mul, diagonalUnit_action] at h
  exact h

variable [FiniteDimensional F B] [Algebra.IsSeparable F B] [FiniteDimensional F L] [IsGalois F L]

omit [FiniteDimensional F L] in
private theorem diagonalUnit_eq_embedding (x : (B ⊗[F] L)ˣ) :
    diagonalUnit x = unitEmbeddingEquiv F B L x (IsScalarTower.toAlgHom F B L) := by
  apply Units.ext
  change WeilGm.evaluationCoefficient F B L (x : B ⊗[F] L) =
    tensorEmbeddingEquiv F B L (x : B ⊗[F] L) (IsScalarTower.toAlgHom F B L)
  induction x.val using TensorProduct.inductionOn with
  | tmul b l => simp [mul_comm]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

private theorem exists_tensorPrimitive_of_diagonal
    {c : Gal(L/F) × Gal(L/F) → (B ⊗[F] L)ˣ} (hc : IsTensorUnitCocycle₂ c)
    (hd : IsMulCoboundary₂ (diagonalCocycle c)) :
    ∃ a : Gal(L/F) → (B ⊗[F] L)ˣ, ∀ σ τ, tensorDifferential a σ τ = c (σ, τ) := by
  let z : cocycles₂ (tensorUnitRepresentation F B L) :=
    ⟨fun p => Additive.ofMul (c p), (mem_cocycles₂_iff _).mpr hc⟩
  have hz : H2π _ z = 0 := by
    apply (ConcreteCategory.bijective_of_isIso (cohomologyIso F B L 2).hom).injective
    rw [map_zero, cohomologyIso_hom, H2π_comp_map_apply]
    obtain ⟨a, ha⟩ := hd
    refine (H2π_eq_zero_iff _).mpr ⟨fun σ => Additive.ofMul (a σ), ?_⟩
    funext p
    obtain ⟨σ, τ⟩ := p
    change Additive.ofMul (σ • a τ / a (σ * τ) * a σ) =
      Additive.ofMul (unitEmbeddingEquiv F B L
        (c (σ.restrictScalars F, τ.restrictScalars F)) (IsScalarTower.toAlgHom F B L))
    rw [← diagonalUnit_eq_embedding]
    exact congrArg Additive.ofMul (ha σ τ)
  obtain ⟨a, ha⟩ := (H2π_eq_zero_iff z).mp hz
  refine ⟨fun σ => (a σ).toMul, fun σ τ => ?_⟩
  have hh := congrArg (fun v => (v (σ, τ)).toMul) ha
  rw [d₁₂_hom_apply] at hh
  exact hh

/-- On a cubic coefficient algebra the norm of a two-torsion primitive can be
divided out as an actual scalar cocycle on the same cover. -/
private theorem tensorNormOnePrimitive_of_diagonal [CharZero F]
    (hB : Module.finrank F B = 3) {c : Gal(L/F) × Gal(L/F) → (B ⊗[F] L)ˣ}
    (hc : IsTensorUnitCocycle₂ c) (hpow : ∀ p, c p ^ 2 = 1)
    (hnorm : ∀ p, tensorNormUnits F B L (c p) = 1)
    (hd : IsMulCoboundary₂ (diagonalCocycle c)) :
    TensorNormOnePrimitiveAfterRefinement 2 c := by
  obtain ⟨M, _, _, _, _, _, _, a, ha, hδ⟩ :=
    tensorTorsionPrimitiveAfterRefinement_of_units 2 two_ne_zero c hpow
      (exists_tensorPrimitive_of_diagonal hc hd)
  have hN (σ τ : Gal(M/F)) : tensorNormUnits F B M (tensorDifferential a σ τ) = 1 := by
    rw [hδ, tensorNormUnits_extend, hnorm, map_one]
  let N (σ : Gal(M/F)) := tensorNormUnits F B M (a σ)
  let j := scalarTensorUnit (F := F) (B := B) (S := M)
  let z (σ : Gal(M/F)) := j (N σ)
  have hN₂ (σ : Gal(M/F)) : N σ ^ 2 = 1 := by rw [← map_pow, ha, map_one]
  have hz₁ (σ : Gal(M/F)) : tensorNormUnits F B M (z σ) = N σ := by
    rw [show z σ = j (N σ) from rfl, tensorNormUnits_scalarTensorUnit, hB,
      show (3 : ℕ) = 2 + 1 from rfl, pow_succ, hN₂, one_mul]
  have hz₂ (σ : Gal(M/F)) : z σ ^ 2 = 1 := by rw [← map_pow, hN₂, map_one]
  have hj (σ : Gal(M/F)) (x : Mˣ) : tensorAction F B M σ (j x) = j (σ • x) := by
    apply Units.ext
    rfl
  have hzδ (σ τ : Gal(M/F)) : tensorDifferential z σ τ = 1 := by
    have hh := tensorNorm_isMulCocycle a hN σ τ
    change N (σ * τ) = (σ • N τ) * N σ at hh
    unfold tensorDifferential z
    rw [hj, hh, map_mul, div_mul_eq_mul_div, div_self']
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fun σ => a σ / z σ, ?_, ?_, ?_⟩
  · intro σ
    rw [div_pow, ha, hz₂, div_one]
  · intro σ
    rw [map_div, hz₁, div_self']
  · intro σ τ
    change tensorAction F B M σ (a τ / z τ) / (a (σ * τ) / z (σ * τ)) * (a σ / z σ) = _
    rw [map_div, div_div_div_comm, div_mul_div_comm,
      show tensorAction F B M σ (z τ) / z (σ * τ) * z σ = 1 from hzδ σ τ, div_one]
    exact hδ σ τ

end TensorCocycles

section Transport

variable {F K B P M : Type u} [Field F] [Field K] [Field B] [Field P] [Field M]
  [Algebra F K] [Algebra F B] [Algebra K P] [Algebra F M] [Algebra K M] [IsScalarTower F K M]
  (e : K ⊗[F] B ≃ₐ[K] P)

private def transportUnit : (B ⊗[F] M)ˣ ≃* (P ⊗[K] M)ˣ :=
  Units.mapEquiv (WeilGm.identifiedBaseChangeTensorEquiv e).toMulEquiv

private theorem transportUnit_action (σ : Gal(M/K)) (x : (B ⊗[F] M)ˣ) :
    transportUnit e (tensorAction F B M (σ.restrictScalars F) x) =
      tensorAction K P M σ (transportUnit e x) := by
  apply Units.ext
  exact WeilGm.identifiedBaseChangeTensorEquiv_natural e σ.toAlgHom x.val

private theorem transportUnit_extend {N : Type u} [Field N] [Algebra K N] [Algebra F N]
    [IsScalarTower F K N] [Algebra M N] [IsScalarTower K M N] [IsScalarTower F M N]
    (x : (B ⊗[F] M)ˣ) :
    transportUnit e (extendTensorUnit N x) =
      extendTensorUnit N (transportUnit e x) := by
  apply Units.ext
  exact WeilGm.identifiedBaseChangeTensorEquiv_natural e (IsScalarTower.toAlgHom K M N) x.val

private theorem transportUnit_norm (x : (B ⊗[F] M)ˣ) :
    tensorNormUnits K P M (transportUnit e x) = tensorNormUnits F B M x :=
  WeilGm.tensorNormUnits_identifiedBaseChange e x

variable [Algebra B M] [IsScalarTower F B M] [Algebra P M] [IsScalarTower K P M]

private theorem diagonalUnit_transport
    (h : ∀ b : B, algebraMap P M (e ((1 : K) ⊗ₜ[F] b)) = algebraMap B M b)
    (x : (B ⊗[F] M)ˣ) : diagonalUnit (transportUnit e x) = diagonalUnit x := by
  apply Units.ext
  exact WeilGm.evaluationCoefficient_identifiedBaseChange e h x.val

end Transport

section Extension

variable {F B L M : Type u} [Field F] [Field B] [Field L] [Field M]
  [Algebra F B] [Algebra F L] [Algebra F M] [Algebra B L] [Algebra B M] [Algebra L M]
  [IsScalarTower F B L] [IsScalarTower F B M] [IsScalarTower F L M] [IsScalarTower B L M]

private theorem diagonalUnit_extend (x : (B ⊗[F] L)ˣ) :
    diagonalUnit (extendTensorUnit M x) = Units.map (algebraMap L M).toMonoidHom (diagonalUnit x) := by
  apply Units.ext
  change WeilGm.evaluationCoefficient F B M
      (Algebra.TensorProduct.lTensor (S := B) B (IsScalarTower.toAlgHom F L M) x.val) =
    algebraMap L M (WeilGm.evaluationCoefficient F B L x.val)
  induction x.val using TensorProduct.inductionOn with
  | tmul b l => simp [IsScalarTower.algebraMap_apply B L M]
  | add x y hx hy => simp only [map_add, hx, hy]

end Extension

/-- A two-torsion norm-one tensor two-cocycle with cubic coefficient field
has a norm-one two-torsion primitive after quadratic scalar extension and
finite Galois refinement. -/
def CubicNormOneTensorQuadraticPrimitiveStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] [IsTotallyComplex F]
    (B : IntermediateField F (SeparableClosure F)) [FiniteDimensional F B],
    Module.finrank F B = 3 →
    ∀ (L : Type u) [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
      [Algebra B L] [IsScalarTower F B L]
      (c : Gal(L/F) × Gal(L/F) → (B ⊗[F] L)ˣ),
      IsTensorUnitCocycle₂ c → (∀ p, c p ^ 2 = 1) →
      (∀ p, tensorNormUnits F B L (c p) = 1) →
      ∃ (K : IntermediateField F (SeparableClosure F)), Module.finrank F K = 2 ∧
        ∃ (N : Type u) (_ : Field N) (_ : Algebra K N) (_ : FiniteDimensional K N)
          (_ : IsGalois K N) (_ : Algebra F N) (_ : IsScalarTower F K N)
          (_ : Algebra L N) (_ : IsScalarTower F L N)
          (a : Gal(N/K) → (B ⊗[F] N)ˣ),
          (∀ σ, a σ ^ 2 = 1) ∧ (∀ σ, tensorNormUnits F B N (a σ) = 1) ∧
          ∀ σ τ, tensorAction F B N (σ.restrictScalars F) (a τ) / a (σ * τ) * a σ =
            extendTensorUnit N (c ((σ.restrictScalars F).restrictNormal L,
              (τ.restrictScalars F).restrictNormal L))

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem cubicNormOneTensorQuadraticPrimitive : CubicNormOneTensorQuadraticPrimitiveStatement.{u} := by
  intro F _ _ _ B _ hB L _ _ _ _ _ _ c hc hpow hnorm
  let Ω := SeparableClosure F
  let : NumberField B := NumberField.of_module_finite F B
  let : IsSepClosure B Ω := ⟨IsSepClosure.sep_closed F,
    Algebra.isSeparable_tower_top_of_isSeparable F B Ω⟩
  let : FiniteDimensional B L := Module.Finite.of_restrictScalars_finite F B L
  let : IsGalois B L := IsGalois.tower_top_of_isGalois F B L
  let j : L →ₐ[B] Ω := IsSepClosed.lift
  let : Algebra L Ω := j.toAlgebra
  let : IsScalarTower B L Ω := IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  let jF : L →ₐ[F] Ω := j.restrictScalars F
  let : IsScalarTower F L Ω := IsScalarTower.of_algebraMap_eq' jF.comp_algebraMap.symm
  let d := diagonalCocycle c
  have hd := diagonalCocycle_isMulCocycle₂ hc
  have hd₂ (p : Gal(L/B) × Gal(L/B)) : d p ^ 2 = 1 := by
    change (diagonalUnit (c _)) ^ 2 = 1
    rw [← map_pow, hpow, map_one]
  let o := relativeUnitsClass₂ d hd
  have ho : 2 • o = 0 := two_nsmul_relativeUnitsClass₂ d hd hd₂
  let x : cohomology (unitsModule B Ω) 2 :=
    (unitsTowerMap B L Ω 2).hom ((isoGroupCohomology (unitsModule B L) 2).inv.hom o)
  have hx : 2 • x = 0 := by simp only [x, ← map_nsmul, ho, map_zero]
  obtain ⟨K, hK, hkill⟩ := cubicFieldBrauerQuadraticRestriction F B hB x hx
  let : FiniteDimensional F K := Module.finite_of_finrank_eq_succ hK
  let : Algebra.IsQuadraticExtension F K := ⟨hK⟩
  let L' : IntermediateField F Ω := jF.fieldRange
  let eL : L ≃ₐ[F] L' := AlgEquiv.ofInjectiveField jF
  let : FiniteDimensional F L' := eL.toLinearEquiv.finiteDimensional
  let : IsGalois F L' := IsGalois.of_algEquiv eL
  have hBL : B ≤ L' := by
    intro x hx
    exact ⟨algebraMap B L ⟨x, hx⟩, j.commutes ⟨x, hx⟩⟩
  let P₀ : IntermediateField F Ω := K ⊔ B
  let P : IntermediateField B Ω := IntermediateField.extendScalars (le_sup_right : B ≤ P₀)
  let M : IntermediateField F Ω := K ⊔ L'
  have hPM : P₀ ≤ M := sup_le le_sup_left (hBL.trans le_sup_right)
  let kM : K →ₐ[F] M := IntermediateField.inclusion le_sup_left
  let bM : B →ₐ[F] M := IntermediateField.inclusion (hBL.trans le_sup_right)
  let lM : L →ₐ[F] M := (IntermediateField.inclusion le_sup_right).comp eL.toAlgHom
  let pM : P →ₐ[F] M := IntermediateField.inclusion hPM
  let kP : K →ₐ[F] P := IntermediateField.inclusion (le_sup_left : K ≤ P₀)
  let : Algebra K M := kM.toAlgebra
  let : Algebra B M := bM.toAlgebra
  let : Algebra L M := lM.toAlgebra
  let : Algebra P M := pM.toAlgebra
  let : Algebra K P := kP.toAlgebra
  let : Module B M := (bM.toAlgebra : Algebra B M).toModule
  let : Module K M := (kM.toAlgebra : Algebra K M).toModule
  let : Module K P := (kP.toAlgebra : Algebra K P).toModule
  let : SMul K P := (kP.toAlgebra : Algebra K P).toSMul
  have : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq' kM.comp_algebraMap.symm
  have : IsScalarTower F B M := IsScalarTower.of_algebraMap_eq' bM.comp_algebraMap.symm
  have : IsScalarTower F L M := IsScalarTower.of_algebraMap_eq' lM.comp_algebraMap.symm
  have : IsScalarTower F P M := IsScalarTower.of_algebraMap_eq' pM.comp_algebraMap.symm
  have : IsScalarTower F K P := IsScalarTower.of_algebraMap_eq' kP.comp_algebraMap.symm
  have : IsScalarTower K P M := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower B P M := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower B L M :=
    IsScalarTower.of_algebraMap_eq fun x => Subtype.ext (j.commutes x).symm
  have : IsScalarTower B M Ω := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower P M Ω := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower L M Ω := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional B P := by
    have : FiniteDimensional F P := inferInstanceAs (FiniteDimensional F P₀)
    exact Module.Finite.of_restrictScalars_finite F B P
  have : IsGalois F M := IsGalois.mk
  have : IsGalois B M := IsGalois.tower_top_of_isGalois F B M
  have : IsGalois K M := IsGalois.tower_top_of_isGalois F K M
  have : IsGalois P M := IsGalois.tower_top_of_isGalois B P M
  have : FiniteDimensional B M := Module.Finite.of_restrictScalars_finite F B M
  have : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite F K M
  have hrel : relativeRestriction B P M 2 (relativeInflation B L M 2 o) = 0 :=
    relativeBrauerRestriction_eq_zero_of_brauerRestriction (K := B) (M := M) P o
      (hkill P (le_sup_left : K ≤ P₀))
  have hdiag :=
    isMulCoboundary₂_of_relativeRestriction_relativeInflation_eq_zero (E := P) (M := M) d hd hrel
  have hcop : (Module.finrank F K).Coprime (Module.finrank F B) := by
    rw [hK, hB]
    decide
  let e : K ⊗[F] B ≃ₐ[K] P := WeilGm.coprimeCompositumAlgEquiv K B hcop
  let : FiniteDimensional K P := e.toLinearEquiv.finiteDimensional
  have hP : Module.finrank K P = 3 := by
    rw [← e.toLinearEquiv.finrank_eq, Module.finrank_baseChange, hB]
  let ρ : Gal(M/K) →* Gal(L/F) :=
    (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom F)
  let c' (p : Gal(M/K) × Gal(M/K)) :=
    transportUnit e (extendTensorUnit M (c (ρ p.1, ρ p.2)))
  have hc' : IsTensorUnitCocycle₂ c' := by
    intro σ τ υ
    have h := congrArg (fun z => transportUnit e (extendTensorUnit M z)) (hc (ρ σ) (ρ τ) (ρ υ))
    simp only [map_mul] at h ⊢
    dsimp only [c']
    rw [← transportUnit_action, extendTensorUnit_action, map_mul ρ, map_mul ρ]
    exact h
  have hpow' (p) : c' p ^ 2 = 1 := by
    dsimp only [c']
    rw [← map_pow, ← map_pow, hpow, map_one, map_one]
  have hnorm' (p) : tensorNormUnits K P M (c' p) = 1 := by
    dsimp only [c']
    rw [transportUnit_norm, tensorNormUnits_extend, hnorm, map_one]
  have hcompat (b : B) : algebraMap P M (e ((1 : K) ⊗ₜ[F] b)) = algebraMap B M b := by
    apply Subtype.ext
    change (e ((1 : K) ⊗ₜ[F] b) : Ω) = (b : Ω)
    rw [show (e ((1 : K) ⊗ₜ[F] b) : Ω) = ((1 : K) : Ω) * (b : Ω) from
      WeilGm.coprimeCompositumAlgEquiv_tmul_val K B hcop _ _, OneMemClass.coe_one, one_mul]
  have hrestrict (σ : Gal(M/P)) :
      ρ (σ.restrictScalars K) =
        (((σ.restrictScalars B).restrictNormal L) : Gal(L/B)).restrictScalars F := by
    ext l
    apply (algebraMap L M).injective
    change algebraMap L M (((σ.restrictScalars K).restrictScalars F).restrictNormal L l) =
      algebraMap L M ((σ.restrictScalars B).restrictNormal L l)
    rw [AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictNormal_commutes]
    rfl
  have hpdiag (p : Gal(M/P) × Gal(M/P)) :
      diagonalCocycle c' p = Units.map (algebraMap L M).toMonoidHom (d
        (((p.1.restrictScalars B).restrictNormal L),
          ((p.2.restrictScalars B).restrictNormal L))) := by
    change diagonalUnit (transportUnit e (extendTensorUnit M
      (c (ρ (p.1.restrictScalars K), ρ (p.2.restrictScalars K))))) = _
    rw [diagonalUnit_transport e hcompat, diagonalUnit_extend, hrestrict, hrestrict]
    rfl
  let : SMul Gal(M/P) Mˣ := ⟨fun σ x => Units.map σ.toRingHom x⟩
  have hdiag' : IsMulCoboundary₂ (diagonalCocycle c') := by
    rw [show diagonalCocycle c' = _ from funext hpdiag]
    exact hdiag
  obtain ⟨N, _, _, _, _, _, _, a', ha', hnorm_a', hδ⟩ :=
    tensorNormOnePrimitive_of_diagonal hP hc' hpow' hnorm' hdiag'
  let : Algebra F N := Algebra.compHom N (algebraMap F K)
  have : IsScalarTower F K N := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower F M N := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap K N (algebraMap F K x) = algebraMap M N (algebraMap F M x)
    rw [IsScalarTower.algebraMap_apply F K M, IsScalarTower.algebraMap_apply K M N]
  let : Algebra L N := Algebra.compHom N (algebraMap L M)
  have : IsScalarTower L M N := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower F L N := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap F N x = algebraMap M N (algebraMap L M (algebraMap F L x))
    rw [← IsScalarTower.algebraMap_apply F L M, ← IsScalarTower.algebraMap_apply F M N]
  let a (σ : Gal(N/K)) := (transportUnit e).symm (a' σ)
  have ha (σ : Gal(N/K)) : transportUnit e (a σ) = a' σ :=
    (transportUnit e).apply_symm_apply _
  refine ⟨K, hK, N, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, a, ?_, ?_, ?_⟩
  · intro σ
    apply (transportUnit e).injective
    rw [map_pow, ha, ha', map_one]
  · intro σ
    rw [← transportUnit_norm e, ha]
    exact hnorm_a' σ
  · intro σ τ
    apply (transportUnit e).injective
    rw [map_mul, map_div, transportUnit_action, ha, ha, ha]
    change tensorDifferential a' σ τ = _
    rw [hδ]
    change extendTensorUnit N (transportUnit e (extendTensorUnit M
      (c (ρ (σ.restrictNormal M), ρ (τ.restrictNormal M))))) =
        transportUnit e (extendTensorUnit N
          (c ((σ.restrictScalars F).restrictNormal L, (τ.restrictScalars F).restrictNormal L)))
    rw [← transportUnit_extend e]
    have hρ (s : Gal(N/K)) : ρ (s.restrictNormal M) = (s.restrictScalars F).restrictNormal L := by
      have hM : (s.restrictNormal M).restrictScalars F = (s.restrictScalars F).restrictNormal M := by
        apply AlgEquiv.ext
        intro m
        apply (algebraMap M N).injective
        change algebraMap M N (s.restrictNormal M m) =
          algebraMap M N ((s.restrictScalars F).restrictNormal M m)
        rw [AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictNormal_commutes]
        rfl
      change ((s.restrictNormal M).restrictScalars F).restrictNormal L = _
      rw [hM]
      exact (IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply L M (s.restrictScalars F)).symm
    rw [hρ, hρ]
    congr 1
    apply Units.ext
    change Algebra.TensorProduct.lTensor (S := B) B (IsScalarTower.toAlgHom F M N)
      (Algebra.TensorProduct.lTensor (S := B) B (IsScalarTower.toAlgHom F L M) _) =
        Algebra.TensorProduct.lTensor (S := B) B (IsScalarTower.toAlgHom F L N) _
    have hcomp : (IsScalarTower.toAlgHom F M N).comp (IsScalarTower.toAlgHom F L M) =
        IsScalarTower.toAlgHom F L N :=
      AlgHom.ext fun x => (IsScalarTower.algebraMap_apply L M N x).symm
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_id_comp, hcomp]

end Langlands.ClassFieldTheory.Global.TensorUnitShapiro
