import Langlands.Geometry.Building.TameDescent.FiniteUnramifiedActionRestriction

/-! # The finite coefficient action and the descent image -/

set_option autoImplicit false
set_option maxHeartbeats 500000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

variable {F l : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l] [Algebra F l]

namespace KPBuildingDatum.UpperBuildingComparison

variable [IsGalois F l]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [finiteAlgebra : Algebra l (inertiaFixedField F)] [IsScalarTower F l (inertiaFixedField F)]
  [upperAlgebra : Algebra (inertiaFixedField l) (inertiaFixedField F)]
  [upperTower : @IsScalarTower l (inertiaFixedField l) (inertiaFixedField F)
    inferInstance upperAlgebra.toSMul finiteAlgebra.toSMul]

local notation "K" => inertiaFixedField F
local notation "L" => inertiaFixedField l
local notation "res" => (AlgEquiv.restrictNormalHom l :
  (inertiaFixedField F ≃ₐ[F] inertiaFixedField F) →* (l ≃ₐ[F] l))

variable {𝔅 : KPBuildingAssignment.{u}} {hG : IsConnectedReductive G}
  {P : (𝔅.datum F G hG).UnramifiedFixedBuildingData}
  {Q : (𝔅.datum l (baseChanged F l G)
    (isConnectedReductive_baseChanged F l G hG)).UnramifiedFixedBuildingData}
  (C : UpperBuildingComparison P Q)

/-- A semilinear finite-field Galois action agrees with upper restriction. -/
theorem equiv_emb_action (h𝔅 : 𝔅.IsValid) (e : L ≃ₐ[l] K)
    (he : ∀ x : L, algebraMap L K x = e x)
    {a : (l ≃ₐ[F] l) →* Equiv.Perm (𝔅.baseChangeBuilding F l G hG)}
    (ha : 𝔅.IsGaloisBuildingAction F l G hG a)
    (σ : K ≃ₐ[F] K) (y : 𝔅.baseChangeBuilding F l G hG) :
    C.equiv (Q.emb (a (res σ) y)) = P.coeff.action σ (C.equiv (Q.emb y)) :=
  C.equiv_emb_action_of_isEquivariantBuildingIso e he
    (h𝔅 l (baseChanged F l G) (isConnectedReductive_baseChanged F l G hG)).groupAxioms
    σ (res σ) rfl (a (res σ)) (ha (res σ)) y

/-- Once a finite action agrees with upper restriction, the finite factor of
the base embedding has exactly the fixed points of that action as its image. -/
theorem range_embedding_eq_fixed
    {a : (l ≃ₐ[F] l) →* Equiv.Perm (𝔅.baseChangeBuilding F l G hG)}
    (hagree : ∀ σ : K ≃ₐ[F] K, ∀ y,
      C.equiv (Q.emb (a (res σ) y)) = P.coeff.action σ (C.equiv (Q.emb y)))
    {b : 𝔅.building F G hG → 𝔅.baseChangeBuilding F l G hG}
    (hb : ∀ x, C.equiv (Q.emb (b x)) = P.emb x) :
    Set.range b = {y | ∀ s : l ≃ₐ[F] l, a s y = y} := by
  have hinj := C.equiv.injective.comp Q.injective
  ext y
  constructor
  · rintro ⟨x, rfl⟩ s
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective K s
    have hx : P.emb x ∈ Set.range P.emb := Set.mem_range_self x
    rw [P.range_eq] at hx
    apply hinj
    change C.equiv (Q.emb (a (res σ) (b x))) = C.equiv (Q.emb (b x))
    rw [hagree, hb, hx σ]
  · intro hy
    have hz : C.equiv (Q.emb y) ∈ Set.range P.emb := by
      rw [P.range_eq]
      intro σ
      rw [← hagree, hy (res σ)]
    obtain ⟨x, hx⟩ := hz
    exact ⟨x, hinj ((hb x).trans hx)⟩

end KPBuildingDatum.UpperBuildingComparison

end Langlands.Geometry.Building
