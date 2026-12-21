import Langlands.Endoscopy.Weighted.LocalModel

/-! # The ambient unramified group with an integral model and a split torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalModel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Langlands.LinearAlgebra
open scoped ValuativeRel CategoryTheory.MonObj

universe u

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
local notation "K" => SeparableClosure F

/-- A connected reductive group over `F` with a smooth integral model whose special fibre is
connected reductive, together with an integral torus. Its generic fibre is a maximal torus
over the separable closure `K`, split there. Its root datum over `K` is identified with the
abstract datum `D`, and the Galois action on characters is the action `ρ ∘ π`. -/
structure Ambient (π : UnramifiedQuotient F Γ) (ρ : Γ →* D.datum.Aut) where
  /-- The group over `F`. -/
  G : GroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffineHom G.X.hom]
  [finiteType : LocallyOfFiniteType G.X.hom]
  reductive : IsConnectedReductive G
  /-- The integral model. -/
  model : IntegralModel ↥𝒪[F] F G
  smooth : model.IsSmooth
  special : IsConnectedReductive
    ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj model.group)
  /-- The integral torus. -/
  T : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))
  j : T.toGrp ⟶ model.group
  isTorus : RelativeTorus.IsTorus T.toGrp
  closed : IsClosedSubgroup j
  maximal : IsMaximalTorus (T := (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj T)
    ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).map j)
  [torusAffine : IsAffineHom
    ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj T).toGrp.X.hom]
  split : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj
    ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj T)).toGrp
  maximalSplit : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj
      ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj T))
    ((GroupScheme.baseChange (algebraBaseMap F K)).map
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map j ≫ model.genericIso.hom))
  /-- The roots over `K`. -/
  rootIndex : Type u
  [finiteRootIndex : Finite rootIndex]
  rootDatum : RootDatum rootIndex
    (characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj
      ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj T)))
    (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj
      ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj T)))
  isRootDatum : IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj
      ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj T))
    ((GroupScheme.baseChange (algebraBaseMap F K)).map
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map j ≫ model.genericIso.hom))
    rootDatum
  reduced : rootDatum.IsReduced
  /-- The identification with the abstract datum. -/
  weight : D.X ≃ₗ[ℤ] characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj
      ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj T))
  index : rootIndex ≃ D.I
  root (i : rootIndex) : weight (D.datum.root (index i)) = rootDatum.root i
  pairing (i : rootIndex) (χ : D.X) :
    rootDatum.toLinearMap (weight χ) (rootDatum.coroot i) =
      D.datum.toLinearMap χ (D.datum.coroot (index i))
  /-- The Galois action on characters is `ρ ∘ π`. -/
  action (σ : K ≃ₐ[F] K) (χ : D.X) :
    characterLattice.galoisRepresentation F K
        ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj T) σ (weight χ) =
      weight ((ρ (π.proj σ)).weightEquiv χ)

attribute [instance] Ambient.affine Ambient.finiteType Ambient.torusAffine Ambient.finiteRootIndex

end Langlands.Endoscopy.Weighted.LocalModel
