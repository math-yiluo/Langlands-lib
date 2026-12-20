import Langlands.Endoscopy.Weighted.ModelTower
import Langlands.Endoscopy.Weighted.RegularLieComparison
import Langlands.Endoscopy.Weighted.ToralIntegral

/-! # Regular parameters on stable towers of integral models -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RationalLie

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard GeometricLie
open scoped ValuativeRel CategoryTheory.MonObj

universe u v w r s t i j k l

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
  {A : BasedDatum.{w,r,l}} {ρ : Γ →* A.datum.Aut} {S : Set A.I}
  {π : UnramifiedQuotient F Γ} {b : RegularParameter π ρ S}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "K" => SeparableClosure F

/-- Geometric conjugacy to the image of a torus tangent with coordinates `X`.
The embedding can be chosen independently of the rational stabilizer map. -/
def HasToralRepresentative [IsAffine T.X.left] (X : ToralPoint A K)
    (e : A.X ≃ₗ[ℤ] geometricCharacters T) {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] (x : Space G) : Prop :=
  letI : IsAffineHom T.toGrp.X.hom := isAffineHom_of_isAffine _
  let TK := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T
  ∃ (j : T.toGrp ⟶ G) (ξ : lieKernel TK.toGrp K) (g : Points K G),
    IsClosedSubgroup ((GroupScheme.baseChange (algebraBaseMap F K)).map j) ∧
    (∀ χ, X χ = (Lie.characterValue (e χ) ξ.val : DualNumber K).snd) ∧
    adjoint G K g (extend K G x).val = Lie.targetMapLinear j K
      (Lie.kernelBaseChangeLinearEquiv F K T.toGrp K (Additive.ofMul ξ))

/-- A regular tower with Lie lattice, ambient Haar measure and stabilizer
identifications supplied by the models and their closed embeddings. -/
def regularModelTower [IsAffine T.X.left] (X : ToralPoint A K) (hx : toralOrbit S X = b.val)
    (e : A.X ≃ₗ[ℤ] geometricCharacters T) (hT : IsTorus T.toGrp) (hc : ToralChart S ρ π.proj X e)
    {α : Type s} (H : StableTower.{s,t} α) (N : α → ModelNode.{u,i,j,k} T)
    (p : ∀ a, (N a).Realized) (root : α) : RegularLieTower b where
  X := X
  orbit := hx
  T := T
  hT := hT
  e := e
  chart := hc
  sums := modelTower H N p
  root := root

/-- Support from geometric representatives and a volume test for reduction
measures at every node of the regular tower. -/
def RegularModelTowerStatement {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
    {A : BasedDatum.{w,r,l}} {ρ : Γ →* A.datum.Aut} {S : Set A.I}
    {π : UnramifiedQuotient F Γ} {b : RegularParameter π ρ S}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]
    (X : ToralPoint A (SeparableClosure F)) (hx : toralOrbit S X = b.val)
    (e : A.X ≃ₗ[ℤ] geometricCharacters T) (hT : IsTorus T.toGrp) (hc : ToralChart S ρ π.proj X e)
    {α : Type s} (H : StableTower.{s,t} α) (N : α → ModelNode.{u,i,j,k} T)
    (p : ∀ a, (N a).Realized) (root : α) : Prop :=
  let D := regularModelTower X hx e hT hc H N p root
  (ToralIntegralStatement.{u} →
    (∀ a c, HasToralRepresentative X e ((N a).point c)) → D.Supported) ∧
  ∀ m : ∀ a, (N a).data.Measures,
    D.ReductionMeasures m ↔ ∀ a, (N a).Normalized e hT (m a)

end Langlands.Endoscopy.Weighted.RationalLie
