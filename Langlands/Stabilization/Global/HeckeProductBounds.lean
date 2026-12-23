import Langlands.Stabilization.Global.HeckeProductRows

/-! # Local Hecke types and a common global bound -/

noncomputable section
set_option autoImplicit false
open scoped Classical CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data

namespace Langlands.Stabilization.Global

universe u i r k z j p w t y

namespace FamilySystem.PositiveExpansion.Localization

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {W : Type u} [Group W] [TopologicalSpace W]
  {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {A : FamilySystem.{u,i,r} D L a} {E : PositiveExpansion.{u,i,r,k,z} A}
  (K : Localization.{u,i,r,j,p,w,t,y,k,z} E)

/-- Compact subgroups for an ordinary endoscopic target. At finite places
only one sufficiently small open subgroup has to respect the local choices. -/
structure CompactCoordinates (e : K.U) where
  ordinary : ∀ x, (A.H e.val).θ x = x
  point : ∀ v : K.S, PlaceGroupPoints F (A.group e.val) v.val ≃* (K.system v).H (K.loc v e)
  scale : K.S → ℂ
  pull : ∀ v f x, (K.target v e f).val x = scale v * f.val (point v x)
  arch : ∀ (v : K.S) (k : (A.H e.val).K),
    point v (atPlace F _ v.val (ofInfinite F _ k.val)) ∈ (K.system v).K (K.loc v e)
  level : OpenSubgroup (FiniteAdelicGroupPoints F (A.group e.val))
  finite : ∀ (v : K.S) (k : level),
    point v (atPlace F _ v.val (ofFinite F _ k.val)) ∈ (K.system v).K (K.loc v e)
  outside : ∀ (k : level) p, p ∉ finitePlacesIn K.S →
    atPlace F _ (.inr p) (ofFinite F _ k.val) ∈ (K.B.target e).K p

end FamilySystem.PositiveExpansion.Localization

/-- Bounded local types give a uniform family bound on the assembled tests. -/
def HeckeProductBoundsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {W : Type u} [Group W] [TopologicalSpace W]
    {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {A : FamilySystem.{u,i,r} D L a} {E : FamilySystem.PositiveExpansion.{u,i,r,k,z} A}
    (K : FamilySystem.PositiveExpansion.Localization.{u,i,r,j,p,w,t,y,k,z} E),
    (∀ e, Nonempty (K.CompactCoordinates e)) →
    ∀ b : ∀ v, (K.system v).Bound, ∃ c : A.FamilyBound,
      ∀ X Y, K.assemble X Y → (∀ v, (b v).Contains (X v)) → c.Contains Y

end Langlands.Stabilization.Global
