import Langlands.Stabilization.Global.HeckeFamilyProduct
import Langlands.Global.AdelicOpenIwasawaCompact

/-! # Combining the infinite factors of a product of Hecke tests -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTrace

namespace Langlands.Stabilization.Global

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {D : HeckeData F G} {σ : HeckeData.Symmetries F G} {S : Finset (Place F)}

/-- The finite place viewed as one of the selected places. -/
def selectedFinite (S : Finset (Place F)) (p : finitePlacesIn S) : S :=
  ⟨.inr p.val, Finset.mem_preimage.mp p.property⟩

namespace HeckeData

/-- The finite inputs, extended by zero at the unused indices. -/
def finiteFactors (f : ∀ v : S, D.localTests σ v.val) (p : FinitePlace F) :
    D.localTests σ (.inr p) :=
  if hp : p ∈ finitePlacesIn S then f (selectedFinite S ⟨p,hp⟩) else 0

/-- The archimedean product on the whole infinite adelic group. -/
def jointFactor (h : ∀ v, Sum.inl v ∈ S) (f : ∀ v : S, D.localTests σ v.val)
    (x : InfiniteAdelicGroupPoints F G) : ℂ :=
  ∏ v : InfinitePlace F, (f ⟨.inl v,h v⟩).val (InfiniteAdelicGroupPoints.atPlace F G v x)

def ProductAt.TwistPreserves (M : D.ProductAt σ S) : Prop :=
  ∀ k ∈ outside (G := G) M.K (finitePlacesIn S), D.θ k ∈ outside (G := G) M.K (finitePlacesIn S)

end HeckeData

/-- Reindexing of the product, membership of its joint infinite factor
in the slice space and the outside level of the whole tensor. -/
def JointTensorStatement : Prop :=
  HeckeFamilyProductStatement.{0,0,0} → PlaceTestsStatement →
  ∀ {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} (h : ∀ v, Sum.inl v ∈ S),
    (∀ φ : ↥S → ℂ, ∏ v, φ v = (∏ v : InfinitePlace F, φ ⟨.inl v,h v⟩) *
      ∏ p : finitePlacesIn S, φ (selectedFinite S p)) ∧
    ∀ {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
      {D : HeckeData F G} {σ : HeckeData.Symmetries F G} (M : D.ProductAt σ S)
      (f : ∀ v : S, D.localTests σ v.val),
    (∃ u : D.infiniteTests σ, u.val = HeckeData.jointFactor h f ∧
      M.tensor f = D.restricted σ M.K (finitePlacesIn S) u (HeckeData.finiteFactors f)) ∧
    (M.TwistPreserves → M.tensor f ∈ D.atLevel M.K (finitePlacesIn S))

end Langlands.Stabilization.Global
