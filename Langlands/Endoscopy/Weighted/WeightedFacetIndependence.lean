import Langlands.Endoscopy.Weighted.OrdinaryChart
import Langlands.BruhatTits.IntegralModels.FiniteReductiveQuotient

/-! # Field independence at the hyperspecial facet for one ordinary class -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.TorusPointsTensorGalois Nonstandard Langlands.Ngo.Nonstandard
open LocalDuality Representation
open scoped CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace LocalLevi

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I} (C : LocalLevi π ρ S)

/-- The reductive special fibre of the ambient model. -/
abbrev specialGroup := (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj C.B.group

local instance : IsAffineHom C.specialGroup.X.hom := C.special.isAffineHom

/-- Number of residue-field points of the special fibre. -/
def specialCount : ℕ := Nat.card (rationalPoints C.specialGroup)

theorem specialCount_pos : 0 < C.specialCount := by
  let _ : Smooth C.specialGroup.X.hom := C.special.smooth
  let _ := finite_rationalPoints C.specialGroup
  exact Nat.card_pos

def tangentDim {k : Type*} [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] : ℕ := Module.finrank k (RationalLie.Space G)

/-- Dimension at the identity of the smooth special fibre. -/
def specialDim : ℕ := tangentDim C.specialGroup

end LocalLevi

universe i x y g r u v w

/-- For integral regular parameters with equal graded toral labels, compare
the normalized facet tests at classes lifted by the same Levi coroot sum. -/
def WeightedFacetIndependenceStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {Γ : Type g} [Group Γ] [Finite Γ]
    {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {π₀ : Gal(AlgebraicClosure k/k) →* Γ} {π : UnramifiedQuotient F Γ}
    {π' : UnramifiedQuotient L Γ} (P : LabelField π₀ π) (Q : LabelField π₀ π')
    {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {C : LocalLevi π ρ S} {C' : LocalLevi π' ρ S}
    (U : LocalLieFamily C e) (U' : LocalLieFamily C' e) {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    U.Integral → U.Standard → U'.Integral → U'.Standard →
    ∀ {b : RegularParameter π ρ S} {c : RegularParameter π' ρ S}, b.Integral → c.Integral →
    ∀ {l : ToralLabel D (AlgebraicClosure k)}
      {X : ToralPoint D P.tame.tameField} {Y : ToralPoint D Q.tame.tameField},
      HasToralLabel P.grading.graded X l → HasToralLabel Q.grading.graded Y l →
    ∀ (A : U.OrdinaryChart b (P.tame.geometricPoint X))
      (B : U'.OrdinaryChart c (Q.tame.geometricPoint Y))
      (a : (U.family.data b).C) (a' : (U'.family.data c).C) (y : D.Y),
      y ∈ Submodule.span ℤ (D.datum.coroot '' S) →
      Coinvariants.mk (torusAction F (SeparableClosure F) A.T) (A.cocharacters y) = A.index a →
      Coinvariants.mk (torusAction L (SeparableClosure L) B.T) (B.cocharacters y) = B.index a' →
      (U.family.data b).facetTerm (U.family.measures b)
          (hyperspecialMass (Nat.card k) C.specialCount C.specialDim)
          (compactRatio A.characters A.hm.1) a =
        (U'.family.data c).facetTerm (U'.family.measures c)
          (hyperspecialMass (Nat.card k) C'.specialCount C'.specialDim)
          (compactRatio B.characters B.hm.1) a'

end Langlands.Endoscopy.Weighted
