import Langlands.Endoscopy.CoTempered.InitialLinear
import Langlands.Endoscopy.Classification.LocalAubert

/-! # Connected coordinates for the two table multiplicity comparisons -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification SmoothRep GeneralLinear
open Aubert.General Aubert.General.RationalPointFamily Group.RelativeWeylIndexing InitialProduct
open scoped Classical CategoryTheory.MonObj

universe t v k i g r o u
set_option maxHeartbeats 3500000
namespace InitialRoute
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {H H' : B.C.G} {m : ℕ} (δ : B.Duality) (P : TableLevi B E H H' m)
    (φ : GeneralLinear m E ≃ₜ* GeneralLinear m E)

/-- Realize both occurrences of the chosen table Levi by associated standard indices.
Require the stated GL action and an inner action on the residual coordinates. -/
def Connected : Prop :=
  ∃ (F : Type g) (_ : Field F) (_ : ValuativeRel F) (_ : TopologicalSpace F)
    (_ : IsNonarchimedeanLocalField F) (D C R : LocalGroup.RationalChart F)
    (e : D.X ≃ₜ* (B.Y.group H).X) (hc : ∀ x, x ∈ (B.Y.group H).identity)
    (a : C.X ≃ₜ* GeneralLinear m E) (b : R.X ≃ₜ* (B.Y.group H').X)
    (hc' : ∀ x, x ∈ (B.Y.group H').identity) (J : Finset D.Roots) (fw : Fintype (Weyl D.i)),
    letI := fw
    let cs := canonicalCoxeterSystem D.reductive D.i D.maximal D.ν D.generic
    ∃ (n : Group.RelativeWeyl.normalizer (torusPoints D.i))
      (hn : QuotientGroup.mk n = longestRep cs J),
      let J' := associatedSubset cs J
      let f := conjugationEquiv (n : D.X) (conjugationMembership_of_map_eq _
        (canonicalAssociatedLeviConjugation D.reductive D.i D.maximal D.ν D.generic J n hn))
      ∃ (h : InitialChart.Match D e J P) (h' : InitialChart.Match D e J' P)
        (q : levi D.i D.ν J' ≃ₜ* (C.X × R.X)) (s : Finset J' ≃ Finset C.Roots × Finset R.Roots),
        letI := (canonicalStandardLevi_isClosed D.i D.ν J').locallyCompactSpace
        Splits (standard.{g,r} C) (standard.{g,r} R) (restricted.{g,r} D J') q s ∧
        (∀ x, h'.coords x = (a (q x).1, b (q x).2)) ∧ InitialLinear.BlockRadicals C a ∧
        (∀ π, δ.dual H π = (D.atGroup e hc).dual π) ∧
        (∀ τ, δ.dual H' τ = (R.atGroup b hc').dual τ) ∧
        ∃ z : (B.Y.group H').X, ∀ x, h'.coords (f x) =
          (φ (h.coords x).1, z * (h.coords x).2 * z⁻¹)

/-- Compare the two actual counts. Only the Jacquet comparison reflects the GL factor. -/
def Compared (Y : SmoothRep.{0,u,max (g+1) r} ℂ (GeneralLinear m E)) : Prop :=
  ∀ (π : B.S.Irr H) (τ : B.S.Irr H') (j : ℕ),
    (HasJordanHolderMultiplicity (TableLevi.induced.{t,v,k,i,g,max (g+1) r,o,u} P Y τ).obj
        ((B.Y.group H).model π).obj j ↔
      HasJordanHolderMultiplicity (TableLevi.induced.{t,v,k,i,g,max (g+1) r,o,u} P Y
        (δ.dual H' τ)).obj ((B.Y.group H).model (δ.dual H π)).obj j) ∧
    (P.Multiplicity ((B.Y.group H).model π) Y ((B.Y.group H').model τ) j ↔
      P.Multiplicity ((B.Y.group H).model (δ.dual H π)) (SmoothRep.pullback φ Y)
        ((B.Y.group H').model (δ.dual H' τ)) j)
end InitialRoute

/-- The geometric hypotheses suffice for every irreducible supercuspidal GL factor. -/
def InitialRouteStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {H H' : B.C.G} {m : ℕ} (δ : B.Duality) (P : TableLevi B E H H' m)
    (φ : GeneralLinear m E ≃ₜ* GeneralLinear m E), InitialRoute.Connected δ P φ →
    ∀ Y : SmoothRep.{0,u,max (g+1) r} ℂ (GeneralLinear m E), Y.IsIrreducible →
      IsSupercuspidal Y.representation → InitialRoute.Compared δ P φ Y

end Langlands.Endoscopy.CoTempered
