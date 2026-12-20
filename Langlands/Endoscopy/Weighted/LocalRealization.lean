import Langlands.Endoscopy.Weighted.LocalPairedTransfer

/-! # Realizing the stable recursion from the local Lie families -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard

universe a x y g u v w

namespace InducedLieDiagram

/-- Real coordinates for the volumes at every occurring subsystem, to be
used over both fields. -/
structure Frames {A : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ]
    {r : Γ →* A.datum.Aut} {S : Set A.I} (D : InducedLieDiagram r S) where
  V : Occurring r S → Type w
  [norm : ∀ i, NormedAddCommGroup (V i)]
  [inner : ∀ i, InnerProductSpace ℝ (V i)]
  [finite : ∀ i, FiniteDimensional ℝ (V i)]
  e : ∀ i, V i ≃ₗ[ℝ] RealCocharacters (D.H i)

attribute [instance] Frames.norm Frames.inner Frames.finite

/-- Local input for one field with standard measures at every node. The
centralizer tori and their identifications are to be constructed. -/
structure LocalData {A : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ]
    {r : Γ →* A.datum.Aut} {S : Set A.I} {D : InducedLieDiagram r S} (E : D.Frames)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (π : UnramifiedQuotient F Γ) where
  C : ∀ i, LocalLevi π (D.action i) (D.T i)
  U : ∀ i, LocalLieFamily (C i) (E.e i)
  standard : ∀ i, (U i).Standard
  integral : ∀ i, (U i).Integral
  quasi : ∀ i, IsQuasiSplit (C i).M

end InducedLieDiagram

open InducedLieDiagram

/-- Simultaneous realization with the prescribed ordinary families. -/
def LocalRealizationStatement {A : BasedDatum.{a,x,y}} {Γ : Type g} [Group Γ] [Finite Γ]
    {r : Γ →* A.datum.Aut} {S : Set A.I} {D : InducedLieDiagram.{a,x,y} r S} {E : Frames.{w} D}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient L Γ}
    (X : LocalData E π) (Y : LocalData E π') : Prop :=
  IsUnit (Nat.card A.datum.weylGroup : SeparableClosure F) →
  IsUnit (Nat.card A.datum.weylGroup : SeparableClosure L) →
  ∃ (R : Realization.{u,u,u,0,w,u} D π) (R' : Realization.{v,v,v,0,w,v} D π'),
    (∀ i, R.units i = (X.U i).family) ∧ (∀ i, R'.units i = (Y.U i).family) ∧
    LocalInducedModels R.atParameter R'.atParameter

end Langlands.Endoscopy.Weighted
