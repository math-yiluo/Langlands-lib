import Langlands.Endoscopy.CoTempered.StarSegmentIndex
import Langlands.Endoscopy.CoTempered.Initial.Bases

/-! # Recovering a segment label from a bounded Weil class -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure Langlands.VirtualRepresentation.Weil
open scoped Classical
universe u g r i o w t v k a l

private theorem indexedAt {V : Type t} [Group V] [TopologicalSpace V]
    {P Q : StarPlace.{u,t} V} {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    {f : ∀ δ, weilSubgroup P.F P.E →* ComplexGL (S.deg δ)}
    {E : StarSegmentData Q S} (h : P = Q) (hw : HEq f E.weil) (e : E.Indexed) :
    ∃ a : Λ ≃ {b : P.Label // P.UnitaryClass b},
      ∀ δ, matrixConstituents (f δ) = {(a δ).val} := by
  subst Q
  cases eq_of_heq hw
  exact e

private theorem cover {B : Type*} {W : Type w} {Λ : Type l} {P : B → Prop}
    (e : Λ ≃ {b : B // P b}) (basis : W ↪ B) (f : Λ → W)
    (read : ∀ δ, (e δ).val = basis (f δ)) (φ : Multiset (W × ℕ))
    (unit : ∀ b d, (b,d) ∈ φ → P (basis b)) :
    Function.Injective f ∧ (∀ b d, (b,d) ∈ φ → ∃ δ, f δ = b) := by
  constructor
  · intro b d hbd
    apply e.injective
    exact Subtype.ext ((read b).trans ((congrArg basis hbd).trans (read d).symm))
  intro b d mem
  obtain ⟨δ,hδ⟩ := e.surjective ⟨basis b,unit b d mem⟩
  exact ⟨δ,basis.injective ((read δ).symm.trans (congrArg Subtype.val hδ))⟩

theorem starSegmentIndex : StarSegmentIndexStatement.{u,g,r,i,o,w,t,v,k,a,l} := by
  intro V _ _ L G Λ S A h
  constructor
  · obtain ⟨e,he⟩ := h
    intro b d hbd
    apply e.injective
    apply Subtype.ext
    exact Multiset.singleton_inj.mp ((he b).symm.trans (hbd.trans (he d)))
  intro W _ c Z
  obtain ⟨e,he⟩ := indexedAt (P := c.X.D.factors.place c.T.base) (Q := A.P)
    (S := S) (f := c.mark.ordinary.weil) (E := A.E)
    c.inRange.2.1.1 c.inRange.2.2.1 h
  have read (δ) : (e δ).val = c.blocks.basis (Z.Z.f δ) :=
    Multiset.singleton_inj.mp ((he δ).symm.trans (Z.ordinary δ))
  have allUnits (b : W) (d : ℕ) (mem : (b,d) ∈ c.X.φ₀) :
      (c.X.D.factors.place c.T.base).UnitaryClass (c.blocks.basis b) := by
    obtain ⟨U⟩ := initialBasesExist c
    obtain ⟨ht,_,hs,hc⟩ := U.block b d mem
    exact ⟨c.X.dim b,U.ρ b,ht,U.second b,hs,hc⟩
  obtain ⟨inj,occurs⟩ := cover (P := (c.X.D.factors.place c.T.base).UnitaryClass)
    e c.blocks.basis Z.Z.f read c.X.φ₀ allUnits
  refine ⟨inj,occurs,?_⟩
  intro C
  obtain ⟨δ,hδ⟩ := occurs C.ρ C.d (C.mem C.d le_rfl C.dt rfl)
  exact ⟨δ,hδ,fun _ hy => inj (hy.trans hδ.symm)⟩

end Langlands.Endoscopy.CoTempered
