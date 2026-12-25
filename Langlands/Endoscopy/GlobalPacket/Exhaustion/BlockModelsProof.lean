import Langlands.Endoscopy.GlobalPacket.Exhaustion.BlockModels

/-! # Reading the label fibres of a localized block model -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Packet Parameter.GlobalGL Langlands.Endoscopy.GlobalPacket.Localization

universe v p r w y

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] {σ : HeckeData.Symmetries F X.G}

private theorem counts (O : OccurrenceModel.{v,p,r,0,0,w} X σ)
    (L : RestrictedOccurrences (P := O.P) O.U → Prop) (m : ℕ)
    (h : ∀ π, π.val.pairing O.loc = O.ε ↔ L π) (hm : Fintype.card O.C = m) :
    O.Counts.{v,p,r,w,y} L m := by
  refine ⟨h, hm, ?_⟩
  intro Y label a
  let e := Fintype.equivFinOfCardEq hm
  exact ⟨{
    toFun := fun i => (e i.val.1, ⟨i.val.2.val, (h _).mp i.val.2.property, i.property⟩)
    invFun := fun i => ⟨(e.symm i.1, ⟨i.2.val, (h _).mpr i.2.property.1⟩), i.2.property.2⟩
    left_inv := fun i => Subtype.ext (Prod.ext (e.symm_apply_apply i.val.1) rfl)
    right_inv := fun i => Prod.ext (e.apply_symm_apply i.1) rfl }⟩

section
variable {E : Type} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} {s : Blocks c} (B : BlockPacket.{v,p,r,w} X σ s)

private theorem model_pairing {Γ : Type} [AddCommGroup Γ] [Finite Γ] (j : Γ →+ s.family.Full)
    (ε : AddChar Γ ℂ) (m : ℕ) (π : RestrictedOccurrences (P := B.P) B.U) :
    π.val.pairing (B.model j ε m).loc = (pairing B.D π.val).compAddMonoidHom j := by
  ext x
  exact (π.val.pairing_apply (fun v => (B.D v).full.toAddMonoidHom.comp j) x).trans
    (pairing_apply B.D π.val (j x)).symm

private theorem model_test {Γ : Type} [AddCommGroup Γ] [Finite Γ] (j : Γ →+ s.family.Full)
    (ε : AddChar Γ ℂ) (m : ℕ) (π : RestrictedOccurrences (P := B.P) B.U) :
    π.val.pairing (B.model j ε m).loc = ε ↔ (pairing B.D π.val).compAddMonoidHom j = ε :=
  iff_of_eq (congrArg (fun χ : AddChar Γ ℂ => χ = ε) (model_pairing B j ε m π))

private theorem full_counts (hr : SelectionTestStatement.{0,v,0,p,r}) :
    B.full.Counts.{v,p,r,w,y} (fun π => RowTest (R := B.R) B.D π.val 0) 1 := by
  refine counts _ _ _ (fun π => ?_) (Fintype.card_fin 1)
  exact (hr B.D π.val B.h).1

end

theorem blockModels : BlockModelsStatement.{v,p,r,w,y} := by
  intro hr ho F _ _ X _ _ σ
  constructor
  · intro _ s B
    refine ⟨full_counts B hr, ?_, ?_⟩
    · intro hd hz
      constructor
      · refine counts _ _ _ (fun π => ?_) (Fintype.card_fin 1)
        refine (model_test B s.family.spMap.toAddMonoidHom B.h.epsilonSp 1 π).trans ?_
        exact (selectedSp_full B.D π.val B.h hz).trans (hr B.D π.val B.h).1
      · intro π x
        rw [model_pairing]
        exact pairing_sp B.D π.val hd x
    · intro hd hz hdeg
      constructor
      · refine counts _ _ _ (fun π => ?_)
          ((Fintype.card_fin s.evenOrbitCount).trans (ho s hdeg))
        refine (model_test B (s.family.evenMap hz).toAddMonoidHom (B.h.epsilonEven hz)
          s.evenOrbitCount π).trans ?_
        exact (hr B.D π.val B.h).2 hz
      · intro π x
        rw [model_pairing]
        exact pairing_even B.D π.val hd hz x
  · intro E _ _ _ _ d s B hsplit
    refine ⟨full_counts B hr, ?_⟩
    intro p w h
    let _ := hsplit p w h
    refine ⟨d.seed_swap w, fun π hp => ?_⟩
    exact (π.val.finite.mem_toFinset.mp hp) (Unitary.Datum.empty_character _ _)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
