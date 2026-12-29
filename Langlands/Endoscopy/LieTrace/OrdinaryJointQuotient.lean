import Langlands.Endoscopy.LieTrace.OrdinaryPointedAction

/-! # Unramified pointed data for two ordinary integral models -/

noncomputable section

namespace Langlands.Endoscopy.LieTrace.OrdinaryContext

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open LocalDuality LieKernel Weighted Weighted.RationalLie Nonstandard
open Nonstandard.PrescribedDiagrams.Realization Langlands.LocalGalois.Separable
open Langlands.Ngo.PointedDatum
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
  (C : OrdinaryContext K G S H)

abbrev ambientPinned : DiagramPinned F K := { group := S, pin := C.pinS }
abbrev endoscopicPinned : DiagramPinned F K := { group := H, pin := C.pinH }

theorem ambientChamber : C.ambientPinned.RationalChamber :=
  fun σ => (C.pinS.starAction_eq_galoisAction σ (C.split.1.1 σ)).symm

theorem endoscopicChamber : C.endoscopicPinned.RationalChamber :=
  fun σ => (C.pinH.starAction_eq_galoisAction σ (C.split.2.1.1 σ)).symm

local notation "A" => pinningDatum C.pinS
local notation "B" => pinningDatum C.pinH

variable {C} [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {Γ : Type} [Group Γ] [Finite Γ] [TopologicalSpace Γ]
  {ρG : Γ →* basedAutomorphisms (pinningDatum C.pinS).datum (pinningDatum C.pinS).base}
  (d : Langlands.Ngo.PointedDatum (pinningDatum C.pinS) ρG)
  (π : UnramifiedQuotient F Γ) (φ : SeparableClosure F ≃ₐ[F] K)

/-- A pointed datum on a finite unramified quotient with the corrected dual
point and the prescribed Galois actions on both lattices. -/
structure RealizesPointed : Prop where
  adjusted : C.IsAdjustedPoint d.κ
  ambient : ∀ τ : Gal(SeparableClosure F/F),
    ambientAction ρG (π.proj τ) = C.pinS.galoisAction ((φ.symm.trans τ).trans φ)
  endoscopic : ∀ τ : Gal(SeparableClosure F/F),
    C.LiftsStar (d.parameterAction (π.proj τ)) (C.pinH.galoisAction ((φ.symm.trans τ).trans φ))

namespace RealizesPointed

variable {d π φ}

theorem star (h : RealizesPointed (C := C) d π φ) : RealizesEndoscopicStar (C := C) d π φ := by
  intro τ χ
  have hs := h.endoscopic τ
  rw [C.endoscopicChamber _] at hs
  exact hs.weight χ

theorem weight (h : RealizesPointed (C := C) d π φ) (τ : Gal(SeparableClosure F/F))
    (χ : (A).X) :
    (C.pinH.galoisAction ((φ.symm.trans τ).trans φ)).weightEquiv
      (Langlands.LinearAlgebra.RootDatumTranspose.transpose C.pinH.toSplitPinning.rootDatum
        C.pinS.toSplitPinning.rootDatum C.ell χ) =
    Langlands.LinearAlgebra.RootDatumTranspose.transpose C.pinH.toSplitPinning.rootDatum
      C.pinS.toSplitPinning.rootDatum C.ell ((d.endoscopicAction (π.proj τ)).weightEquiv χ) := by
  rw [d.endoscopic_weight]
  exact (h.endoscopic τ).weight χ

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- The same quotient and pointed datum work simultaneously for every row. -/
theorem row (h : RealizesPointed (C := C) d π φ) (hr : C.CarriesRoots)
    {y : Space H} (hy : y ∈ C.Rows) :
    ∃ (Y : ToralPoint B K) (c : RegularParameter π d.parameterAction d.rootSet),
      ToralRegular Y ∧ ToralRegular (C.ambientCoordinates Y) ∧
      toralOrbit d.rootSet (pointTransport φ (C.ambientCoordinates Y)) = c.val ∧
      stable H K y = stableToralClass C.pinH Y ∧
      ∀ z ∈ stable H K y, C.toralTargets z = stableToralClass C.pinS (C.ambientCoordinates Y) :=
  exists_row_parameter d π φ hr (h.adjusted.subsystem hr) h.star hy

end RealizesPointed

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- Reductive models of both groups supply a single finite unramified
quotient carrying a pointed realization of the ordinary context. -/
theorem HasPinnedDualGroups.exists_unramified [CharZero F] [CharZero K] [IsAlgClosure F K]
    (h : C.HasPinnedDualGroups) (M : IntegralModel ↥𝒪[F] F S) (N : IntegralModel ↥𝒪[F] F H)
    (hM : IsReductive M.group) (hN : IsReductive N.group) :
    ∃ (Δ : Type) (_ : Group Δ) (_ : Finite Δ) (_ : TopologicalSpace Δ) (_ : DiscreteTopology Δ)
      (α : Δ →* basedAutomorphisms (A).datum (A).base)
      (p : Langlands.Ngo.PointedDatum A α) (q : UnramifiedQuotient F Δ),
      RealizesPointed (C := C) p q φ := by
  let U := C.ambientPinned
  let V := C.endoscopicPinned
  let Δ : Type := ↥(JointImage U V φ)
  let : Finite Δ := finite_jointImage U V φ
  let : TopologicalSpace Δ := ⊥
  let : DiscreteTopology Δ := ⟨rfl⟩
  have hi := separableInertia_le_ker_jointAction C.ambientChamber C.endoscopicChamber M N hM hN φ
  let q : UnramifiedQuotient F Δ := jointQuotient U V φ hi
  let α₀ : Δ →* (A).datum.Aut := (MonoidHom.fst _ _).comp (JointImage U V φ).subtype
  let β : Δ →* (B).datum.Aut := (MonoidHom.snd _ _).comp (JointImage U V φ).subtype
  have ha (τ : Gal(SeparableClosure F/F)) :
      α₀ (q.proj τ) = C.pinS.galoisAction ((φ.symm.trans τ).trans φ) :=
    transportedAction_apply U φ τ
  have hb (τ : Gal(SeparableClosure F/F)) :
      β (q.proj τ) = C.pinH.galoisAction ((φ.symm.trans τ).trans φ) :=
    transportedAction_apply V φ τ
  let α := α₀.codRestrict (basedAutomorphisms (A).datum (A).base) (by
    intro x
    obtain ⟨τ, rfl⟩ := q.surj x
    rw [ha]
    exact C.split.1.1 _)
  have hs : SimultaneousStars (C := C) α β := by
    intro x
    obtain ⟨τ, rfl⟩ := q.surj x
    exact ⟨(φ.symm.trans τ).trans φ, Subtype.ext ((ha τ).trans (C.ambientChamber _)),
      (hb τ).trans (C.endoscopicChamber _)⟩
  obtain ⟨kpt, hk⟩ := C.exists_adjustedPoint
  obtain ⟨p, hp, hl⟩ := h.exists_pointed α β hs hk
  refine ⟨Δ, inferInstance, inferInstance, inferInstance, inferInstance, α, p, q, ?_, ha, ?_⟩
  · rw [hp]
    exact hk
  · intro τ
    rw [← hb]
    exact hl _

end Langlands.Endoscopy.LieTrace.OrdinaryContext
