import Langlands.Endoscopy.CoTempered.OrderedCoefficients
import Langlands.Endoscopy.CoTempered.IntertwiningAubertProof
import Langlands.Endoscopy.CoTempered.RationalAubertActionExact
import Langlands.Representation.Aubert.General.RationalFiniteLengthAdmissibleProof
import Langlands.Representation.Smooth.AdmissibleCountableDimensionProof

/-! # Transport of the Levi duality and its regular families -/

noncomputable section
open CategoryTheory Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.CoTempered
open Aubert.General Aubert.General.RationalPointFamily OrderedConnected
open SmoothRep.FiniteLengthGrothendieckGroup
universe g r

namespace OrderedCoefficients
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false

variable {F G : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Group G] [TopologicalSpace G]

private theorem rank (E : RationalRealization F G) (X : FinRep.{g,r} G) :
    Module.rank ℂ X.obj ≤ Cardinal.aleph0 := by
  have h := SmoothRep.pullbackFunctor_preservesFiniteLength E.equiv X.obj X.property
  have a : (E.rep X.obj).IsAdmissible :=
    rationalPointsFiniteLengthAdmissible F E.chart.G E.chart.reductive _ h
  exact admissibleCountableDimension (E.rep X.obj).representation a

private theorem move (E : RationalRealization F G) (X Y A B : FinRep.{g,r} G)
    (d : E.IsAubertDual Y.obj B.obj) :
    Y.obj.IsIrreducible ∧ B.obj.IsIrreducible ∧
      ∀ (_ : X ≅ Y) (_ : A ≅ B), E.IsAubertDual X.obj A.obj := by
  obtain ⟨i⟩ := E.iso_of_isAubertDual d
  obtain ⟨I, ⟨iy, τ, it, ct, hs⟩, _, _, eq⟩ := d
  have hy := (SmoothRep.isIrreducible_pullbackFunctor_obj_iff E.equiv Y.obj).mp iy
  refine ⟨hy, SmoothRep.isIrreducible_of_iso i (E.aubertFunctor_irreducible _ hy), ?_⟩
  intro f k
  let j := (SmoothRep.finiteLengthProperty.{g,max (g+1) r} G).ι
  let e := (SmoothRep.pullbackFunctor E.equiv).mapIso (j.mapIso f.symm)
  refine ⟨I, ⟨SmoothRep.isIrreducible_of_iso e iy, τ, it, ct,
    SmoothRep.IsSubquotient.of_iso_left e hs⟩, X.property, A.property, ?_⟩
  rw [ofRepresentation_eq_of_equiv X.property Y.property (SmoothRep.equivOfIso (j.mapIso f)),
    ofRepresentation_eq_of_equiv A.property B.property (SmoothRep.equivOfIso (j.mapIso k))]
  exact eq

private theorem proportional {X Y : FinRep.{g,r} G} (E : RationalRealization F G)
    (hi : Y.obj.IsIrreducible) (f k : X ≅ Y) :
    ∃ c : ℂ, f.hom = c • k.hom := by
  obtain ⟨c, hc, -⟩ := countableDimensionalSchur Y.obj.representation (rank E Y) hi
    (SmoothRep.hom (k.inv ≫ f.hom).hom)
  have e : k.inv ≫ f.hom = c • 𝟙 Y := by
    apply smoothHom_ext
    rw [smoothHom_smul, smoothHom_id, hc]
    rfl
  refine ⟨c, ?_⟩
  calc f.hom = k.hom ≫ k.inv ≫ f.hom := by simp
       _ = k.hom ≫ (c • 𝟙 Y) := by rw [e]
       _ = _ := by simp

private def scale {X Y : SmoothRep.{0,g,max (g+1) r} ℂ G}
    {ρ : ℂ → Representation ℂ G X} {σ : ℂ → Representation ℂ G Y}
    (T : RegularFamily ρ σ) (c : ℂ) : RegularFamily ρ σ where
  op s := c • T.op s
  intertwines := by
    filter_upwards [T.intertwines] with s h
    intro g x
    simp only [LinearMap.smul_apply, h, map_smul]
  regular x φ := by
    simp only [LinearMap.smul_apply, map_smul]
    exact (T.regular x φ).const_mul c

private theorem deform (E : RationalRealization F G) {X Y : FinRep.{g,r} G}
    {f k : X ⟶ Y} (t : Varies.{g,r} f.hom k.hom) (c : ℂ) :
    Nonempty (Deformation (c • f).hom k.hom) := by
  obtain ⟨ρ, σ, r0, s0, gen, T, U, ht, hu⟩ := t
  refine ⟨⟨ρ, σ, r0, s0, scale (X := X.obj) (Y := Y.obj) T c, U, ?_, hu, gen, rank E X⟩⟩
  change c • T.op 0 = _
  rw [ht, smoothHom_smul]

private theorem forget {X Y : SmoothRep.{0,g,max (g+1) r} ℂ G} {f k : X ⟶ Y}
    (T : Deformation f k) : Varies.{g,r} f k :=
  ⟨T.source, T.target, T.source_zero, T.target_zero, T.generic, T.first, T.second,
    T.first_zero, T.second_zero⟩

private theorem changeModels (E : RationalRealization F G)
    {L : Type g} [Group L] [TopologicalSpace L]
    {D : FinRep.{g,r} G ⥤ FinRep.{g,r} G} {DL : FinRep.{g,r} L ⥤ FinRep.{g,r} L}
    {I J : FinRep.{g,r} L ⥤ FinRep.{g,r} G} [J.Additive] [J.Linear ℂ]
    (N : I ⋙ D ≅ DL ⋙ J)
    {X Y τw τ : FinRep.{g,r} L} {W V Z : FinRep.{g,r} G}
    (b : W ≅ I.obj Y) (a : Z ≅ I.obj X) (m : V ≅ J.obj τ) (R : W ⟶ Z)
    (u₀ u : DL.obj X ≅ τw) (v₀ v : DL.obj Y ≅ τ)
    (E' : RationalRealization F L) (f' : τw ≅ τ) (hi : τ.obj.IsIrreducible)
    (k : V ⟶ J.obj τw)
    (t : Varies.{g,r} (dualMap D (inducedDualModelIso N b v ≪≫ m.symm)
        (inducedDualModelIso N a u) R).hom k.hom) :
    Nonempty (Deformation (dualMap D (inducedDualModelIso N b v₀ ≪≫ m.symm)
        (inducedDualModelIso N a u₀) R).hom k.hom) := by
  let j := (SmoothRep.finiteLengthProperty.{g,max (g+1) r} L).ι
  have hw := SmoothRep.isIrreducible_of_iso (j.mapIso f'.symm) hi
  have hv' := SmoothRep.isIrreducible_of_iso (j.mapIso v.symm) hi
  obtain ⟨c, hu⟩ := proportional E' hw u₀ u
  -- The source identification enters `dualMap` through its inverse.
  obtain ⟨d, hv⟩ := proportional E' hv' v₀.symm v.symm
  change v₀.inv = d • v.inv at hv
  have eq : dualMap D (inducedDualModelIso N b v₀ ≪≫ m.symm) (inducedDualModelIso N a u₀) R =
      (c * d) • dualMap D (inducedDualModelIso N b v ≪≫ m.symm)
        (inducedDualModelIso N a u) R := by
    simp only [dualMap, inducedDualModelIso, Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv,
      Functor.mapIso_hom, hu, hv, Functor.map_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [eq]
  exact deform E t (c * d)

set_option maxHeartbeats 4800000 in
private theorem regular (E : RationalRealization F G)
    [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {W V : FinRep.{g,r} G} (C : Models E W V)
    (h : RationalAubertOppositeInductionStatement.{g,r}) (R : W ⟶ W) (A : V ⟶ V) :
    C.Regular h R A ↔ R ≠ 0 ∧ A ≠ 0 ∧ ∃ S, Test C h R A S := by
  let L := C.P.realizeLevi C.e
  constructor
  · rintro ⟨hr, ha, S, ⟨T⟩⟩
    refine ⟨hr, ha, ⟨S.X, S.τw, S.Yt, S.a, S.f, S.f', L.aubertActionIso S.hx,
      L.aubertActionIso C.hy⟩, ?_⟩
    exact forget.{g,r} T
  · rintro ⟨hr, ha, S, t⟩
    obtain ⟨_, hi, hx⟩ := move L S.X C.Y S.τw C.τ C.hy
    have hd := hx S.f S.f'
    let P : C.Extensions := ⟨S.X, S.τw, hd, S.Yt, S.a, S.f, S.f', hi, rank L C.τ⟩
    refine ⟨hr, ha, P, ?_⟩
    let e := S.a ≪≫ (C.P.realizedInductionAction C.e).mapIso S.f ≪≫ C.b.symm
    exact changeModels.{g,r} E (C.P.realizedOppositeInductionIso C.e h) C.b S.a C.μ
      (R ≫ e.inv) (L.aubertActionIso hd) S.u (L.aubertActionIso C.hy) S.v L S.f' hi
      (A ≫ C.μ.hom ≫ (C.P.realizedOppositeInductionAction C.e).map S.f'.inv) t

end OrderedCoefficients

/-- Finite-length rank bounds, invariance of the signed Aubert relation, and the
regularity criterion with freely chosen identifications of the two Levi duals. -/
theorem orderedCoefficients : OrderedCoefficientsStatement.{g,r} := by
  intro F G _ _ _ _ _ _ E
  exact ⟨OrderedCoefficients.rank E, OrderedCoefficients.move E, OrderedCoefficients.regular E⟩

end Langlands.Endoscopy.CoTempered
