import Langlands.Endoscopy.Weighted.DiagramBarredChamber
import Langlands.Endoscopy.Weighted.DiagramCoverTori
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCocharacters

/-! # Galois actions on the fixed torus and quotient of the diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme LocalDuality Nonstandard DiagramUnramifiedCoordinatesProof

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

section Star
variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- A Weyl correction to the pinned action recovers the ordinary action
on the cocharacters of the pinning torus. -/
theorem DiagramPinned.actualAction (m : DiagramPinned F K) (σ : K ≃ₐ[F] K) :
    ∃ w : m.datum.datum.weylGroup, ∀ y : m.datum.Y,
      (w.val * (pinningStar m.pin σ).val).coweightEquiv.symm y =
        cocharacterLattice.galoisRepresentation F K m.pin.torus σ y := by
  obtain ⟨w, hw⟩ := m.pin.exists_weyl_mul_galoisAction_eq_starAction σ
  refine ⟨w⁻¹, fun y => ?_⟩
  change (w.val⁻¹ * (m.pin.starAction σ).val).coweightEquiv.symm y = _
  rw [← hw, inv_mul_cancel_left, LinearEquiv.symm_apply_eq]
  exact ((cocharacterLattice.galoisRepresentation F K m.pin.torus).inv_self_apply σ y).symm

theorem DiagramPinned.comparedAction (m g : DiagramPinned F K)
    (E : DiagramStarComparison m.pin g.pin) (σ : K ≃ₐ[F] K) :
    ∃ u : g.datum.datum.weylGroup, ∀ y : g.datum.Y,
      E.e.coweightEquiv ((u.val * (pinningStar g.pin σ).val).coweightEquiv.symm y) =
        cocharacterLattice.galoisRepresentation F K m.pin.torus σ (E.e.coweightEquiv y) := by
  obtain ⟨w, hw⟩ := m.actualAction σ
  have hi : ∀ i : m.datum.I, ∃ j : g.datum.I,
      (∀ y, g.datum.datum.root' j (E.e.coweightEquiv.symm y) = m.datum.datum.root' i y) ∧
      E.e.coweightEquiv.symm (m.datum.datum.coroot i) = g.datum.datum.coroot j := by
    intro i
    refine ⟨E.e.indexEquiv i, E.e.root'_coweightEquiv i, ?_⟩
    erw [LinearEquiv.symm_apply_eq, RootPairing.Equiv.coweightEquiv_apply,
      RootPairing.Hom.coroot_coweightMap_apply, Equiv.symm_apply_apply]
    rfl
  obtain ⟨u, hu, he⟩ := DiagramParabolicDirection.extend_weyl
    (A := m.datum) (G := g.datum) E.e.coweightEquiv.symm hi w.property
  refine ⟨⟨u, hu⟩, fun y => ?_⟩
  have hs (z : g.datum.Y) : (pinningStar m.pin σ).val.coweightEquiv (E.e.coweightEquiv z) =
      E.e.coweightEquiv ((pinningStar g.pin σ).val.coweightEquiv z) :=
    congrArg (fun f => f.coweightEquiv z) (E.star σ)
  erw [← hw, LinearEquiv.eq_symm_apply]
  change (w.val * (pinningStar m.pin σ).val).coweightEquiv
      (E.e.coweightEquiv ((u * (pinningStar g.pin σ).val).coweightEquiv.symm y)) = _
  erw [DiagramActionsProof.cw_symm_mul]
  have he' (z : g.datum.Y) :
      w.val.coweightEquiv (E.e.coweightEquiv (u.coweightEquiv.symm z)) = E.e.coweightEquiv z := by
    erw [← LinearEquiv.eq_symm_apply]
    apply E.e.coweightEquiv.symm.injective
    erw [LinearEquiv.symm_apply_apply]
    exact (congrArg u.coweightEquiv.symm (E.e.coweightEquiv.symm_apply_apply z)).symm.trans
      (he (E.e.coweightEquiv z))
  change (pinningStar m.pin σ).val.coweightEquiv (w.val.coweightEquiv _) = _
  erw [he', hs, LinearEquiv.apply_symm_apply]

end Star

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {M N : BasedDatum.{0,0,0}}

local notation "Ω" => SeparableClosure F
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

namespace DiagramReferenceCoordinates
variable (C : DiagramReferenceCoordinates D M N) (Q : DiagramUnramified O ε)

def original : cocharacterLattice ((𝕋).obj Q.pair.S) ≃ₗ[ℤ] M.Y :=
  (LinearEquiv.ofBijective _ (push_bijective Q.pair.c)).trans C.source.symm

theorem projection_original (y : cocharacterLattice ((𝕋).obj Q.pair.S)) :
    C.projection (C.original Q y) = C.endoscopic Q (diagramPush ((𝔹).map Q.pair.π) y) := by
  change C.target.symm (diagramPush D.ξ (C.source (C.source.symm
    (diagramPush (CommGroupScheme.groupHom Q.pair.c.hom) y)))) = C.target.symm _
  rw [LinearEquiv.apply_symm_apply]
  apply congrArg C.target.symm
  have e := square_aux (𝟙 ((𝔹).obj Q.pair.S.toGrp)) ((𝔹).map Q.pair.π)
    ((𝔹).map Q.pair.π) (CommGroupScheme.groupHom Q.pair.c.hom) D.ξ
    (CommGroupScheme.groupHom Q.pair.d.hom) (CommGroupScheme.groupHom Q.pair.d.inv)
    (Category.id_comp _).symm Q.pair.compare (congrArg Additive.toMul Q.pair.d.inv_hom_id) y
  rw [Category.id_comp] at e
  exact e

theorem fixed_original (y : cocharacterLattice ((𝕋).obj Q.torus.W)) :
    C.fixed Q y = C.original Q (diagramPush ((𝔹).map Q.torus.w) y) :=
  congrArg C.source.symm (push_comp _ _ y)

/-- Ordinary Galois action on the torus of the rational diagram, in
the original reference coordinates. -/
def originalAction (σ : Ω ≃ₐ[F] Ω) : M.Y ≃ₗ[ℤ] M.Y :=
  (C.original Q).symm.trans ((LinearEquiv.ofBijective _
    ((cocharacterLattice.galoisRepresentation F Ω Q.pair.S).apply_bijective σ)).trans
      (C.original Q))

theorem originalAction_apply (σ : Ω ≃ₐ[F] Ω) (y : cocharacterLattice ((𝕋).obj Q.pair.S)) :
    C.originalAction Q σ (C.original Q y) =
      C.original Q (cocharacterLattice.galoisRepresentation F Ω Q.pair.S σ y) :=
  congrArg (fun z => C.original Q (cocharacterLattice.galoisRepresentation F Ω Q.pair.S σ z))
    ((C.original Q).symm_apply_apply y)

theorem originalAction_fixed (σ : Ω ≃ₐ[F] Ω) (y : cocharacterLattice ((𝕋).obj Q.torus.W)) :
    C.originalAction Q σ (C.fixed Q y) =
      C.fixed Q (cocharacterLattice.galoisRepresentation F Ω Q.torus.W σ y) := by
  rw [C.fixed_original, C.fixed_original, C.originalAction_apply]
  exact congrArg (C.original Q) (cocharacterLattice.galoisRepresentation_postcompose F Ω
    (Additive.ofMul Q.torus.w) σ y)

theorem originalAction_projection (σ : Ω ≃ₐ[F] Ω)
    (y : cocharacterLattice ((𝕋).obj Q.pair.S)) :
    C.projection (C.originalAction Q σ (C.original Q y)) =
      C.endoscopic Q (cocharacterLattice.galoisRepresentation F Ω Q.pair.B σ
        (diagramPush ((𝔹).map Q.pair.π) y)) := by
  rw [C.originalAction_apply, C.projection_original]
  exact congrArg (C.endoscopic Q) (cocharacterLattice.galoisRepresentation_postcompose F Ω
    (Additive.ofMul Q.pair.π) σ y).symm

end DiagramReferenceCoordinates
end Langlands.Endoscopy.Weighted
