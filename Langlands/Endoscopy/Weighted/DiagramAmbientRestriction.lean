import Langlands.Endoscopy.Weighted.DiagramRationalDirection
import Langlands.GroupScheme.Reductive.AffinePinnedAtlasSolutionTorus
import Langlands.GroupScheme.Reductive.DominantMultipleCoefficients

/-! # Restriction of an ambient inner comparison to the centralizer Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison LocalDuality CentralProjection
open DiagramActionsProof DiagramCentersProof

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [Field F]

local notation "Ω" => SeparableClosure F
local notation "β" => algebraBaseMap F (SeparableClosure F)
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

namespace DiagramAmbientRestriction

section Restriction

variable {R M : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}

set_option maxHeartbeats 600000 in
/-- If the two directions are rational, every Galois discrepancy of the
ambient comparison belongs to the centralizer of the original direction. -/
theorem restrict (g : DiagramPinned F Ω) (ψ : (𝔹).obj R ≅ (𝔹).obj g.group)
    (hi : DiagramInnerComparison ψ)
    (x : cocharacterLattice T) (r : T.toGrp ⟶ R) (i : M ⟶ R)
    (hc : (Dynamic.centralizer (CommGroupScheme.groupHom x ≫ r)).IsRepresentedBy i)
    (y : g.datum.Y)
    (he : (CommGroupScheme.groupHom (cocharacterLattice.baseChange β T x) ≫ (𝔹).map r) ≫ ψ.hom =
      CommGroupScheme.groupHom y ≫ g.pin.toSplitPinning.inclusion)
    (hy : ∀ σ : Ω ≃ₐ[F] Ω, cocharacterLattice.galoisRepresentation F Ω g.pin.torus σ y = y) :
    (Dynamic.centralizer (CommGroupScheme.groupHom y ≫ g.pin.toSplitPinning.inclusion)).IsRepresentedBy
        ((𝔹).map i ≫ ψ.hom) ∧
      DiagramAmbientComparisons.Inner ((𝔹).map i ≫ ψ.hom) := by
  let c := CommGroupScheme.groupHom (cocharacterLattice.baseChange β T x) ≫ (𝔹).map r
  have h := Dynamic.isRepresentedBy_centralizer_baseChange β _ hc
  rw [Dynamic.baseChangeCocharacter_comp, ← cocharacterLattice.groupHom_baseChange_dynamic] at h
  change (Dynamic.centralizer c).IsRepresentedBy ((𝔹).map i) at h
  constructor
  · rw [← he]
    refine ⟨?_, (Dynamic.range_eq_centralizer_comp_iso_iff _ c ψ).mpr h.2⟩
    have := h.1
    rw [Grp.comp_hom_hom]
    infer_instance
  intro σ
  obtain ⟨u, hu⟩ := hi σ
  let a := galoisBaseMap F Ω σ
  have ha := galoisBaseMap_over F Ω σ
  have hhom := congrArg Iso.hom hu
  rw [Descent.pullIso_hom, Iso.trans_hom] at hhom
  have hu' : c ≫ (((𝔹).obj R).innerIso u).hom = c := by
    have hh := DiagramRationalDirection.transport σ c ψ.hom
    have ht : transportCocharacter β a ha R c = c := by
      unfold c
      have hx : transportCocharacter β a ha T.toGrp
          (CommGroupScheme.groupHom (cocharacterLattice.baseChange β T x)) =
          CommGroupScheme.groupHom (cocharacterLattice.baseChange β T x) :=
        congrArg CommGroupScheme.groupHom
          (cocharacterLattice.galoisRepresentation_baseChange F Ω T σ x)
      rw [transportCocharacter_naturality, hx]
    dsimp only at hh
    change c ≫ ψ.hom = _ at he
    rw [ht, hhom, ← Category.assoc, he, ← DiagramForwardShiftRestrictionProof.transport_inclusion,
      hy, ← he] at hh
    exact (cancel_mono ψ.hom).mp hh.symm
  have hm := DominantMultiple.mem_centralizer_of_comp_innerIso c u hu'
  rw [← h.2] at hm
  obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.mp hm
  refine ⟨z, ?_⟩
  rw [Descent.pullHom_comp a ha ha ha, Descent.pullHom_map, hhom,
    ← Category.assoc, ← hz, ← GroupScheme.innerIso_hom_comp, Category.assoc]

end Restriction
end DiagramAmbientRestriction

universe v

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {m a h b g w : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData m a h b g} {U : DiagramReferenceCoordinates D L.D m.datum}

/-- The comparison on the full ambient connected centralizer `R`. The
original connected Levi centralizer is cut out in `R` by the rational
cocharacter `x` of the fixed torus. -/
structure DiagramAmbientRestriction (Q : DiagramUnramified O ε)
    (L : DiagramLieData m a h b g) (U : DiagramReferenceCoordinates D L.D m.datum) where
  x : cocharacterLattice Q.torus.W
  dominant : ∀ i ∈ L.D.simple, 0 ≤ L.D.datum.root' i
    (U.fixed Q (cocharacterLattice.baseChange β Q.torus.W x))
  central : IsCentral (CommGroupScheme.groupHom x ≫ Q.torus.w ≫ Q.pair.π ≫ Q.pair.b ≫ Q.pair.k)
  charts : DiagramUnramifiedCharts Q L U
  left : (𝔹).obj m.group ≅ (𝔹).obj Q.pair.E
  innerLeft : DiagramInnerComparison left
  source : m.pin.toSplitPinning.inclusion ≫ left.hom = charts.source
  R : GroupScheme (Spec (CommRingCat.of F))
  i : Q.point.twist.D ⟶ R
  original : (Dynamic.centralizer (CommGroupScheme.groupHom x ≫ Q.torus.a ≫ i)).IsRepresentedBy i
  right : (𝔹).obj R ≅ (𝔹).obj g.group
  innerRight : DiagramInnerComparison right
  target : charts.target ≫ (𝔹).map i ≫ right.hom = g.pin.toSplitPinning.inclusion

namespace DiagramAmbientRestriction

variable (A : DiagramAmbientRestriction Q L U)

/-- Coordinate of the original direction in the ambient pinned torus. -/
def y : g.datum.Y := cocharacterLattice.baseChange β Q.torus.W A.x ≫ A.charts.second.inv

theorem coordinate : U.fixed Q (cocharacterLattice.baseChange β Q.torus.W A.x) = L.C.g A.y := by
  refine Eq.trans ?_ (A.charts.second_eq A.y)
  rw [y, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem transport_direction :
    (CommGroupScheme.groupHom (cocharacterLattice.baseChange β Q.torus.W A.x) ≫
      (𝔹).map (Q.torus.a ≫ A.i)) ≫ A.right.hom =
    CommGroupScheme.groupHom A.y ≫ g.pin.toSplitPinning.inclusion := by
  rw [← A.target, DiagramUnramifiedCharts.target]
  have e : CommGroupScheme.groupHom A.y ≫ CommGroupScheme.groupHom A.charts.second.hom =
      CommGroupScheme.groupHom (cocharacterLattice.baseChange β Q.torus.W A.x) := by
    change CommGroupScheme.groupHom (A.y ≫ A.charts.second.hom) = _
    rw [y, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc (CommGroupScheme.groupHom A.y)]
  exact congrArg (fun f => f ≫ (𝔹).map Q.torus.a ≫ (𝔹).map A.i ≫ A.right.hom) e.symm

theorem projection (P : U.Comparison Q) (hp : U.projection = L.T.π) :
    L.T.π (L.C.g A.y) ∈ centralLattice m.datum ∧
      ∀ σ : Ω ≃ₐ[F] Ω, (pinningStar m.pin σ).val.coweightEquiv.symm (L.T.π (L.C.g A.y)) =
        L.T.π (L.C.g A.y) := by
  let u : cocharacterLattice Q.pair.B := A.x ≫ Additive.ofMul (Q.torus.w ≫ Q.pair.π)
  have hk : Mono Q.pair.k.hom.hom := by
    obtain ⟨-, R, c, j, hc, hj, he⟩ := Q.pair.neutral
    have : Mono j.hom.hom := Over.mono_of_mono_left _
    have : Mono c.hom.hom := hc.1
    rw [← he, Grp.comp_hom_hom]
    infer_instance
  have hc : IsCentral (CommGroupScheme.groupHom u ≫ Q.pair.b) := by
    apply IsCentral.of_comp hk
    change IsCentral (((CommGroupScheme.groupHom A.x ≫ Q.torus.w ≫ Q.pair.π) ≫ Q.pair.b) ≫ Q.pair.k)
    simp only [Category.assoc]
    exact A.central
  have eq : L.T.π (L.C.g A.y) ≫ A.charts.first.hom = cocharacterLattice.baseChange β Q.pair.B u := by
    apply P.bijective.1
    rw [A.charts.first_eq, ← hp, ← A.coordinate, P.square]
    unfold u
    rw [cocharacterLattice.baseChange_comp]
    rfl
  apply DiagramRationalDirection.of_inner m _ u Q.pair.b A.left A.innerLeft hc
  rw [Category.assoc, A.source, ← eq, DiagramUnramifiedCharts.source, ← Category.assoc]
  rfl

/-- The original direction itself is fixed in the ambient torus, before
removing the central part to lift it to the cover. -/
theorem fixed (P : U.Comparison Q) (hp : U.projection = L.T.π)
    (q : DiagramParabolicLift L w) (hg : g.RationalChamber) (σ : Ω ≃ₐ[F] Ω) :
    cocharacterLattice.galoisRepresentation F Ω g.pin.torus σ A.y = A.y := by
  obtain ⟨cy, hy⟩ := A.projection P hp
  have hd (j) (hj : j ∈ g.datum.simple) : 0 ≤ g.datum.datum.root' j A.y := by
    obtain ⟨α, hα, ha⟩ := q.positive j hj
    rw [ha, LinearMap.comp_apply, ← A.coordinate]
    exact DiagramParabolicDirection.nonneg (P := L.D)
      (f := L.D.datum.toLinearMap.flip (U.fixed Q (cocharacterLattice.baseChange β Q.torus.W A.x)))
      A.dominant hα
  obtain ⟨t⟩ := L.transport σ⁻¹
  have he := t.quotient (L.C.g A.y)
  rw [t.fixed, cw_symm_mul t.w'.val, hy, weyl_central (Q := m.datum) t.w'.property cy] at he
  have hi := (diagramTorus.{0} L.T.θ L.T.n L.T.π L.T.quotient).1
  have hf := L.C.inj_g (hi (g_fixed L.C _) (g_fixed L.C _) he)
  have hv := (DiagramParabolicDirection.correction (P := g.datum) hd
    (pinningStar g.pin σ⁻¹) t.wG hf).1
  rw [← hg] at hv
  change cocharacterLattice.galoisRepresentation F Ω g.pin.torus (σ⁻¹)⁻¹ A.y = A.y at hv
  rwa [inv_inv] at hv

/-- Restrict the geometric isomorphism. Its Galois discrepancies act
through the original connected Levi centralizer. -/
def comparison (P : U.Comparison Q) (hp : U.projection = L.T.π)
    (q : DiagramParabolicLift L w) (hg : g.RationalChamber) :
    DiagramAmbientComparisons Q L U A.y where
  charts := A.charts
  left := A.left
  innerLeft := A.innerLeft
  source := A.source
  j := (𝔹).map A.i ≫ A.right.hom
  centralizer := (restrict g A.right A.innerRight A.x (Q.torus.a ≫ A.i) A.i A.original
    A.y A.transport_direction (A.fixed P hp q hg)).1
  inner := (restrict g A.right A.innerRight A.x (Q.torus.a ≫ A.i) A.i A.original
    A.y A.transport_direction (A.fixed P hp q hg)).2
  target := A.target

def direction (P : U.Comparison Q) (hp : U.projection = L.T.π)
    (q : DiagramParabolicLift L w) (hg : g.RationalChamber) :
    DiagramRationalDirection Q L U where
  x := A.x
  y := A.y
  original := A.coordinate
  dominant := by rw [← A.coordinate]; exact A.dominant
  central := A.central
  ambient := A.comparison P hp q hg

end DiagramAmbientRestriction
end Langlands.Endoscopy.Weighted
