import Langlands.Endoscopy.Weighted.ShiftedLeviMatching
import Langlands.Endoscopy.Weighted.CommonShiftedCentralizer

/-! # The adjoint point for the matched preimage Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted.Unramified
open Nonstandard CentralProjection RationalLie GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup affineSource affineTarget affineEndo affineFixed

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O} {M : DiagramLeviModel C}
  {j : P.L.rows.regular}  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {s c h b₀ g p n : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData s c h b₀ g} {U : DiagramReferenceCoordinates D L.D s.datum}
  {W : U.Comparison Q} {Y : DiagramUnramifiedCharts Q L U}
  {I : DiagramInnerData L p} {S : DiagramShiftData I n}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

variable {A : DiagramUnramifiedAlignment Y S} {r : Differential W}
  {gamma u₀ : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "Ω" => SeparableClosure F
set_option maxHeartbeats 2200000

namespace CommonTwists
variable {B₀ : IntegralMatching C M j A r gamma u₀} (D₀ : CommonTwists B₀)

open Principal TorusAbelianization LocalDuality GeometricIntegralForms LatticeExponential
open scoped GroupScheme.Lie.FieldLie
set_option maxRecDepth 4096
open GeometricLie StableOrbit LeviCoverIndexProof

namespace Refined
variable {D₀} (J : D₀.Refined) {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  (C₁ : J.toShift.shifted.PinnedChart T₀) (i : D₀.Twists)

/-- The exponential and torsion point give the same element as the class in the integral. -/
theorem source_eq (x : D₀.Classes) :
    P.L.P.left (B₀.levi.equiv (D₀.unipotent i x)) (D₀.torsionPoint i).val =
      D₀.family.classes.source ⟨i,x⟩ :=
  P.L.injective ((D₀.lift_unipotent i x).trans (D₀.family.classes.incl_source _).symm)

/-- The split exponential formula gives conjugacy of the actual geometric points
    by the transporter of the projected vector. -/
theorem InitialSplit.geometric {J : D₀.Refined} {i : D₀.Twists} (T : J.InitialSplit i)
    (x : D₀.Classes) :
    ∃ g : Transporter (GeometricLie.Points Ω D₀.upper.group) (extend Ω D₀.upper.group J.X₀),
      (extend Ω D₀.upper.group ((J.refinement i).pr ((J.refinement i).X x))).val =
        g.val • (extend Ω D₀.upper.group J.X₀).val ∧
      C.coordinates.geometric (D₀.family.classes.source ⟨i,x⟩) =
        B.conj (J.fromCover i g.val)⁻¹ (B.left (B₀.parameter.E.exp (J.initial i))
          (B.conj (D₀.integral.y i)⁻¹ Q.point.twist.base)) := by
  obtain ⟨g, hz, hg⟩ := T.point x
  refine ⟨g, hz, ?_⟩
  have ho := (B.mem_centralizer_iff_ad_eq _ _).mp (T.central g.val)
  rw [← source_eq, C.coordinates.left, coordinate, B₀.levi.equiv.symm_apply_apply,
    D₀.geometric_torsion i]
  rw [D₀.geometric_torsion i] at ho
  change B.left (pointExtend F Ω D.G (D₀.unipotent i x)) _ = _
  rw [hg, T.base, B.mul_left, B.mul_left]
  let o := B.left T.shift (B.conj (D₀.integral.y i)⁻¹ Q.point.twist.base)
  change B.left _ o = B.conj _ (B.left _ o)
  rw [TwistedSpace.conj, B.commute, B.commute, B.right_eq_left_ad, map_inv, ho, inv_inv]
  simp only [map_mul, map_inv, B.mul_left]

/-- A covering square in the full group, with a pinning on the preimage Levi. -/
structure FullTorus where
  G : GroupScheme (Spec (CommRingCat.of F))
  m : D.G ⟶ G
  closed : IsClosedSubgroup m
  placement : J.toShift.shifted.TorusPlacement (J.schemeInclusion i ≫ m)
  t : placement.T.toGrp ⟶ D.G
  ht : t ≫ m = placement.t
  cover : GroupScheme (Spec (CommRingCat.of F))
  derived : GroupScheme (Spec (CommRingCat.of F))
  δ : derived ⟶ G
  q : cover ⟶ derived
  sc : IsSimplyConnectedDerivedCover δ q
  f : D₀.upper.group ⟶ cover
  square : f ≫ q ≫ δ = J.toShift.shifted.D.f ≫ J.schemeInclusion i ≫ m
  data : C₁.LeviMatching placement sc ht

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace FullTorus
variable {J C₁ i} (V : J.FullTorus C₁ i) (r₀ : C₁.RootConditions)

abbrev pinning := V.data.pinning V.f V.square (j := J.schemeInclusion i) rfl V.closed r₀

theorem restriction : (V.pinning r₀).i.j.character (V.pinning r₀).Q (V.pinning r₀).Z.cycle =
    C₁.target.orbit.χ :=
  V.data.restriction V.f V.square (j := J.schemeInclusion i) rfl V.closed r₀

/-- Express agreement of characters on the original Levi, before passage to the refinement. -/
def Agrees : Prop := P.L.ω.comp B₀.levi.equiv.toMonoidHom =
    (V.data.e.omega V.data.c V.data.phase).comp (rationalPoints.map V.m)

theorem weight (hω : V.Agrees) : C₁.weight = P.L.ω.comp (J.intoLevi i) := by
  rw [V.data.weight V.f V.square]
  apply MonoidHom.ext
  intro y
  have he := DFunLike.congr_fun (show P.L.ω.comp B₀.levi.equiv.toMonoidHom = _ from hω)
    (B₀.levi.equiv.symm (J.intoLevi i y))
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    B₀.levi.equiv.apply_symm_apply, J.intoLevi_eq i] at he
  simp only [MonoidHom.comp_apply, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] at he ⊢
  exact he.symm

/-- Equivariant coordinates in the adjoint twisted space with a prescribed initial point. -/
structure Projection where
  p : X → V.data.Y
  left : ∀ a x, p (B.left a x) = V.data.D.left (V.data.ad a) (p x)
  right : ∀ x a, p (B.right x a) = V.data.D.right (p x) (V.data.ad a)
  base : p (B.left (B₀.parameter.E.exp (J.initial i))
    (B.conj (D₀.integral.y i)⁻¹ Q.point.twist.base)) =
      V.data.D.left (V.data.U.ad V.data.U.ν) V.data.U.e

namespace Projection
variable {V} (L₁ : V.Projection)

def point (x : P.L.X) := L₁.p (C.coordinates.geometric x)

theorem pinning_point (T : J.InitialSplit i) (x : D₀.Classes) :
    let E := V.pinning r₀
    ∃ g : Transporter (GeometricLie.Points Ω D₀.upper.group) (extend Ω D₀.upper.group J.X₀),
      (extend Ω D₀.upper.group ((J.refinement i).pr ((J.refinement i).X x))).val =
        g.val • (extend Ω D₀.upper.group J.X₀).val ∧
      L₁.point (D₀.family.classes.source ⟨i,x⟩) =
        E.B.left ((E.i.pinAt E.ct g).ad (E.i.pinAt E.ct g).ν) (E.i.pinAt E.ct g).e := by
  obtain ⟨g, hz, hg⟩ := T.geometric x
  refine ⟨g, hz, ?_⟩
  have hp : (V.pinning r₀).π ((V.pinning r₀).i.incl g.val) = V.data.ad (J.fromCover i g.val) :=
    V.data.projection V.f V.square (j := J.schemeInclusion i) rfl V.closed r₀ g.val
  rw [point, hg, OrbitEmbedding.pinAt_point, hp]
  change L₁.p _ = V.data.D.conj _ (V.data.D.left (V.data.U.ad V.data.U.ν) V.data.U.e)
  rw [← L₁.base]
  simp only [TwistedSpace.conj, L₁.right, L₁.left, map_inv]

end Projection
end FullTorus
end Refined
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
