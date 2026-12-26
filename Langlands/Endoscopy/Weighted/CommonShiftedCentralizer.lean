import Langlands.Endoscopy.Weighted.CommonShiftedExpansion
import Langlands.Endoscopy.Weighted.DiagramRegularWeylProof

/-! # The twisted point centralized by the covering group -/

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

variable (i : D₀.Twists)

/-- In geometric coordinates the chosen torsion lift is exactly the specified
    twist of the semisimple part. -/
theorem geometric_torsion : C.coordinates.geometric (D₀.torsionPoint i).val =
    B.conj (D₀.integral.y i)⁻¹ Q.point.twist.base := by
  have h₀ : Q.point.twist.origin ∈ twistedCoset B (twistRationalMap F D.G).range
      Q.point.twist.origin := ⟨1, Subgroup.one_mem _, B.one_left _⟩
  obtain ⟨a, ha⟩ := (P.L.P.left_bijective M.origin).2 (D₀.torsionPoint i).val
  have he := (D₀.torsionPoint i).property
  rw [← ha, C.coordinates.incl, M.ambient] at he
  rw [← ha, C.coordinates.left, M.integral, ← Q.point.origin, coordinate]
  apply B₀.levi.faithful ⟨_, ⟨_, rfl⟩, rfl⟩
  · obtain ⟨_, ⟨u, _, rfl⟩, hu⟩ := D₀.integral.unit i
    exact ⟨_, ⟨u, rfl⟩, hu⟩
  · rw [B₀.levi.left _ _ h₀, B₀.levi.origin, ← B₀.levi.equiv_val,
      B₀.levi.equiv.apply_symm_apply]
    exact he

/-- The geometric image of the lower group lies in the centralizer of the
    actual twisted torsion part. -/
theorem leviMap_central (g : GeometricLie.Points (SeparableClosure F) D₀.lower.group) :
    D₀.lower.group.affinePointsTarget (D₀.leviMap i) (CommAlgCat.of F (SeparableClosure F)) g ∈
      B.centralizer (B.conj (D₀.integral.y i)⁻¹ Q.point.twist.base) := by
  let W₀ := D₀.model (D₀.z i)
  let y := D₀.t (D₀.z i).val
  let a := D₀.lower.group.affinePointsTarget (D₀.leviMap i)
    (CommAlgCat.of F (SeparableClosure F)) g
  have ha : a ∈ Q.point.twist.N.map (MulAut.conj y).toMonoidHom := by
    rw [← W₀.corrected_geometric A.right]
    refine ⟨g ≫ D₀.shift.face.incl.hom.hom, ?_⟩
    change (g ≫ D₀.shift.face.incl.hom.hom) ≫ (W₀.corrected A.right).hom.hom =
      g ≫ (D₀.shift.face.incl ≫ W₀.corrected A.right).hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom]
  obtain ⟨u, hu, he⟩ := ha
  have hc : u ∈ B.centralizer Q.point.twist.base := by
    obtain ⟨d, rfl⟩ := hu
    rw [B.mem_centralizer_iff_ad_eq]
    change (B.ad Q.point.twist.base).toMonoidHom _ = _
    rw [Q.point.twist.action, affinePointsTarget_apply, affinePointsTarget_apply,
      Category.assoc, ← Grp.comp_hom_hom, Q.point.twist.neutral.comp_eq]
  have h := DiagramRegularWeylProof.conj_mem_centralizer_conj B y⁻¹ hc
  rw [inv_inv] at h
  change y * u * y⁻¹ = a at he
  rw [he] at h
  exact h

namespace Refined
variable {D₀ i} (J : D₀.Refined)

/-- Geometric coordinate of the initial rational argument of the group factor. -/
theorem geometric_initial (i : D₀.Twists) : C.coordinates.geometric
    (P.L.P.left (B₀.levi.equiv (J.initialPoint i).val) (D₀.torsionPoint i).val) =
    B.left (B₀.parameter.E.exp (J.initial i)) (B.conj (D₀.integral.y i)⁻¹ Q.point.twist.base) := by
  rw [C.coordinates.left, coordinate, B₀.levi.equiv.symm_apply_apply, D₀.geometric_torsion i]
  exact congrArg (B.left · _) (J.initialPoint i).property

namespace InitialSplit
variable {J} (T : J.InitialSplit i)

theorem central (g : GeometricLie.Points (SeparableClosure F) D₀.upper.group) :
    J.fromCover i g ∈ B.centralizer (B.left T.shift (C.coordinates.geometric (D₀.torsionPoint i).val)) := by
  have hc : J.fromCover i g ∈ B.centralizer (B.conj (D₀.integral.y i)⁻¹ Q.point.twist.base) := by
    have he := D₀.leviMap_central i (J.toShift.shifted.coverMap g)
    change ((g ≫ J.toShift.shifted.D.f.hom.hom) ≫ (J.schemeInclusion i).hom.hom) ∈ _ at he
    rw [Category.assoc, ← Grp.comp_hom_hom] at he
    exact he
  rw [D₀.geometric_torsion i, DiagramRegularWeylProof.mem_centralizer_left,
    (B.mem_centralizer_iff_ad_eq _ _).mp hc, mul_assoc, (T.commute g).eq, inv_mul_cancel_left]

end InitialSplit

namespace TorusData
variable {J} {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  {C₁ : J.toShift.shifted.PinnedChart T₀} (V : J.TorusData C₁ i)

/-- Projection of the geometric twisted space into the coordinates of the
    pinning at the initial exponential. -/
structure Projection where
  ad : D.G.affinePoints (CommAlgCat.of F (SeparableClosure F)) →* V.matchData.J
  proj : ∀ g, ad (TorusAbelianization.projection (SeparableClosure F)
    (V.placement.choice V.sc) g) = V.matchData.ρ g
  p : X → V.matchData.Y
  left : ∀ a x, p (B.left a x) = V.matchData.D.left (ad a) (p x)
  right : ∀ x a, p (B.right x a) = V.matchData.D.right (p x) (ad a)
  base : p (B.left (B₀.parameter.E.exp (J.initial i))
    (B.conj (D₀.integral.y i)⁻¹ Q.point.twist.base)) =
      V.matchData.D.left (V.matchData.U.ad V.matchData.U.ν) V.matchData.U.e

namespace Projection
variable {V} (L₁ : V.Projection)

def point (x : P.L.X) := L₁.p (C.coordinates.geometric x)

theorem equivariant (a : P.M) (x : P.L.X) :
    L₁.point (P.L.P.left a x) = V.matchData.D.left (L₁.ad (V.subgroupAb.rat a)) (L₁.point x) := by
  rw [point, C.coordinates.left, L₁.left, coordinate]
  rfl

theorem initial :
    L₁.point (P.L.P.left (B₀.levi.equiv (J.initialPoint i).val) (D₀.torsionPoint i).val) =
      V.matchData.D.left (V.matchData.U.ad V.matchData.U.ν) V.matchData.U.e := by
  rw [point, J.geometric_initial]
  exact L₁.base

theorem central (r₀ : C₁.RootConditions) (T : J.InitialSplit i)
    (g : GeometricLie.Points (SeparableClosure F) D₀.upper.group) :
    V.matchData.ρ ((V.matchData.pinning r₀).i.incl g) ∈ V.matchData.D.centralizer
      (V.matchData.D.left (L₁.ad T.shift) (L₁.point (D₀.torsionPoint i).val)) := by
  have h := congrArg L₁.p (show B.conj (J.fromCover i g)
    (B.left T.shift (C.coordinates.geometric (D₀.torsionPoint i).val)) = _ from T.central g)
  rw [TwistedSpace.conj, L₁.right, L₁.left, L₁.left, map_inv] at h
  have he := (L₁.proj ((V.matchData.pinning r₀).i.incl g)).symm.trans
    (congrArg L₁.ad (V.covering r₀ g))
  rw [he]
  exact h

end Projection
end TorusData
end Refined
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
