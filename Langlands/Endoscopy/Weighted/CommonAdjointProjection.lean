import Langlands.Endoscopy.Weighted.CommonLeviFactor

/-! # Projecting the initial diagram to the adjoint twisted space -/

noncomputable section

namespace Langlands.Endoscopy.TwistedSpace

variable {G H X Y : Type*} [Group G] [Group H] (B : TwistedSpace G X) (D : TwistedSpace H Y)
  (f : G →* H) (x : X) (y : Y)

/-- Transport left coordinates through a group homomorphism. -/
def basedMap (u : X) : Y := D.left (f ((B.chart x).symm u)) y

theorem basedMap_translate (a : G) : B.basedMap D f x y (B.left a x) = D.left (f a) y := by
  change D.left (f ((B.chart x).symm (B.chart x a))) y = _
  rw [Equiv.symm_apply_apply]

theorem basedMap_base : B.basedMap D f x y x = y := by
  have h := B.basedMap_translate D f x y 1
  rwa [B.one_left, map_one, D.one_left] at h

theorem basedMap_left (a : G) (u : X) :
    B.basedMap D f x y (B.left a u) = D.left (f a) (B.basedMap D f x y u) := by
  obtain ⟨b, rfl⟩ := (B.left_bijective x).2 u
  rw [← B.mul_left, basedMap_translate, basedMap_translate, map_mul, D.mul_left]

theorem basedMap_right (h : ∀ a, f (B.ad x a) = D.ad y (f a)) (u : X) (a : G) :
    B.basedMap D f x y (B.right u a) = D.right (B.basedMap D f x y u) (f a) := by
  obtain ⟨b, rfl⟩ := (B.left_bijective x).2 u
  rw [B.commute, basedMap_left, B.right_eq_left_ad, basedMap_translate, h,
    basedMap_translate, D.commute, D.right_eq_left_ad]

theorem basedMap_unique (p : X → Y) (hl : ∀ a u, p (B.left a u) = D.left (f a) (p u))
    (hb : p x = y) : p = B.basedMap D f x y := by
  funext u
  obtain ⟨a, rfl⟩ := (B.left_bijective x).2 u
  rw [hl, hb, basedMap_translate]

theorem ad_map (p : X → Y) (hl : ∀ a u, p (B.left a u) = D.left (f a) (p u))
    (hr : ∀ u a, p (B.right u a) = D.right (p u) (f a)) (a : G) :
    f (B.ad x a) = D.ad (p x) (f a) := by
  apply (D.left_bijective (p x)).1
  change D.left (f (B.ad x a)) (p x) = D.left (D.ad (p x) (f a)) (p x)
  rw [← hl, ← B.right_eq_left_ad, hr, D.right_eq_left_ad]

end Langlands.Endoscopy.TwistedSpace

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

open CoveringLevi SimultaneousTransfer

namespace Refined
variable {D₀} (J : D₀.Refined) {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  (C₁ : J.toShift.shifted.PinnedChart T₀) (r₀ : C₁.RootConditions) (i : D₀.Twists)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

namespace FullTorus
variable {J C₁ i} (V : J.FullTorus C₁ i)
local notation "ξ" => B.left (B₀.parameter.E.exp (J.initial i))
  (B.conj (D₀.integral.y i)⁻¹ Q.point.twist.base)
local notation "ξₐ" => V.data.D.left (V.data.U.ad V.data.U.ν) V.data.U.e

/-- Agreement of adjoint actions at the initial pair. -/
def Compatible : Prop := ∀ a, V.data.ad (B.ad ξ a) = V.data.D.ad ξₐ (V.data.ad a)

/-- The induced map uses the actual twisted point as the origin of its chart. -/
def project (h : V.Compatible) : V.Projection where
  p := B.basedMap V.data.D V.data.ad ξ ξₐ
  left := B.basedMap_left V.data.D V.data.ad ξ ξₐ
  right := B.basedMap_right V.data.D V.data.ad ξ ξₐ h
  base := B.basedMap_base V.data.D V.data.ad ξ ξₐ

variable {V} (P₁ : V.Projection)

namespace Projection

theorem compatible (P₁ : V.Projection) : V.Compatible := by
  intro a
  exact (B.ad_map V.data.D V.data.ad ξ P₁.p P₁.left P₁.right a).trans
    (congrArg (fun u => V.data.D.ad u (V.data.ad a)) P₁.base)

theorem unique (P₂ : V.Projection) : P₁.p = P₂.p :=
  (B.basedMap_unique V.data.D V.data.ad ξ ξₐ P₁.p P₁.left P₁.base).trans
    (B.basedMap_unique V.data.D V.data.ad ξ ξₐ P₂.p P₂.left P₂.base).symm

/-- Read a rational adjoint automorphism in the pinning coordinates. -/
theorem action (x : P.L.X) (a : P.M) :
    V.data.ad (C.coordinates.f (P.L.P.ad x a)) = V.data.D.ad (P₁.point x)
      (V.data.ad (C.coordinates.f a)) :=
  (congrArg V.data.ad (P.L.P.ad_map B C.coordinates.f x C.coordinates.geometric
    C.coordinates.left C.coordinates.right a)).trans
      (B.ad_map V.data.D V.data.ad (C.coordinates.geometric x) P₁.p P₁.left P₁.right _)

end Projection
end FullTorus
end Refined
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
