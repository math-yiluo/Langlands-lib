import Langlands.Endoscopy.Weighted.PinnedSourceLevi
import Langlands.Endoscopy.Weighted.DiagramTorusExt
import Langlands.Endoscopy.Weighted.ShiftedPinnedLift
import Langlands.Endoscopy.Weighted.DiagramLieCoverTorus
import Langlands.GroupScheme.Rational.CentralTorusFixedness
import Langlands.GroupScheme.InnerAutomorphismHom

/-! # The ambient cocharacters of the lower Levi in a source frame -/
noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures DiagramUnramifiedCharts
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxHeartbeats 4800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe a b d e w u
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

namespace PinnedLevi.GeometricTarget
open Langlands.Geometry.Building TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedAlignment
attribute [local instance] affineSource affineTarget affineEndo affineFixed

variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  {W : GeometricTarget J C} {j : P.L.rows.regular} {hp : D.HasPinning}
  {row : W.Row j}
open Nonstandard GeometricLie DiagramOriginalDirection
local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
open DiagramGeometricClassProof DiagramRemovalProof

variable {n : ℕ} {X : Type u} {S : SurvivingClasses P j (fun _ : Fin n => X)}
  {y : Fin n} {A₁ : ExponentialPosition J L S y} {x : X}
variable {Q : DiagramJordan D (W.point (P.L.q j.val))}
  {B : W.JordanPinning j Q A₁.shift.m}

namespace SourcePlacement
open DiagramPinnedOriginProof DiagramWeylChange
attribute [local instance] DiagramOriginalDirection.affineEndo finiteEndo finiteAmbient

open DiagramOriginalPinning.OrbitCoordinates RealTorusSpace
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

variable (U₁ : SourcePlacement hp row A₁ B x) (hn : D.HasRootNorms)
  {p : DiagramOriginalPinning T} (Z : p.OrbitCoordinates A₁.shift.I.maps)
local notation "R₀" => U₁.place.frame
local notation "g₁" => A₁.shift.g
local notation "d₁" => Z.barredIso (R₀) A₁.shift.I.lattice

local notation "n₁" => A₁.shift.n
local notation "δ₁" => A₁.shift.D.inner
open CentralProjection

variable (R₁ : A₁.FullTransfer)
  (v₀ : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).obj A₁.P.D))
local notation "c₁" => A₁.shift.I.lattice
local notation "nK" => CategoryTheory.Functor.obj (𝔹) A₁.shift.n.group
local notation "iK" => CategoryTheory.Functor.map (𝔹) (A₁.low.hom ≫ A₁.L.l ≫ A₁.L.p)
local notation "fK" => CategoryTheory.Functor.map (𝔹) A₁.P.incl
local notation "pK" => CategoryTheory.Functor.map (𝔹) A₁.shift.n.pin.inclusion

/-- Remove the rotation from the upper splitting in the lower Levi,
then apply the transport in the source centralizer. -/
def adjust (R₂ : A₁.FullTransfer) (v : rationalPoints ((𝔹).obj A₁.P.D)) :
    rationalPoints ((𝔹).obj A₁.P.D) := v * rationalPoints.map (iK) R₂.chart.lowerConjugator⁻¹

theorem adjust_map : lowerMap A₁ (adjust R₁ v₀) =
    ((nK).innerIso R₁.chart.lowerConjugator).inv ≫ lowerMap A₁ v₀ := by
  have aux (c : rationalPoints ((𝔹).obj A₁.P.D)) : lowerMap A₁ c =
      (iK) ≫ (((𝔹).obj A₁.P.D).innerIso c).hom := by
    simp only [lowerMap, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  rw [aux, aux, adjust, rationalPoints.map_apply, innerIso_mul_hom, ← innerIso_inv_hom, ← Category.assoc (iK),
    ← innerIso_hom_comp, Category.assoc]

theorem adjust_central (z : (g₁).datum.Y) (hz : z ∈ centralLattice (g₁).datum) :
    CommGroupScheme.groupHom ((δ₁) z) ≫ (pK) ≫ lowerMap A₁ (adjust R₁ v₀) =
    CommGroupScheme.groupHom ((δ₁) z) ≫ (pK) ≫ lowerMap A₁ v₀ := by
  have h : (δ₁) z ∈ centralLattice (n₁).datum := by
    exact (A₁.shift.D.central ⟨z, hz⟩) ▸ (A₁.shift.D.center ⟨z, hz⟩).property
  have hc : IsCentral (CommGroupScheme.groupHom ((δ₁) z) ≫ (pK)) :=
    DiagramLieCoverTorus.isCentral_cocharacter (n₁).pin h
  rw [adjust_map, ← innerIso_inv_hom, ← Category.assoc, ← Category.assoc,
    hc.comp_innerIso_hom, Category.assoc]

theorem adjust_coroot (z : (g₁).datum.Y) (hz : z ∈ corootLattice (g₁).datum) :
    CommGroupScheme.groupHom ((δ₁) z) ≫ (pK) ≫ lowerMap A₁ (adjust R₁ v₀) ≫ (fK) =
    CommGroupScheme.groupHom (R₁.read.data.a.l ((c₁).g z)) ≫ (𝔹).map R₁.read.P.t ≫
      (((𝔹).obj G).innerIso (v₀ ≫ (fK).hom.hom)).hom := by
  have h : A₁.low.hom ≫ A₁.L.l ≫ A₁.L.p ≫ A₁.P.incl = (A₁.low.hom ≫ A₁.L.rM) ≫ m := by
    rw [A₁.L.inLevi, Category.assoc]
  rw [adjust_map, ← Category.assoc _ ((𝔹).map R₁.read.P.t),
    R₁.read.data.a.lower_lift z hz, ← h]
  simp only [lowerMap, Functor.mapIso_hom, Functor.map_comp, Category.assoc,
    innerIso_hom_comp (fK)]

/-- Test the actual ambient lift on the barred coroot lattice and the
lower pinned torus on central cocharacters, using the same transport. -/
structure FrameLift where
  v : rationalPoints ((𝔹).obj A₁.P.D)
  coroot : ∀ z ∈ corootLattice (g₁).datum,
    CommGroupScheme.groupHom (R₁.read.data.a.l ((c₁).g z)) ≫ (𝔹).map R₁.read.P.t ≫
      (((𝔹).obj G).innerIso (v ≫ (fK).hom.hom)).hom ≫ U₁.conjugator.hom =
    CommGroupScheme.groupHom (Z.e.coweightEquiv.symm ((c₁).g z)) ≫ p.pin.inclusion
  central : ∀ z ∈ centralLattice (g₁).datum,
    CommGroupScheme.groupHom ((δ₁) z) ≫ (pK) ≫ lowerMap A₁ v ≫ (fK) ≫ U₁.conjugator.hom =
    CommGroupScheme.groupHom (Z.e.coweightEquiv.symm ((c₁).g z)) ≫ p.pin.inclusion

private theorem frame_coord (z : (g₁).datum.Y) :
    CommGroupScheme.groupHom ((δ₁) z) ≫
      CommGroupScheme.groupHom ((lowerIso A₁).hom ≫ (d₁).hom) ≫
        (𝔹).map (U₁.inclusion hn) ≫ (fK) ≫ U₁.conjugator.hom =
    CommGroupScheme.groupHom (Z.e.coweightEquiv.symm ((c₁).g z)) ≫ p.pin.inclusion := by
  rw [U₁.square p hn, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ p.pin.inclusion) (congrArg CommGroupScheme.groupHom ?_)
  change ((δ₁) z ≫ (lowerIso A₁).hom ≫ (d₁).hom) ≫ U₁.torusMap p = _
  rw [← Category.assoc, lowerIso_coord, Category.assoc]
  exact Z.barredIso_coord (R₀) (c₁) z

private theorem cancel_over {k : Type} [Field k]
    {H N R : GroupScheme (Spec (CommRingCat.of k))} {f g : H ⟶ N}
    {u : N ⟶ R} (hu : Mono u.hom.hom) (h : f ≫ u = g ≫ u) : f = g := by
  apply Grp.hom_ext
  rw [← cancel_mono u.hom.hom, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, h]

/-- Recover the full torus comparison inside the centralizer from the
two lattice tests in the ambient group. -/
def FrameLift.leviTorus (H : U₁.FrameLift Z R₁) : U₁.LeviTorus hn Z where
  a := adjust R₁ H.v
  torus := by
    apply cancel_over (U₁.fixed p).mono_hom
    apply torus_ext_of_central_coroot (n₁).pin.isSplitTorus (g₁).datum (δ₁)
    · intro z hz
      simp only [Category.assoc]
      have h := congrArg (· ≫ (fK) ≫ U₁.conjugator.hom) (adjust_central R₁ H.v z hz)
      simp only [Category.assoc] at h
      exact h.trans ((H.central z hz).trans (U₁.frame_coord hn Z z).symm)
    · intro z hz
      simp only [Category.assoc]
      have h := congrArg (· ≫ U₁.conjugator.hom) (adjust_coroot R₁ H.v z hz)
      simp only [Category.assoc] at h
      exact h.trans ((H.coroot z hz).trans (U₁.frame_coord hn Z z).symm)

end SourcePlacement
end PinnedLevi.GeometricTarget
end Langlands.Endoscopy.Weighted.Unramified
