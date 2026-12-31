import Langlands.Endoscopy.Weighted.PinnedSourceEmbedding
import Langlands.Endoscopy.Weighted.DiagramFixedLevi

/-! # A fixed embedding of the lower Levi in the source frame -/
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

/-- The torus of the lower Levi in barred coordinates. -/
def lowerIso (A₁ : ExponentialPosition J L S y) :
    (𝕋).obj A₁.shift.n.pin.torus ≅ (𝕋).obj A₁.shift.g.pin.torus :=
  (DiagramUnramifiedSplittingProof.exists_iso_of_cocharacterEquiv
    (A := (𝕋).obj A₁.shift.n.pin.torus) (C := (𝕋).obj A₁.shift.g.pin.torus)
    A₁.shift.n.pin.isSplitTorus A₁.shift.g.pin.isSplitTorus A₁.shift.D.inner.symm).choose

theorem lowerIso_coord (z : (g₁).datum.Y) : (δ₁) z ≫ (lowerIso A₁).hom = z :=
  ((DiagramUnramifiedSplittingProof.exists_iso_of_cocharacterEquiv
    (A := (𝕋).obj (n₁).pin.torus) (C := (𝕋).obj (g₁).pin.torus)
    (n₁).pin.isSplitTorus (g₁).pin.isSplitTorus (δ₁).symm).choose_spec ((δ₁) z)).trans
    ((δ₁).symm_apply_apply z)

/-- Embed the actual lower Levi into the connected centralizer and conjugate there. -/
def lowerMap (A₁ : ExponentialPosition J L S y) (a : rationalPoints ((𝔹).obj A₁.P.D)) :
    (𝔹).obj A₁.shift.n.group ⟶ (𝔹).obj A₁.P.D :=
  ((𝔹).mapIso A₁.low).hom ≫ (𝔹).map (A₁.L.l ≫ A₁.L.p) ≫ (((𝔹).obj A₁.P.D).innerIso a).hom

private theorem mono_comp {k : Type} [Field k] {K H R : GroupScheme (Spec (CommRingCat.of k))}
    {i : K ⟶ H} {j : H ⟶ R}
    (hi : Mono i.hom.hom) (hj : Mono j.hom.hom) : Mono (i ≫ j).hom.hom := by
  rw [Grp.comp_hom_hom]
  infer_instance

private theorem mono_iso {k : Type} [Field k] {K H : GroupScheme (Spec (CommRingCat.of k))} (e : K ≅ H) :
    Mono e.hom.hom.hom := by
  have : IsIso e.hom.hom.hom := (inferInstance : IsIso ((Grp.forget _).mapIso e).hom)
  infer_instance

theorem lowerMap_mono (a : rationalPoints ((𝔹).obj A₁.P.D)) :
    Mono (lowerMap A₁ a).hom.hom := by
  have hD := A₁.C.isConnectedReductive
  have : Smooth A₁.P.D.X.hom := hD.smooth
  have hp' := FixedLeviCentralizerProof.isParabolicSubgroup_of_relative hD A₁.L.isParabolic
  have hc : IsClosedSubgroup (A₁.L.l ≫ A₁.L.p) :=
    A₁.L.isLevi.isClosedSubgroup.comp hp'.isClosedSubgroup
  exact mono_comp (mono_iso ((𝔹).mapIso A₁.low)) (mono_comp
    (IsClosedSubgroup.mono_overHom (IsClosedSubgroup.baseChange (algebraBaseMap F Ω) hc))
    (mono_iso (((𝔹).obj A₁.P.D).innerIso a)))

/-- Only the specified identification of tori must be realized by conjugation
in the actual connected centralizer. -/
structure LeviTorus where
  a : rationalPoints ((𝔹).obj A₁.P.D)
  torus : (𝔹).map (n₁).pin.inclusion ≫ lowerMap A₁ a =
    CommGroupScheme.groupHom ((lowerIso A₁).hom ≫ (d₁).hom) ≫ (𝔹).map (U₁.inclusion hn)

/-- Transport the lower Levi and its torus through the same frame conjugator. -/
def fixedLevi (H : U₁.LeviTorus hn Z) :
    Z.FixedLevi A₁.shift.I.lattice U₁.place.ν (n₁) (δ₁) where
  k := lowerMap A₁ H.a ≫ (𝔹).map A₁.P.incl ≫ U₁.conjugator.hom
  mono := mono_comp (lowerMap_mono H.a) (U₁.fixed p).mono_hom
  fixed := by rw [Category.assoc, ← U₁.action_hom p, (U₁.fixed p).comp_eq]
  j := ((lowerIso A₁).hom ≫ (d₁).hom) ≫ U₁.torusMap p
  square := by
    rw [← Category.assoc, H.torus, Category.assoc, U₁.square]
    exact (Category.assoc (CommGroupScheme.groupHom ((lowerIso A₁).hom ≫ (d₁).hom))
      (CommGroupScheme.groupHom (U₁.torusMap p)) p.pin.inclusion).symm
  coord := by
    intro z
    change (δ₁) z ≫ ((lowerIso A₁).hom ≫ (d₁).hom) ≫ U₁.torusMap p = _
    rw [Category.assoc, ← Category.assoc, lowerIso_coord]
    exact Z.barredIso_coord (R₀) A₁.shift.I.lattice z

/-- The resulting signed witnesses use the actual source torus values. -/
theorem signedLevi (H : U₁.LeviTorus hn Z) (h : p.Lift) (hs : DiagramTwistedSupportStatement)
    (hq : ∀ χ, Z.d χ = characterLattice.congr U₁.place.torus.reference.d χ)
    (i : A₁.M.datum.I) :
    A₁.shift.I.lattice.SignedRoot U₁.place.torus.values (A₁.shift.I.ambient i) := by
  apply (U₁.fixedLevi hn Z H).signed h hs _ _ (A₁.shift.D.index i) _ (A₁.shift.D.roots i)
  intro _ χ _
  rw [hq]
  exact U₁.place.value χ

end SourcePlacement
end PinnedLevi.GeometricTarget
end Langlands.Endoscopy.Weighted.Unramified
