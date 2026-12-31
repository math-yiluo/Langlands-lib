import Langlands.Endoscopy.Weighted.DiagramOrbitCoordinates
import Langlands.Endoscopy.Weighted.DiagramUnramifiedCoordinatesProof
import Langlands.Endoscopy.Weighted.DiagramUnramifiedSplittingProof

/-! # The quotient torus forced by the original twisted root datum -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel Classical
namespace Langlands.Endoscopy.Weighted
open GroupScheme GaloisPointComparison Nonstandard RealTorusSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option maxRecDepth 3800
attribute [local instance] twistedLeviTopology

namespace DiagramOriginalPinning
open DiagramOriginalDirection
attribute [local instance] affineEndo finiteEndo finiteAmbient DiagramOriginalDirection.affineH
  DiagramOriginalDirection.finiteH

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {m : D.G ⟶ G} {T : TwistedLeviModel B U m} {E : DiagramOriginalPinning T}
  {R L A N H J : BasedDatum.{0,0,0}} {M : DiagramPinned F (SeparableClosure F)}
  {Z : DiagramTorusMaps R M.datum L A N} {P : DiagramRootTable Z}
open DiagramUnramifiedCoordinatesProof DiagramUnramifiedSplittingProof CharZeroLocalField

/-- An identification of the original root data intertwining their twists. -/
structure TwistEquiv (E : DiagramOriginalPinning T) (Z : DiagramTorusMaps R M.datum L A N) where
  e : RootPairing.Equiv R.datum E.datum.datum
  twist : ∀ y, e.coweightEquiv.symm (diagramTwist (D := R) Z.θ y) =
    diagramTwist (D := E.datum) E.θ (e.coweightEquiv.symm y)

namespace TwistEquiv
variable (V : E.TwistEquiv (M := M) Z) (ht : DiagramTorsion (residueChar F) D.θ)
local notation "Ω" => SeparableClosure F
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

def source : R.Y ≃ₗ[ℤ] cocharacterLattice ((𝕋).obj D.T) :=
  V.e.coweightEquiv.symm.trans E.coord

theorem action (y : R.Y) : V.source (diagramTwist (D := R) Z.θ y) =
    diagramPush ((𝔹).map D.α.asIso.hom) (V.source y) := by
  rw [source, LinearEquiv.trans_apply, V.twist, E.coord_action, LinearEquiv.trans_apply]

private theorem descend {X Y W : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup W]
    (f : X →ₗ[ℤ] Y) (g : X →ₗ[ℤ] W) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ x, f x = 0 ↔ g x = 0) : ∃ e : Y ≃ₗ[ℤ] W, ∀ x, e (f x) = g x := by
  have hk : LinearMap.ker f ≤ LinearMap.ker g := fun x hx => (h x).mp hx
  let d := f.liftOfSurjective hf ⟨g, hk⟩
  have hd : ∀ x, d (f x) = g x := fun _ => LinearMap.equivOfSurjective_apply hf hk
  have hi : Function.Injective d := by
    apply (injective_iff_map_eq_zero d).mpr
    intro y hy
    obtain ⟨x, rfl⟩ := hf y
    exact (h x).mpr ((hd x).symm.trans hy)
  have hs : Function.Surjective d := by
    intro w
    obtain ⟨x, rfl⟩ := hg w
    exact ⟨_, hd x⟩
  exact ⟨LinearEquiv.ofBijective d ⟨hi, hs⟩, hd⟩

include ht in
/-- Both quotient maps have the same saturated kernel in the original lattice. -/
theorem exists_quotientIso : ∃ d : (𝕋).obj M.pin.torus ≅ (𝕋).obj D.U,
    ∀ y, Z.π y ≫ d.hom = diagramPush D.ξ (V.source y) := by
  obtain ⟨n, hn, -, hθ⟩ := ht
  have : Mono D.t.hom.hom := IsClosedSubgroup.mono_overHom D.maxT.2.1
  have hα : D.α ^ n = 1 := pow_eq_one_of_restrict D.t D.restrict hθ
  obtain ⟨hs, -, hk⟩ := diagramGeometricQuotient (K := Ω) D.maxT.1 D.maxU.1 D.α n hn hα D.ξ
    D.quotient
  have hQ := quotient_of V.source (LinearEquiv.refl ℤ _) (diagramTwist (D := R) Z.θ) _
    V.action D.ξ hs hk
  obtain ⟨e, he⟩ := descend Z.π.toIntLinearMap ((diagramPush D.ξ).comp V.source.toLinearMap)
    Z.quotient.onto hQ.1 (fun x => (Z.quotient.kernel x).trans (hQ.2 x).symm)
  obtain ⟨d, hd⟩ := exists_iso_of_cocharacterEquiv
    (A := (𝕋).obj M.pin.torus) (C := (𝕋).obj D.U) M.pin.isSplitTorus
    (GaloisPinningData.isSplitTorus_separableClosure D.U D.maxU.1) e
  exact ⟨d, fun y => (hd _).trans (he y)⟩

def quotientIso : (𝕋).obj M.pin.torus ≅ (𝕋).obj D.U := (V.exists_quotientIso ht).choose

theorem projection (y : R.Y) : Z.π y ≫ (V.quotientIso ht).hom = diagramPush D.ξ (V.source y) :=
  (V.exists_quotientIso ht).choose_spec y

private theorem cancel_period {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module ℤ Y] [Module.IsTorsionFree ℤ Y] (a b : X ≃+ Y) {n : ℕ}
    (hn : 0 < n) (x : X) (h : a (n • x) = b (n • x)) : a x = b x := by
  rw [map_nsmul, map_nsmul] at h
  apply sub_eq_zero.mp
  apply (smul_eq_zero_iff_right (show (n : ℤ) ≠ 0 by exact_mod_cast hn.ne')).mp
  rw [Nat.cast_smul_eq_nsmul, smul_sub, h, sub_self]

/-- Agreement on the barred torus suffices to recognize the entire quotient. -/
theorem quotientIso_eq_iff (C : DiagramAmbient P H J) (d : (𝕋).obj M.pin.torus ≅ (𝕋).obj D.U) :
    V.quotientIso ht = d ↔ ∀ y, Z.π (C.g y) ≫ d.hom = diagramPush D.ξ (V.source (C.g y)) := by
  constructor
  · rintro rfl y
    exact V.projection ht _
  intro hd
  apply Iso.ext
  apply M.pin.isSplitTorus.hom_ext_of_cocharacters_over_field
  intro y
  obtain ⟨x, hx, he⟩ := (diagramTorus.{0} Z.θ Z.n Z.π Z.quotient).2.1 y
  obtain ⟨z, rfl⟩ := (C.fixed x).mpr hx
  have hh : cocharacterLattice.congr (V.quotientIso ht) (Z.π (C.g z)) =
      cocharacterLattice.congr d (Z.π (C.g z)) := (V.projection ht _).trans (hd z).symm
  rw [he] at hh
  have : Module.IsTorsionFree ℤ (cocharacterLattice ((𝕋).obj D.U)) :=
    (GaloisPinningData.isSplitTorus_separableClosure D.U D.maxU.1).torsionFree_cocharacterLattice
  exact cancel_period (cocharacterLattice.congr (V.quotientIso ht)) (cocharacterLattice.congr d)
    Z.quotient.positive y hh

/-- The quotient pairing in orbit coordinates follows by duality. -/
def coordinates : E.OrbitCoordinates Z where
  e := V.e
  twist := V.twist
  d := characterLattice.congr (V.quotientIso ht)
  projection χ y := by
    change latticePairing _ _ (diagramPush D.ξ (V.source y)) = _
    rw [← V.projection ht]
    refine (latticePairing_congr (V.quotientIso ht) χ (Z.π y)).trans ?_
    change _ = M.pin.rootDatum.toLinearMap χ (Z.π y)
    rw [M.pin.isRootDatum.1]

end TwistEquiv
end DiagramOriginalPinning
end Langlands.Endoscopy.Weighted
