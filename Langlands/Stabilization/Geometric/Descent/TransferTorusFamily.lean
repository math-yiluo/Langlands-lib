import Langlands.Stabilization.Geometric.Descent.TransferHasse
import Langlands.Stabilization.TwistedElliptic.NaturalHasse

/-! # Extending a torus normalization to reductive groups -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Geometry.Building.Kottwitz
open Langlands.Endoscopy.LocalDuality (exists_factor_cocenterQuotient)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4500

namespace Langlands.Stabilization.Geometric.Descent.Transfer

open Elliptic TwistedElliptic TwistedElliptic.HasseCharacters

/-- Pointed Hasse pairings compatible with all maps of tori over one number field. -/
structure TorusFamily (F : Type) [Field F] [NumberField F] where
  atTorus : ∀ {T : CommGroupScheme (Spec (CommRingCat.of F))} (hT : IsTorus T.toGrp),
    HasseCharacters hT.isConnectedReductive_of_fieldSplitting
  natural : ∀ {T D : CommGroupScheme (Spec (CommRingCat.of F))}
    (hT : IsTorus T.toGrp) (hD : IsTorus D.toGrp) (p : T ⟶ D),
    (atTorus hT).Adjoint (atTorus hD) (CommGroupScheme.groupHom p)

namespace TorusFamily

variable {F : Type} [Field F] [NumberField F]
    {I G : GroupScheme (Spec (CommRingCat.of F))}
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (A : TorusFamily F) (hI : IsConnectedReductive I) (hG : IsConnectedReductive G)

theorem nonempty : Nonempty (TorusFamily F) :=
  ⟨⟨fun h => torus h, fun h k => torus_natural h k⟩⟩

/-- The arithmetic condition that fixes the sign on connecting maps. -/
def Normalized : Prop :=
  ∀ {R M D : CommGroupScheme (Spec (CommRingCat.of F))} {i : R ⟶ M} {p : M ⟶ D}
    (S : TorusSequence i p) [IsAffine D.toGrp.X.left],
    S.Adjoint (tate S.kernelTorus) (A.atTorus S.quotientTorus).equiv

/-- Pull back from a cocenter when the derived group is simply connected. -/
def onSC (s : HasSimplyConnectedDerivedGroup G) : HasseCharacters hG :=
  let c := (nonempty_cocenter F G hG).some
  ofCocenter hG c s (A.atTorus c.isTorus)

theorem toTorus (s : HasSimplyConnectedDerivedGroup G) (h : IsTorus T.toGrp) (q : G ⟶ T.toGrp) :
    (A.onSC hG s).Adjoint (A.atTorus h) q := by
  let c := (nonempty_cocenter F G hG).some
  have adj := adjoint_cocenter hG c s (A.atTorus c.isTorus)
  obtain ⟨_, _, hd, _⟩ := s
  obtain ⟨p, hp⟩ := exists_factor_cocenterQuotient F hG hd c.quotient
    (by simpa only [hd.2] using c.isQuotient) c.isTorus h q
  exact hp ▸ adj.comp (A.natural c.isTorus h p)

theorem onSC_map (s : HasSimplyConnectedDerivedGroup I) (t : HasSimplyConnectedDerivedGroup G)
    (i : I ⟶ G) : (A.onSC hI s).Adjoint (A.onSC hG t) i := by
  let c := (nonempty_cocenter F G hG).some
  exact (A.toTorus hI s c.isTorus (i ≫ c.quotient)).cancel_right
    (A.toTorus hG t c.isTorus c.quotient) (bijective_dual_cocenter hG c t).surjective

/-- Use the same family on every cocenter, then descend through a z-extension. -/
def extend : HasseCharacters hG :=
  let z := (zExtensionExistence F G hG).some
  ofZExtension z (A.onSC z.isZExtension.source_reductive z.isZExtension.derived_simplyConnected)

theorem extend_torus (h : IsTorus T.toGrp) :
    A.extend h.isConnectedReductive_of_fieldSplitting = A.atTorus h := by
  let z := (zExtensionExistence F T.toGrp h.isConnectedReductive_of_fieldSplitting).some
  exact (adjoint_zExtension z _).unique_target
    (A.toTorus z.isZExtension.source_reductive z.isZExtension.derived_simplyConnected h z.p)
    (bijective_hasse_zExtension z).surjective

theorem extend_map (i : I ⟶ G) : (A.extend hI).Adjoint (A.extend hG) i := by
  let z := (zExtensionExistence F I hI).some
  let t := (zExtensionExistence F G hG).some
  obtain ⟨w, r, u, hr, hu⟩ := zExtensionMorphismDomination F I G hI hG z t i
  have lift : ∀ {B : GroupScheme (Spec (CommRingCat.of F))} (hB : IsConnectedReductive B)
      (v : w.H ⟶ (zExtensionExistence F B hB).some.H),
      (A.onSC w.isZExtension.source_reductive w.isZExtension.derived_simplyConnected).Adjoint
        (A.extend hB) (v ≫ (zExtensionExistence F B hB).some.p) := by
    intro B hB v
    let e := (zExtensionExistence F B hB).some
    exact (A.onSC_map _ e.isZExtension.source_reductive _ e.isZExtension.derived_simplyConnected v).comp
      (adjoint_zExtension e _)
  have l := lift hI r
  have m := lift hG u
  change r ≫ (zExtensionExistence F I hI).some.p = w.p at hr
  change u ≫ (zExtensionExistence F G hG).some.p = w.p ≫ i at hu
  rw [hr] at l
  rw [hu] at m
  exact m.cancel_left l (bijective_hasse_zExtension w).surjective

/-- All requirements on the reductive pairings follow from the normalized torus family. -/
def hasse (h : A.Normalized) : HasseFamily F where
  pairing hG := (A.extend hG).equiv
  finite := finite_dualCentreSha
  neutral hG := (A.extend hG).neutral
  torus hG _ hD p := A.extend_map hG hD.isConnectedReductive_of_fieldSplitting p
  cover hG z := A.extend_map z.isZExtension.source_reductive hG z.p
  adjoint := by
    intro R M D i p S E
    change S.Adjoint _ (A.extend S.quotientTorus.isConnectedReductive_of_fieldSplitting).equiv
    rw [A.extend_torus S.quotientTorus]
    exact h S

end TorusFamily
end Langlands.Stabilization.Geometric.Descent.Transfer
