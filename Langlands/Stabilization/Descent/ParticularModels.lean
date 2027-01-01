import Langlands.Stabilization.Descent.ParticularBlocks

/-! # The common block L-group in a global inner family -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option maxRecDepth 3200
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.ParticularDual

open Langlands.Global GroupScheme GroupScheme.AlgebraicFundamentalGroup Langlands.Stabilization.Geometric Elliptic
open Endoscopy Endoscopy.Data Endoscopy.LocalDuality Endoscopy.Parameter Ngo
open Elliptic.DualModelConstruction

variable {F : Type} [Field F] [NumberField F]

attribute [local instance] affine finiteType

/-- Use the torus of the pinning and the derived cover of the component. -/
def choice (C : Component F) (d : GaloisPinningData F (AlgebraicClosure F) C.G)
    (h : IsMaximalTorus d.inclusion) : Choice F C.G :=
  ⟨d.torus, d.inclusion, h, C.der, C.sc, C.d, C.π, C.reductive, C.derived, C.cover⟩

/-- The exact global and local models needed before fixing the global setting. -/
def Models (H : GlobalKGroup F) (τ : GlobalQuasiSplitTwist H) (U : Coordinates F) : Prop :=
  Nonempty (DualModel F τ.star.G U.L) ∧
  ∀ v : Place F, Nonempty (DualModel (AtPlace F v) (τ.localTwist v).star.G
    (U.L.weilPullback (H.localization v).closure.res.toMonoidHom))

/-- The remaining triplet equations at every Weil projection. -/
def Coordinates.Normalizes (U : Coordinates F) : Prop :=
  ∀ {W : Type} [Group W] [TopologicalSpace W] (π : W →ₜ* Field.absoluteGaloisGroup F),
    let L := U.L.weilPullback π.toMonoidHom
    IsCocycle L 1 ∧
    (∀ x ∈ L.group, (U.t, (1 : W)) * x * (U.t, (1 : W))⁻¹ ∈ L.group) ∧
    (∀ x ∈ L.group, (U.t, (1 : W))⁻¹ * x * (U.t, (1 : W)) ∈ L.group)

/-- Construct the matrix inputs before selecting a triplet, with the specified
embedding of the pinned torus and the same Galois L-group at all places. -/
def ModelsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (H : GlobalKGroup F) (i : H.Index)
    (τ : GlobalQuasiSplitTwist H)
    (d : GaloisPinningData F (AlgebraicClosure F) (H.component i).G)
    (θ : (H.component i).G ≅ (H.component i).G) (B : Blocks d θ),
    B.coordinates.Normalizes ∧ Models H τ B.coordinates ∧
    ∃ (h : IsMaximalTorus d.inclusion) (M : DualModel F (H.component i).G B.coordinates.L),
      M.embed (choice (H.component i) d h) =
        (rep (pinningDatum d) B.φ).comp (dualSection (pinningDatum d)) ∧
      ∀ ν, IsDualRoot (choice (H.component i) d h) B.coordinates.L
        (M.embed (choice (H.component i) d h)) ν ↔ ν ∈ Set.range d.rootDatum.coroot

end Langlands.Stabilization.Descent.ParticularDual
