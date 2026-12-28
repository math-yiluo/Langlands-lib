import Langlands.Stabilization.Geometric.LocalSourceByHeight
import Langlands.Stabilization.Geometric.LocalSourceTranslation

/-! # Weighted evaluation at the projected height of a geometric argument -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.SourceCentre

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local Local.HeightChart Local.Weighted SourceHeight
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} (G : SourceCentre X)
  (H : SourceHeight M) (L : SourceLevi X M) (A : Submodule ℂ G.compactTests)
  (I : Dist M.tests →ₗ[ℂ] Dist X.tests)

/-- The additive group on a subspace of the central character test space. -/
local instance testGroup {G : SourceCentre X} (A : Submodule ℂ G.compactTests) :
    AddCommGroup A := Module.addCommMonoidToAddCommGroup ℂ

/-- A compact input on the ambient group, depending on the Levi height. -/
def projectedTest (y : HeightImage M.α) : A →ₗ[ℂ] X.tests.Q :=
  (G.sliceClass (leviHeight L.L y)).comp A.subtype

def projectedRow (y : HeightImage M.α) : Dist M.tests →ₗ[ℂ] Module.Dual ℂ A :=
  (G.projectedTest L A y).dualMap.comp I

/-- The weighted functional on the central character domain. Only the
restriction to geometric arguments is used. -/
def projected : Dist M.tests →ₗ[ℂ] Module.Dual ℂ A :=
  H.byHeight (A := A) (G.projectedRow L A I)

theorem projected_apply (f : A) {δ : Dist M.tests} (hd : δ ∈ sourceGeom M) :
    G.projected H L A I δ f =
      ∑ᶠ y, I (restrictHeight M y δ) (G.sliceClass (leviHeight L.L y) f.val) := by
  rw [projected, H.byHeight_apply (A := A) _ hd]
  exact (Module.Dual.eval ℂ A f).toAddMonoidHom.map_finsum
    (H.finite_rows (A := A) (G.projectedRow L A I) hd)

theorem projected_fibre (f : A) (c : H.Occupied) {δ : Dist M.tests}
    (hd : δ ∈ (H.centre c).distributions) :
    G.projected H L A I δ f = I δ (G.sliceClass (leviHeight L.L (H.height c.val)) f.val) := by
  rw [projected, H.byHeight_fibre (A := A) _ c hd]
  rfl

theorem projected_regular (E : H.Evaluations) (f : A) (p : Regular M.α) :
    G.projected H L A I (E.row p) f = I (E.row p) (G.inputAt L p f.val) := by
  erw [projected, H.byHeight_row (A := A) _ E p, G.inputAt_eq L H p]
  rfl

theorem projected_germs (E : H.Evaluations)
    (hg : ∀ y, E.Germs (A := A) L ((G.projectedTest L A y).dualMap.comp I)) :
    E.Germs (A := A) L (G.projected H L A I) :=
  H.byHeight_germs (A := A) (G.projectedRow L A I) E L hg

theorem projected_data (E : H.Evaluations) {C : SourceCentre M}
    (e : Inclusion G C L) (hi : e.Covariant E I) (f : A) :
    C.RegularData L.L.regular (fun p => G.projected H L A I (E.row p) f) := by
  have he : (fun p : Regular M.α => G.projected H L A I (E.row p) f) =
      fun p => I (E.row p) (G.inputAt L p f.val) :=
    funext (G.projected_regular H L A I E f)
  rw [he]
  exact e.regular_data E I hi f.val

variable {Z J : Type} (T : TranslatedUnipotent X Z J)

theorem zero_slice (f : G.zeroTests T) (y : HeightImage X.α) :
    f.val ∈ T.zeroSpace (G.sliceClass y) :=
  (Submodule.mem_iInf _).mp f.property y

theorem uns_slice (R : StableSource X) (f : G.unsZeroTests T R) (y : HeightImage X.α) :
    f.val ∈ T.unsZeroSpace (G.sliceClass y) R :=
  (Submodule.mem_iInf _).mp f.property y

theorem projected_unstable (R : StableSource X) (y : HeightImage M.α)
    (f : G.unsZeroTests T R) :
    G.projectedTest L (G.unsZeroTests T R) y f ∈ stableKernel X.tests (sourceRows X R) :=
  (G.uns_slice T R f (leviHeight L.L y)).2

theorem inputAt_unstable (R : StableSource X) (p : Regular M.α)
    (f : G.unsZeroTests T R) :
    G.inputAt L p f.val ∈ stableKernel X.tests (sourceRows X R) :=
  (G.uns_slice T R f ((twistedHeight X.α).height (L.L.chart.j p.val))).2

end Langlands.Stabilization.Geometric.SourceCentre
