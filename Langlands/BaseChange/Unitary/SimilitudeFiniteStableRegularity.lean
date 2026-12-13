import Langlands.BaseChange.Unitary.SimilitudeStableRegularityProof
import Langlands.GroupScheme.CentralIsogeny.BaseChange
import Langlands.GroupScheme.AffineWeilUnit

/-! # Stable invariance of regularity after passage to the completion -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 3000
set_option maxHeartbeats 600000

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.TraceFormula
open Langlands.Global Langlands.Global.AdelicGroupPoints
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

variable {k : Type} [Field k] [NumberField k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] {v : Langlands.Global.FinitePlace k}
  {i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}
local notation "Fv" => FiniteCompletion k v
local notation "Gv" => PlaceGroupPoints k G (Sum.inr v)
local notation "B" => Functor.obj (GroupScheme.baseChange (Spec.algebraMap k Fv)) G

/-- Regularity, with the same ellipticity requirement, is constant on each stable fibre. -/
theorem IsSimilitudeRegularAt.of_stablyConjugate {g x : Gv} {elliptic : Bool}
    (hg : IsSimilitudeRegularAt i v elliptic g) (hi : IsCentral i)
    (hx : SimilitudeStablyConjugate g x) : IsSimilitudeRegularAt i v elliptic x := by
  obtain ⟨e, he⟩ := hg
  obtain ⟨c, -, hc⟩ := hx
  let : IsAffine (B).X.left := by
    change IsAffine (Limits.pullback G.X.hom (Spec.algebraMap k Fv))
    infer_instance
  let d := affinePointsBaseChangeMulEquiv k Fv (AlgebraicClosure Fv) G
  refine ⟨e, similitudeStableRegularity Fv B _ elliptic _ _ ((hi.baseChange _).comp _) he
    ⟨d c, Subgroup.mem_top _, ?_⟩⟩
  unfold geometricPointMap
  change (d c)⁻¹ * (B).affinePointMap (CommAlgCat.ofHom (Algebra.ofId Fv (AlgebraicClosure Fv)))
      (affinePointsBaseChangeMulEquiv k Fv Fv G g) * d c =
    (B).affinePointMap (CommAlgCat.ofHom (Algebra.ofId Fv (AlgebraicClosure Fv)))
      (affinePointsBaseChangeMulEquiv k Fv Fv G x)
  rw [affinePointsBaseChangeMulEquiv_naturality, affinePointsBaseChangeMulEquiv_naturality]
  simpa only [map_mul, map_inv, MonoidHom.id_apply] using congrArg d hc

end Langlands.BaseChange.Unitary
