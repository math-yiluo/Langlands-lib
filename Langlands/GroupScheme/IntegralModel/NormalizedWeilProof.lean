import Langlands.GroupScheme.IntegralModel.NormalizedWeil
import Langlands.CommutativeAlgebra.NormalizedCover.Proof
import Langlands.GroupScheme.FixedWeilProof
import Langlands.GroupScheme.IntegralModel.FixedWeilBoundedProof
import Langlands.GroupScheme.IntegralModel.FiniteTypeNeronProof

/-! # The finite type Néron property of the normalized fixed Weil model -/

set_option autoImplicit false

universe u v

open AlgebraicGeometry CategoryTheory

namespace Langlands.GroupScheme.IntegralModel

open CommutativeAlgebra.NormalizedCover

/-- The normalized fixed Weil model on the geometric disc is terminal among smooth
finite type group models and realizes the kernel of the valuation quotient. -/
theorem normalizedNeron : NormalizedNeronStatement.{u, v} := by
  intro k _ _ C _ _ _ _ _ X _ _ _ W _ _ hW ρ τ G _ j hj T
  have : IsAffine T.X.left := by
    change IsAffine (Limits.pullback G.toGrp.X.hom
      (Spec.algebraMap (PowerSeries k) (LaurentSeries k)))
    infer_instance
  obtain ⟨_, _, _, hg, hfin, hfree, _⟩ := normalization (PowerSeries k) (LaurentSeries k) C
  have hcl := integralClosure_tensor hg
  have het := etale_normalization hg
  have hu : IsUnit (Nat.card W : PowerSeries k) := by
    simpa using hW.map (algebraMap k (PowerSeries k))
  obtain ⟨_, H, _, _, d, _, _, ha, hs, _⟩ :=
    FixedWeil.representation (action (LaurentSeries k) ρ) τ hu
  refine ⟨hg, H, ha, hs, d, ?_⟩
  let M := normalizedModel (LaurentSeries k) ρ τ j d hg hj
  obtain ⟨hb, hv⟩ := fixedWeilBounded k (algebra (PowerSeries k) (LaurentSeries k) C)
    X W hW (action (LaurentSeries k) ρ) τ T M d
  obtain ⟨hn, hi, _⟩ := finiteTypeNeronOfBounded k T M hs hb
  exact ⟨hn, hb, hi, hv⟩

end Langlands.GroupScheme.IntegralModel
