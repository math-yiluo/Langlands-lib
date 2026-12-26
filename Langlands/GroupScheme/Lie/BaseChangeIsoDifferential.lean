import Langlands.GroupScheme.SplitExistence.LieMatrix
import Langlands.GroupScheme.Torus.GaloisNormUnit
import Langlands.GroupScheme.Lie.BaseChange
import Langlands.GroupScheme.Rational.CrossTorusLieTransport

/-! # The differential of an isomorphism after base change

For group schemes `G` and `S` over `k` and an isomorphism `φ : G_K ≅ S_K` of their base changes
to a `k`-algebra `K`, composing the differential `targetEquiv φ K` with the comparisons
`kernelBaseChangeLinearEquiv` gives a `K`-linear equivalence
`baseChangeIsoDifferential k K φ : Lie(G)(K) ≃ Lie(S)(K)`. If `ψ : G(K) ≃* S(K)` is the map of
points induced by `φ`, the differential intertwines the adjoint actions of `g` and of `ψ g`
(`baseChangeIsoDifferential_adjoint`). -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme.Lie

section BaseChange

variable (k K : Type u) [CommRing k] [CommRing K] [Algebra k K]
  {G S : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom S.X.hom]

local notation "G_K" => Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G
local notation "S_K" => Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) S

local instance baseChangeAffineG : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

local instance baseChangeAffineS : IsAffineHom (S_K).X.hom := by
  change IsAffineHom (pullback.snd S.X.hom (algebraBaseMap k K))
  infer_instance

/-- The differential `Lie(G)(K) ≃ Lie(S)(K)` of an isomorphism `φ : G_K ≅ S_K` of base changes,
read through the comparisons of the Lie algebras of the base changes with the original ones. -/
def baseChangeIsoDifferential (φ : G_K ≅ S_K) :
    Additive (lieKernel G K) ≃ₗ[K] Additive (lieKernel S K) :=
  ((kernelBaseChangeLinearEquiv k K G K).symm.trans (targetEquiv φ K)).trans
    (kernelBaseChangeLinearEquiv k K S K)

theorem baseChangeIsoDifferential_apply (φ : G_K ≅ S_K) (x : Additive (lieKernel G K)) :
    baseChangeIsoDifferential k K φ x =
      kernelBaseChangeLinearEquiv k K S K
        (targetMapLinear φ.hom K ((kernelBaseChangeLinearEquiv k K G K).symm x)) := rfl

/-- If `ψ` is the map of `K`-points induced by `φ`, the differential of `φ` carries the adjoint
action of `g` to the adjoint action of `ψ g`. -/
theorem baseChangeIsoDifferential_adjoint (φ : G_K ≅ S_K)
    (ψ : G.affinePoints (CommAlgCat.of k K) ≃* S.affinePoints (CommAlgCat.of k K))
    (hψ : ∀ x, affinePointsBaseChangeMulEquiv k K K S (ψ x) =
      affinePointsTarget _ φ.hom (CommAlgCat.of K K) (affinePointsBaseChangeMulEquiv k K K G x))
    (g : Lie.AffinePoints G K) (x : Additive (lieKernel G K)) :
    baseChangeIsoDifferential k K φ (adjoint G K g x) =
      adjoint S K (ψ g) (baseChangeIsoDifferential k K φ x) := by
  set g' := affinePointsBaseChangeMulEquiv k K K G g
  have hg : affineBaseChangeEquiv k K G K g' = g :=
    affineBaseChangeEquiv_affinePointsBaseChangeMulEquiv k K K G g
  have hψg : affineBaseChangeEquiv k K S K
      (affinePointsTarget _ φ.hom (CommAlgCat.of K K) g') = ψ g := by
    have h := congrArg (affineBaseChangeEquiv k K S K) (hψ g)
    rw [affineBaseChangeEquiv_affinePointsBaseChangeMulEquiv] at h
    exact h.symm
  have h1 : (kernelBaseChangeLinearEquiv k K G K).symm (adjoint G K g x) =
      adjoint G_K K g' ((kernelBaseChangeLinearEquiv k K G K).symm x) := by
    apply (kernelBaseChangeLinearEquiv k K G K).injective
    rw [LinearEquiv.apply_symm_apply, kernelBaseChangeLinearEquiv_adjoint, hg,
      LinearEquiv.apply_symm_apply]
  rw [baseChangeIsoDifferential_apply, baseChangeIsoDifferential_apply, h1,
    SplitExistence.targetMapLinear_adjoint, kernelBaseChangeLinearEquiv_adjoint, ← hψg]
  rfl

end BaseChange

end Langlands.GroupScheme.Lie
