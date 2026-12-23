import Langlands.Ngo.Counting.CompletedOrbitClass

/-! # Change of Galois field in the comparison of orbit classes -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open Endoscopy.TwistedConjugacy Endoscopy.LocalDuality Endoscopy.StableOrbit
open scoped _root_.CategoryTheory.MonObj
open GroupTheory

universe u v

set_option maxHeartbeats 1300000 in
/-- Coefficient transport on locally constant classes intertwines the orbit
comparison, without changing the second field or the twist quotient. -/
def OrbitClassChangeStatement : Prop :=
  ∀ (F K K' : Type u) [Field F] [Field K] [Field K'] [Algebra F K] [Algebra F K']
    (e : K ≃ₐ[F] K') (T : CommGroupScheme (Spec (.of F))),
    let i := affinePointMap T.toGrp (CommAlgCat.ofHom e.toAlgHom)
    ∃! r : TorusH1 F K T ≃* TorusH1 F K' T,
      (∀ (z : Cocycle Gal(K/F) (affinePoints T.toGrp (CommAlgCat.of F K)))
        (hz : IsLocallyConstant z.val),
        ∃ (z' : Cocycle Gal(K'/F) (affinePoints T.toGrp (CommAlgCat.of F K')))
          (hz' : IsLocallyConstant z'.val),
          (∀ σ, z'.val (e.autCongr σ) = i (z.val σ)) ∧ r (lcClass z hz) = lcClass z' hz') ∧
      ∀ (L : Type u) [Field L] [Algebra F L] (τ : Gal(L/F))
        (P : Type v) [CommGroup P] (s : P ≃* P) (φ : rationalPoints (baseChanged F L T.toGrp) →* P)
        (b : TorusH1 F K' T ≃* CommGroup.torsion (TwistCoinvariants s)),
        AgreesOnTransporters F K' L τ T s φ b →
        AgreesOnTransporters F K L τ T s φ (r.trans b)

end Langlands.Ngo.Counting
