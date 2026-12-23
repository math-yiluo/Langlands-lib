import Langlands.Stabilization.Singular.RelativeCentre

/-! # Detection of locally liftable fixed points at finite places -/

namespace Langlands.Stabilization.Singular

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Galois GaloisCohomology Endoscopy.LocalDuality NumberField IsDedekindDomain Multiplicative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Finite-place lifts give individual Galois lifts, and suffice for the global tests. -/
def FiniteDetectionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {I G : GroupScheme (Spec (CommRingCat.of F))}
    (hI : IsConnectedReductive I) (hG : IsConnectedReductive G) (i : I ⟶ G)
    (κ : fixedDual (relativeAction hI hG i)),
    (∀ v : HeightOneSpectrum (𝓞 F), κ ∈ liftableAt hI hG i
      (decompositionMonoidHom (v.adicCompletion F) ((PlaceEmbeddings.standard F).finite v))) →
    κ ∈ kottwitzGroup hI hG i ∧
    ∀ σ : Gal(AlgebraicClosure F/F),
      ∃ t : Multiplicative (fundamentalGroup F I (AlgebraicClosure F) hI) →* ℂˣ,
        project hI hG i t = κ.val ∧ ∀ x, t (ofAdd (centreAction hI σ x)) = t (ofAdd x)

end Langlands.Stabilization.Singular
