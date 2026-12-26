import Langlands.Ngo.Hitchin.IntegralBoundary

/-! # The integral boundary from tame evaluation and central sections -/

noncomputable section
universe u w t r z
open CategoryTheory AlgebraicGeometry Multiplicative Representation
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.GroupScheme Langlands.GroupScheme.IdentityComponent Langlands.GroupScheme.Loop
open Langlands.LocalField.TameLaurent
open scoped HenselianComponents

namespace Langlands.Ngo.Hitchin
open Local

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- It suffices to test neutral sections and a collection of central sections
meeting all components in order to construct the integral boundary with its duals. -/
def TameIntegralBoundaryStatement : Prop :=
  ∀ {k : Type u} {L : Type r} [Field k] [Field L] [IsAlgClosed k]
    [Algebra (LaurentSeries k) L] [Algebra (PowerSeries k) L]
    [IsScalarTower (PowerSeries k) (LaurentSeries k) L] [FiniteDimensional (LaurentSeries k) L]
    (c : Coordinates k L) (ζ : kˣ) (σ : L ≃ₐ[LaurentSeries k] L),
    IsPrimitiveRoot (ζ : k) (Module.finrank (LaurentSeries k) L) → IsGenerator c ζ σ →
  ∀ (R : BasedDatum.{w,u,u}) {I : Type t} [Group I] (π : I →* R.datum.weylGroup)
    (s : R.datum.weylGroup), Subgroup.zpowers s = π.range →
    s ^ Module.finrank (LaurentSeries k) L = 1 →
  ∀ (G : GroupScheme (Spec (.of (PowerSeries k)))) [Smooth G.X.hom] [IsAffineHom G.X.hom],
    letI := discResidue k
    let A := CommAlgCat.of (CommRingCat.of k) k
    ∀ (ev : (loop (k := CommRingCat.of k) G).obj A →* tameTorus s.val.weightMap σ)
      (sec : (Multiplicative (R.X ⧸ Q R) →* kˣ) → rationalPoints G),
    Function.Surjective (reductionComponent k G ∘ sec) →
    (∀ χ, ev (sectionLoop G (sec χ)) = tameCentre R s σ χ) →
    (∀ a, reductionComponent k G a = 1 → tameNeutral c s.val.weightMap (ev (sectionLoop G a)).val) →
    ∃ val : (loop (k := CommRingCat.of k) G).obj A →* Multiplicative (cocharacterRep R π).Coinvariants,
      HasIntegralBoundary.{u,w,t,z} R π G val ∧
      ∀ x n, val x = ofAdd (Coinvariants.mk (cocharacterRep R π) n) ↔
        tameRepresents c ζ s.val.weightMap (ev x).val (R.datum.flip.toPerfPair n)

end Langlands.Ngo.Hitchin
