import Langlands.Stabilization.Geometric.Descent.SL2Pair.QuarterTurnDescent
import Langlands.Stabilization.Geometric.Descent.SL2Pair.RationalModelSum
import Langlands.Stabilization.Geometric.Descent.SL2Pair.ShearTests
import Langlands.Stabilization.Geometric.Descent.InnerGerms

/-! # Descent at the quarter turn and shear in a basis constructed from measured tests -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

universe v w r

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

open JordanSlice.GermTransport

/-- The same term in the general invariant and endoscopic sums, for every
assembly after normalizing the whole block. -/
def MeasuredSpecializationStatement : Prop :=
  let G := globalGroup ℚ hilbert90 restrictedProduct
  let H := modelGlobal centralizer hilbert90 restrictedProduct
  let q := TrivialQuotient.globalExtension G
  let χ := TrivialQuotient.globalCharacter G
  let ζ := TrivialQuotient.globalCharacter H
  ∀ (S : Finset (Place ℚ)) (hS : essentialPlaces ℚ ⊆ S)
    (T : GeometricTests χ S) (U : GeometricTests ζ S)
    (D : DistributionBasis χ S T) (E : DistributionBasis ζ S U)
    (C : CoefficientFamilies.{0,v,w,r} D) (A : CoefficientFamilies.{0,v,w,r} E)
    (f : RawInvariant χ S) (a : RawInvariant ζ S),
    let J := modelSlice centralizer hilbert90 restrictedProduct S jordan
    let p := quarterTurnOrbit hilbert90 restrictedProduct S jordan hS
    let e := D.orbital p.orbitalClass
    let b := modelLabel centralizer hilbert90 restrictedProduct S jordan hS E
    let hs := model_subsingleton_components centralizer hilbert90 restrictedProduct S
    let K := fun _ : G.Index => splitLevels ℚ
    ∀ R : J.GermTransport D E .ordinary,
      InnerClosedAt U (H.indices S ()) → ShearTests hS R →
      RawQuarterTurn hS R f a → f.Projection (q := q) C e K →
      UnipotentSeries.RawSource A (fun _ => modelLevels) a → C.EllipticInputs →
      (∃! s : D.Γ → ℂˣ, SupportedAt (q := q) D e.1 (D.semisimple e) s ∧
        Nonempty (R.Assembly s e.1)) ∧
      ∀ (s : D.Γ → ℂˣ) (M : R.Assembly s e.1),
        let B := M.basisChange
        let C' := (C.rescale s).onBlocks M.blocks
        let g := B.orbital p.orbitalClass
        M.coordinate hs b = quarterTurnLabel centralizer hilbert90 restrictedProduct S jordan hS B ∧
        B.admissibleΓ g ∧ g ∈ B.Γell ∧ g ∈ C'.ΓEell ∧ g ∉ B.Γunip ∧
        E.admissibleΓ b.val ∧ b.val ∈ E.ΓellUnip ∧ b.val ∈ A.ΓEunip ∧
        f.Projection (q := q) C' g K ∧
        ∃ (X : InvariantTerm.{0,v,w,r} (q := q) B g)
          (hx : X.AtRep (quarterTurnBounded centralizer hilbert90 restrictedProduct S jordan hS B)),
          let Y := rationalModelSum centralizer hilbert90 restrictedProduct S jordan hS hx
          X.problem = ⟨H, _, ζ, S, U, E, A⟩ ∧
          X.value = A.aEll b.val ∧ X.endoscopicValue = A.aEndEll b.val ∧
          Y.weight X.fibre = 1 ∧ (∀ d, Y.weight d ≠ 0 → d = X.fibre) ∧
          C'.aEll g = Y.value ∧ Y.EndoscopicDescent C' ∧ TrivialQuotient.SingleDescent Y C' ∧
          HasRationalSum (q := q) K (B.semisimple g) Y.inner (C'.aEll g) ∧
          HasRationalSum (q := q) K (B.semisimple g) Y.endoscopicInner (C'.aEndEll g)

end Langlands.Stabilization.Geometric.Descent.SL2Pair
