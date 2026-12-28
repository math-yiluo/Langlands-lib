import Langlands.Stabilization.Elliptic.TorusLocalizationFinite

/-! # The norm product at a finite place as a Tate–Nakayama cochain -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative IsDedekindDomain
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Elliptic.TorusTransfer

open Global GroupScheme Galois GaloisCohomology Endoscopy Endoscopy.LocalDuality TwistedConjugacy
open TransferFactor.Global LocalTorusComparison ClassFieldTheory.Global ClassFieldTheory.Local
open Global.AdelicFunctoriality Global.CompletionPadic
open scoped Global.AdelicFunctoriality.FiniteExtension
open ProfiniteCohomology BrauerComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

attribute [local instance] isGalois_adicCompletion FiniteExtension.local_finite

variable {F : Type} [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))


section Level

variable (ιP : PlaceEmbeddings F (AlgebraicClosure F)) (E : IntermediateField F (AlgebraicClosure F))
  [NumberField E] [IsGalois F E] [FiniteDimensional F E] (v : HeightOneSpectrum (NumberField.RingOfIntegers F))

attribute [local instance] completedAlgebra completedTower

/-- The local norm product of `finiteFormula` is Kaletha's Tate–Nakayama cochain for the
corresponding fundamental cocycle and local cocharacter. -/
theorem finiteFormula_tateNakayama (hT : IsTorus T.toGrp)
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
    (z : CompletionUnitCocycle v (localPlace ιP E v))
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T))
    (lam : Endoscopy.Rigid.Ylat (v.adicCompletion F) (AlgebraicClosure (v.adicCompletion F))
      (atField F (v.adicCompletion F) T))
    (hlam : chart F (v.adicCompletion F) T (ιP.finite v) hT
      (cocharacterLattice.towerExtension F E (AlgebraicClosure F) T x) = lam)
    (σ : Gal(AlgebraicClosure (v.adicCompletion F)/v.adicCompletion F)) :
    pointEquiv F (v.adicCompletion F) T (finiteFormula T ιP E v x z σ) =
      Endoscopy.Rigid.tateNakayamaCochain (completedLevel ιP E v) (kalethaCocycle ιP E v z) lam σ := by
  have ha (a : (completedLevel ιP E v).Quot) :
      quotRes ιP E v a = completedRes ιP E v (Quotient.out a) := by
    rw [← quotRes_mk]
    exact congrArg (quotRes ιP E v) (QuotientGroup.out_eq' a).symm
  unfold finiteFormula normProduct Endoscopy.Rigid.tateNakayamaCochain
  refine rowProduct_cocharacterEval T (v.adicCompletion F) hT E (ιP.finite v) _ _ _
    (Equiv.ofBijective _ (quotRes_bijective ιP E v)) _ _ (fun a => ?_) (fun a => rfl)
  beta_reduce
  rw [Equiv.ofBijective_apply, ha, ← map_mul, ← finite_restrict ιP E v (σ * Quotient.out a),
    chart_extension_galois T (v.adicCompletion F) E (ιP.finite v) hT hs, hlam]

end Level

end Langlands.Stabilization.Elliptic.TorusTransfer
