import Langlands.Endoscopy.LieKernel.OrdinaryChangeFactor
import Langlands.Endoscopy.LieKernel.OrdinaryChangeDetection
import Langlands.Endoscopy.LieKernel.OrdinaryChangeTransport

/-! # The factor choice on a diagram moved to new Lie coordinates -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace.OrdinaryContext

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Classical LieKernel TransferFactor AlgebraicFundamentalGroup TransferFactor.ADataChange
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie

universe u

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F]
variable {K : Type u} [Field K] [Algebra F K]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G S H} {y : Space H} {x : Space G}
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]

set_option maxHeartbeats 900000 in
/-- Construct a choice at the transported diagram with the same `sT`.
On each symmetric orbit outside `H` the change factor is a quadratic norm sign. -/
theorem Diagram.transport_choice (hS : IsConnectedReductive S) (hH : IsConnectedReductive H)
    (hroot : C.CarriesRoots)
    (d : C.Diagram y x) {x' : Space G} {y' : Space H}
    {z' : Space S} (hx' : Regular G x') (hy' : Regular H y') (hz' : Regular S z')
    (tG : lieKernel d.X.T.toGrp F) (htG : Lie.targetMap d.X.i F tG = x'.toMul)
    (tH : lieKernel d.target.Y.T.toGrp F) (htH : Lie.targetMap d.target.Y.i F tH = y'.toMul)
    (hzG : Lie.targetMap d.target.Z.i F
      (Lie.targetMap (CommGroupScheme.groupHom d.b.hom) F tG) = z'.toMul)
    (hzH : Lie.targetMap d.target.Z.i F
      (Lie.targetMap (CommGroupScheme.groupHom d.target.a.hom) F tH) = z'.toMul)
    (A' : splitCharacters F K d.target.Z.T → Kˣ)
    (ha' : IsADatum (characterLattice.galoisRepresentation F K d.target.Z.T)
      (rootFinset K d.target.Z.i) A')
    (hv : ∀ α ∈ rootFinset K d.target.Z.i, (A' α : K) =
      (d.transport hx' hy' hz' tG htG tH htH hzG hzH).rootValue α)
    (c : FactorChoice d) :
    ∃ c' : FactorChoice (d.transport hx' hy' hz' tG htG tH htH hzG hzH),
      c'.sT = c.sT ∧ c'.I = c.I * NormSigns.product
        (characterLattice.galoisRepresentation F K d.target.Z.T)
        (rootFinset K d.target.Z.i \ rootFinsetFrom K d.target.Z.i d.target.Y.i d.target.a.hom)
        (fun x => A' x / c.aData x) := by
  have : Smooth S.X.hom := hS.smooth
  have hi := d.target.Z.maximal
  have hmax := (maximalTorusBaseChange F K S _ d.target.Z.i hi.1 hi.2.1).mp hi
  have ht := isSplitTorus_baseChange_of_isSepClosure (E := K) _ hi.1
  obtain ⟨I, _, P, hP, _⟩ := rootDatumExistence K _ (hS.baseChange_fieldPoint (algebraBaseMap F K))
    _ ht _ hmax
  have hgal := galois_pairing_of_maximal hS hi hP
  have hs := c.detect hS hH hroot hP
  have hv' := change_by_norm_signs (a := d.choice) P hS hP hgal hs c.splitting ha'
  exact ⟨⟨A', hv, c.sT, c.transport, _, hv'⟩, rfl, rfl⟩

end Langlands.Endoscopy.LieTrace.OrdinaryContext
