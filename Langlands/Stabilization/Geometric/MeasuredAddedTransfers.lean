import Langlands.Stabilization.Geometric.MeasuredTransferRows
import Langlands.Stabilization.Geometric.UnipotentAddedRows

/-! # Measured transfer from local matching at the added places -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.RestrictedTensor
open Langlands.Stabilization.Ordinary.RealizedTests
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

namespace Langlands.Stabilization.Geometric

open CoefficientCase GeometricRange PlaceProjection GlobalCentralTorus.UnramifiedProduct.Indexed

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)] {V W : Finset (Place F)}
    {M : UnramifiedLeviSplitting.{0,0,0}} {N : Finset M.Place}
    {C : CoefficientSystem.{0,0,0,0} F} {X : C.Resolved}

namespace CoefficientCase.Enlargement

variable {A : CoefficientCase.{0,0,0,0} F} (Y : A.Enlargement W)

/-- One choice of measured orbitals for all extended rows at this Levi. -/
structure Measures where
  inclusion : finiteHecke A.ζ (W \ A.V) ≤ Y.P.tests
  measured : ∀ k, MeasuredClass k (Y.finiteOrbitals inclusion k)

/-- Test the added coordinate of every product expression for an image. -/
def MeasuresImage (x : Option Y.D.ΔE) (l : M.endoClasses N)
    (e : M.classes N ≃ A.Z.unramifiedClasses A.V W) : Prop :=
  ∀ y k, x = some (Y.I.productE y k) → Nonempty (Y.MeasuredTransfer k l e)

namespace Measures

variable {Y} (Z : Y.Measures)

theorem independent (P : X.RawFamilies) (ha : A ∈ X.cases) (hc : ConjugacyMeasureStatement.{0}) :
    LinearIndependent ℂ (heckeOrbital Y.P Z.inclusion) :=
  (P.source ha).independent hc (fun v => (Finset.mem_sdiff.mp v.property).2)
    Y.P.stabilizer (le_refl (finiteHecke A.ζ (W \ A.V))) (Y.finiteOrbitals Z.inclusion) Z.measured

def of_row (k : Y.I.Stable) (l : M.endoClasses N)
    (e : M.classes N ≃ A.Z.unramifiedClasses A.V W)
    (h : Y.I.transferRow k = (M.transferVector l).embDomain e.toEmbedding) :
    Y.MeasuredTransfer k l e where
  inclusion := Z.inclusion
  measured := Z.measured
  tests := Set.univ
  span := Submodule.span_univ
  agrees f _ := by
    rw [Y.I.transfer_law,h]
    refine Eq.trans (b := Finsupp.linearCombination ℂ (Y.finiteOrbitals Z.inclusion)
      ((M.transferVector l).embDomain e.toEmbedding) f) ?_ ?_
    · rw [Finsupp.linearCombination_apply,Finsupp.sum,Finsupp.sum,LinearMap.sum_apply]
      rfl
    · rw [Finsupp.linearCombination_embDomain]
      rfl

end Measures
end CoefficientCase.Enlargement

namespace RealizedTransfer.Level

open Descent.BasisTransport

variable {S : Setting F} {Z : GlobalCentralTorus S.G} {ζ : Z.Character}
    {T : GeometricTests ζ V} {U : GeometricTests ζ W} {D : DistributionBasis ζ V T}
    {E : DistributionBasis ζ W U} {c : ProperClass S V} {R : RealizedTransfer D c} {B : R.Level E}
    {P : GlobalCentralTorus.UnramifiedProduct D E} {Q : GlobalCentralTorus.UnramifiedProduct R.basis B.basis}
    {I : P.Indexed} {J : Q.Indexed}

/-- For the added transfer it suffices to check the defining locally
matched generators, before taking their linear span. -/
theorem AddedRow.of_pairs {l : J.Stable} {w : Z.unramifiedClasses V W →₀ ℂ}
    (h : ∀ (a : ∀ i, R.setup.source.Local i) (b : ∀ i, R.setup.target.Local i),
      (∀ i ∈ blocks W, i ∉ blocks V → R.data.matrix.family.MatchesLocal i (a i) (b i)) →
      ∀ (x : P.tests) (y : Q.tests),
      x.val = (LocalLabels.ofLevels R.setup.sourceLevels ζ).inserted a (W \ V) →
      y.val = (LocalLabels.ofLevels R.setup.targetLevels R.setup.targetCharacter).inserted
        (fun i => TargetLevels.block R.setup i (b i)) (W \ V) →
      J.stableOrbital l y = w.sum fun k u => u * P.orbital k x) : AddedRow P J l w := by
  intro t ht
  let L := Finsupp.linearCombination ℂ P.orbital w
  have eval (x : P.tests) : L x = w.sum fun k u => u * P.orbital k x := by
    simp only [L,Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply,
      LinearMap.smul_apply,smul_eq_mul]
  rw [← eval]
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨a,b,hab,hx,hy⟩ := ht
    exact (h a b hab t.1 t.2 hx hy).trans (eval _).symm
  | zero => simp
  | add x y _ _ hx hy => simp only [Prod.fst_add,Prod.snd_add,map_add,hx,hy]
  | smul a x _ hx => simp only [Prod.smul_fst,Prod.smul_snd,map_smul,hx]

namespace Realizes

variable {u : P.tests} {v : Q.tests} (r : B.Realizes P Q u v)
    (H : R.data.matrix.LocalTransfer) (surj : Function.Surjective R.src)
    (ha : R.ProductRows) (hb : (B.entry P.subset).ProductRows)
    (ht : finiteHecke R.setup.targetCharacter (W \ V) ≤ Q.tests)
    (hR : Realization.DerivedDimensionStatement (F := F))
    (hQ : Realization.QuasiSplitAuxiliary.DerivedDimensionStatement (F := F))
    (hP : Realization.PrincipalStatement (F := F))
    (ta : (R.auxiliary hR hQ hP).ToralImages) (tb : ((B.entry P.subset).auxiliary hR hQ hP).ToralImages)
    {A : CoefficientFamilies.{0,0,0,0} D} {L : CoefficientFamilies.{0,0,0,0} E}
    {A' : CoefficientFamilies.{0,0,0,0} R.basis} {L' : CoefficientFamilies.{0,0,0,0} B.basis}
    (ho : (I.withCoefficients A L).Coverage) (hq : (J.withCoefficients A' L').Coverage)
    (hn : (J.withCoefficients A' L').StableTensor)

include r H surj ha hb ht ta tb ho in
theorem measured_image (Z₀ : (I.withCoefficients A L).Measures)
    (Y : X.RawFamilies) (hx : (⟨S.G,Z,ζ,V,T,D,A⟩ : CoefficientCase F) ∈ X.cases)
    (hc : ConjugacyMeasureStatement.{0})
    (d : {d : ↥B.basis.Δ // R.setup.targetCharacter.IsUnipotentPart W d.val.1})
    (l : M.endoClasses N) (e : M.classes N ≃ Z.unramifiedClasses V W)
    (hw : AddedRow P J (hq.projectStable hn d).2 ((M.transferVector l).embDomain e.toEmbedding)) :
    (I.withCoefficients A L).MeasuresImage (B.image d.val) l e := by
  intro y k he
  have hi := Z₀.independent Y hx hc
  have hw' := ((r.image_product_iff H Z₀.inclusion ht hi surj ha hb hR hQ hP ta tb I J ho hq hn d
    y k).mp he).2
  exact ⟨Z₀.of_row k l e (hw'.unique H Z₀.inclusion ht hi hw)⟩

end Realizes
end RealizedTransfer.Level
end Langlands.Stabilization.Geometric
