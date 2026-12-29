import Langlands.Endoscopy.GenericIntertwining.FullOrthogonalArthurDefectProductStatement
import Langlands.Endoscopy.GenericIntertwining.ArthurCorrectionProductInputs
import Langlands.Endoscopy.GenericIntertwining.PadicArthurInversionsProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalDefectProductProof
import Langlands.Endoscopy.GenericIntertwining.FullOrthogonalNormalizedConjugationProof

/-! # Products of Arthur's normalized Weyl operators on `O_{2m+2}` with the central character at the defect -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open _root_.Langlands.Endoscopy.LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureSpectral
open LocalFactor.CommonClosureWeilDeligne LocalFactor.NonabelianSystem VirtualRepresentation
open ClassicalTits LiftScalar ClassicalWeight ClassicalFold ClassicalPinned PadicLift
open ClassicalMatrix CentralBlocks MatrixWeight OppositeRoot
open ArthurNormalization Aubert.General Correspondence WeilDeligneRepresentation.LinearAlgebra
open EvenOrthogonal (Cuts StandardFlag)
open ClassicalTits.Even (fullPoints fullParabolic FullParabolicStatement fullFrame fullLevel
  stableFlag)
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open LocalFactor.PadicAbelian
open scoped Classical Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
  Langlands.Endoscopy.ClassicalTits.Even.PadicFull

universe u v w y

/-- The reduction of `FullOrthogonalArthurDefectProductStatement` to
`ClassicalDefectProductStatement` and `FullOrthogonalNormalizedConjugationStatement`. -/
theorem fullOrthogonalArthurDefectProduct_of
    (hD : ClassicalDefectProductStatement.{u,v,w,u,y})
    (hC : FullOrthogonalNormalizedConjugationStatement.{u,v,w,y}) :
    FullOrthogonalArthurDefectProductStatement.{u,v,w,y} := by
  intro hf p _ F ψ C ψF μF N m d f₁ f₂ f₃ L _ _ _ ρ hρ wt pair cont K
    hL w w' hw P x c A R hP hR J h r s t q hr V _ _ π Jπ Jπ' s₀ hK hK' hrK hiw hadm hirr hπ
    hJm hJr hJm' hJr' Rπ Rπ' hmult B
  let _ := PadicClassical.baseAlgebra F F.Carrier
  let _ : Algebra (baseExtension F).field L :=
    ((algebraMap F.Carrier L).comp (algebraMap (baseExtension F).field F.Carrier)).toAlgebra
  have hπ' : ∀ v : V, (unramifiedTwist π (fullOrthogonalBlockValuation hf F f₁)
      ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s₀)
        (Frame.eval h x (-1)) v = ((J.torus x.val).toMul : ℂ) • v :=
    fun v => (unramifiedTwist_eval_neg_one h π _ _ s₀ x v).trans (hπ v)
  obtain ⟨hQ, hQr⟩ := arrow_parabolics (fun e => fullParabolic hf F e) f₁ f₂ r
  have hQt := (arrow_parabolics (fun e => fullParabolic hf F e) f₁ f₃ t).2
  have hm := hmult _ hQ _ hQr _ hQt
  have hc := hC hf F m d f₁ f₂ μF N L ρ hρ wt pair cont w r K π Jπ Jπ' s₀ hr
    (fun z => center_iff hw (Function.LeftInverse.injective (Signed.inverse_act_act w))
      w.dotProduct_act z)
    hK hK' hrK hiw hadm hirr hJm hJr hJm' hJr'
  exact hD F C.e C.ε C.system (baseExtension F) ψ C.μ C.w C.neg C.Φ
    (fullLevel f₁ ρ) (fullLevel f₂ ρ) (fullLevel f₃ ρ) hL w w' P x c A R hP hR J h q
    _ Rπ Rπ' hπ' hm (hc _ _ _ _ r.transports_pullback q.p.transports_pullback)

/-- AGIKMS, Proposition 1.7.2, for Arthur's normalized operators on `O_{2m+2}` with the central
character tested at the defect. -/
theorem fullOrthogonalArthurDefectProduct :
    FullOrthogonalArthurDefectProductStatement.{u, v, w, y} :=
  fullOrthogonalArthurDefectProduct_of classicalDefectProduct fullOrthogonalNormalizedConjugation

end Langlands.Endoscopy.GenericIntertwining
