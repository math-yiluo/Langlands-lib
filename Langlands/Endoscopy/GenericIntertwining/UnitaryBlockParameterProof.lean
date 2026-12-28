import Langlands.Endoscopy.GenericIntertwining.UnitaryBlockParameter
import Langlands.Endoscopy.GenericIntertwining.UnitaryStandardTorusProof
import Langlands.Endoscopy.GenericIntertwining.UnitaryCorootLabelsProof
import Langlands.Endoscopy.GenericIntertwining.UnitaryMixedDiagonalProof
import Langlands.Endoscopy.GenericIntertwining.UnitaryAsaiDiagonalProof
import Langlands.Endoscopy.GenericIntertwining.UnitaryBlockDualityProof
import Langlands.Endoscopy.GenericIntertwining.QuadraticRootBasisProof

/-! # The unitary parameter on returning weights -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight Correspondence Weil.Local Parameter
open ClassicalReflection.Tower QuasiSplitUnitary
open SplitBC (Family size Index blockPos middlePos)
open EvenOrthogonal (Cuts)
open _root_.Langlands.Endoscopy.Classification
open _root_.Langlands.LocalFactor.CommonClosure
open scoped Classical Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

attribute [local instance] QuasiSplitUnitary.intermediateAlgebra

open ArthurNormalization LiftScalar
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosureWeilDeligne

universe u u' uP uA v w i g r o a y z t

open ClassicalPinned ClassicalFold UnitaryBlocks SplitBC.LeviBlocks

set_option maxHeartbeats 1200000 in
theorem unitaryBlockParameter : UnitaryBlockParameterStatement.{u,u',uP,uA,v,w,i,g,r,o,a,y,z,t} := by
  intro p hp F E hA hQ hST D κ b n c cGL hGL q L ψ e X V vA vM π W wA wM τ U uA uM σ h
    hBE hR P hP hd s hs pair hpair hc χ C S hS
  have hw : reciprocityUnits F C.e (baseExtension F) C.w⁻¹ = -1 := by
    rw [map_inv,C.neg]
    simp
  obtain ⟨T,hπ,hT⟩ := unitaryStandardTorus F E D κ b c cGL hGL q L ψ e X π τ σ h hR hd
    C.e C.system.1 C.w⁻¹ hw s hs
  have hsign : S ≠ .split ∧ S.sign ^ 2 = 1 ∧ (∀ x, S.sign x = 1 ↔ x ∈ sub F D) := by
    cases S with
    | split => exact False.elim hS
    | quadratic B _ η _ hsq hk =>
      change B.L = D at hS
      refine ⟨by simp,hsq,fun x => ?_⟩
      rw [← hS]
      exact hk x
  let M := Unitary.level b c
  have hdata (β : Weight (size b n)) (hβ : β ∈ P.returning) :
      Nonempty (WeilDeligneRepresentation.Equiv (pair β).dual (pair (-β))) ∧
      SignedDiagonal M β (pair β) S.sign C.w T := by
    have hpos : β ∈ positiveWeights M := by
      rw [show positiveWeights M = P.P₁ from hP.symm]
      exact (Finset.mem_filter.mp hβ).2.1
    obtain ⟨hn,hr,k,a,hχ,χ',hχ',rfl,hm,ha⟩ := unitaryCorootLabels b c β hpos
    let i := blockPos b c k a
    let θ := restrict M (axis i)
    constructor
    · apply (unitaryBlockDuality F D hd s hs).2 (size b (n - c.last)) M X pair hpair
        θ hχ χ' hχ' hn hr
      intro he
      obtain ⟨φ,Z,hφ,hZ,_,hz,_⟩ := h.2.2.2.1 k i (Nat.le_add_right _ _) (blockPos_lt_end c k a)
      rw [he, show θ = restrict (Unitary.level b c) (axis i) from rfl,hφ,← map_neg]
      exact ⟨Z,hZ,hz _⟩
    · have hh := hpair θ hχ χ' hχ' hn hr
      by_cases hθ : χ' = -θ
      · exact unitaryAsaiDiagonal F D hd s hs C.e C.w C.neg S.sign hsign.2.1 hsign.2.2
          b c X T hT θ hχ _ (ha hθ) _ (hh.2 hθ)
      · exact unitaryMixedDiagonal F D hd s hs C.e C.w C.neg S.sign hsign.2.1 hsign.2.2
          b c X T hT θ hχ χ' hχ' _ (hm hθ) _ (hh.1 hθ)
  have hpin (β : Weight (size b n)) : ∃ R : FiniteRepresentation.{0,u,max u t} ℂ (base F),
      R.IsContinuous ∧ (β ∈ P.returning → RootBasis M S.sign β R ∧
        PadicLift.LeviPart C.w (pair β) R T (lines M β)) := by
    by_cases hβ : β ∈ P.returning
    · obtain ⟨mark,hsign',hd'⟩ := (hdata β hβ).2
      obtain ⟨R,hc',hb,hm⟩ := quadraticRootBasis S.sign hsign.2.1 M β mark hsign' C.w
        ((pair β).representation C.w) T hd'
      exact ⟨R,hc',fun _ => ⟨hb,hm⟩⟩
    · exact ⟨(pair β).toFiniteRepresentation,hc β,fun h => (hβ h).elim⟩
  choose R hR using hpin
  let J : PadicClassical.Parameter.{u,t} χ C.w M P := {
    splitting := S
    split := fun h => (hsign.1 h).elim
    pair := pair
    cont := hc
    opposite := fun β hβ => (hdata β hβ).1
    torus := T
    pinned := R
    continuous := fun β => (hR β).1
    basis := fun β hβ => ((hR β).2 hβ).1
    levi := fun β hβ => ((hR β).2 hβ).2 }
  exact ⟨J,rfl,rfl,hπ⟩

end Langlands.Endoscopy.GenericIntertwining
