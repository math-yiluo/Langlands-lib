import Langlands.Endoscopy.CoTempered.MixedQuadraticEquivariance
import Langlands.Endoscopy.CoTempered.MixedQuadraticWeilConjugation
import Langlands.Representation.Classification.MultisegmentFieldPullback

/-! # Quadratic Galois equivariance on local L-parameters for the general linear group:
proof -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind MixedOperators Langlands.Weil.Local Langlands.LocalFactor
open CommonClosure Correspondence BaseChange GeneralLinear FiniteRepresentation

universe u t l

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- The multisegment attached by a supercuspidal correspondence to the conjugated blocks
`σ_i ∘ α` is the pullback, along the Galois automorphism of the quadratic field, of the
multisegment attached to the blocks `σ_i`. -/
theorem multisegmentOf_conjugation (s : QuadraticWeilLift F E)
    {c₀ : SupercuspidalMap.{u,t,max u l} (E.asPadicField (p := p))}
    (h₀ : IsSupercuspidalCorrespondence _ c₀) {r : ℕ} {d : Fin r → ℕ} (m : Fin r → ℕ)
    (τ : ∀ i, IrreducibleWeilClass.{u,t} (E.asPadicField (p := p)) (d i).succPNat) :
    multisegmentOf _ c₀
        (fun i => continuousIrreducibleRestrictEquiv (GeometricColumn.conjugation s)
          (d i + 1) (τ i)) m =
      (multisegmentOf _ c₀ τ m).map (Classification.segmentFieldPullback
        (s.cyclicStep.galoisAutomorphism s.galoisElement)) := by
  have hseg (i : Fin r) :
      segmentOf _ c₀ (continuousIrreducibleRestrictEquiv (GeometricColumn.conjugation s)
          (d i + 1) (τ i)) (m i) =
        Classification.segmentFieldPullback (s.cyclicStep.galoisAutomorphism s.galoisElement)
          (segmentOf _ c₀ (τ i) (m i)) := by
    have hc : c₀ (d i).succPNat (continuousIrreducibleRestrictEquiv
        (GeometricColumn.conjugation s) (d i + 1) (τ i)) =
        Classification.classFieldPullback (s.cyclicStep.galoisAutomorphism s.galoisElement)
          (d i + 1) (c₀ (d i).succPNat (τ i)) := by
      refine (Henniart.Extension.galoisConjugate_of_isSupercuspidalCorrespondence s.cyclicStep
        h₀ (d i) s.conjugator (τ i)).trans ?_
      exact (Classification.classFieldPullback_apply _ _ _).symm
    simp only [segmentOf, Classification.segmentFieldPullback,
      Classification.cuspidalFieldPullback, cuspidalDatumOf, hc]
  unfold multisegmentOf
  rw [Multiset.map_coe, List.map_ofFn]
  congr 2
  funext i
  exact hseg i

/-- Pullback by the nonidentity automorphism of a quadratic extension corresponds to
conjugation of the Weil argument of the L-parameter. -/
theorem quadraticLClassEquivariance : QuadraticLClassEquivarianceStatement.{u,t,l} := by
  intro p _ F E s σ hσ _ _ c hc N φ A B hA hB
  let K := E.asPadicField (p := p)
  let e := s.cyclicStep.galoisAutomorphism s.galoisElement
  obtain ⟨c₀, h₀, hasm⟩ := assemblyOfFull hc
  obtain ⟨_, r, d, m, τ, hbs, -⟩ := BlockLabel.exists_label c₀ (localWDClass K N (lClassOf φ))
  have hbs' := isBlockSum_changeWeil (GeometricColumn.conjugation s)
    (GeometricColumn.localNormCharacter_conjugation s) φ hbs
  have b : BlockLabel c₀ (localWDClass K N (lClassOf φ)) (multisegmentOf K c₀ τ m) :=
    ⟨r, d, m, τ, hbs, rfl⟩
  have b' : BlockLabel c₀ (localWDClass K N (lClassOf (changeWeil (GeometricColumn.conjugation s) φ)))
      (multisegmentOf K c₀ (fun i => continuousIrreducibleRestrictEquiv
        (GeometricColumn.conjugation s) (d i + 1) (τ i)) m) :=
    ⟨r, d, m, _, hbs', rfl⟩
  have hA' := b.head hasm A hA
  have hB' := b'.head hasm B hB
  rw [multisegmentOf_conjugation s h₀ m τ] at hB'
  have hP := Classification.isLanglandsHead_fieldPullback e hA'
  obtain ⟨i⟩ := (Classification.multisegmentHeadClassification.{u,l} K
    K.canonicalTopologicalData _ _ _ _ _ hP hB').mp rfl
  have hq := s.galoisElement_apply σ hσ
  let := s.cyclicStep.top.canonicalTopologicalData.topology
  have ht : (entrywiseAut σ N).toMonoidHom =
      (Classification.canonicalGLFieldEquiv e N).toMulEquiv.toMonoidHom := by
    ext x : 1
    change BaseChange.entrywiseAut σ N x = Classification.canonicalGLFieldEquiv e N x
    ext i j
    rw [BaseChange.entrywiseAut_apply_apply]
    exact congrArg Subtype.val (hq _).symm
  rw [ht]
  exact ⟨SmoothRep.equivOfIso i⟩

end Langlands.Endoscopy.CoTempered
