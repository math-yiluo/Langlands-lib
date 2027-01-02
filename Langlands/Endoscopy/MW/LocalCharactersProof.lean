import Langlands.Endoscopy.MW.LocalCharacters

/-! # Evaluation of the normalized local character and its inverse -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.MW
open TorusLLC
namespace TorusLaw
variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [IsTopologicalRing F]
  [T2Space F] [LocallyCompactSpace F] [SecondCountableTopology F]
  {W : Type} [Group W] [TopologicalSpace W]
  {ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)}
  (L : TorusLaw ρ)

theorem extends_characters : ExtendsLaw ρ L L.characters :=
  (characterExtension_spec ρ L).1.exists.choose_spec

theorem realizes_pinned {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (d : GaloisPinningData F (AlgebraicClosure F) G) :
    RealizesCharacters hG d ρ L.characters (L.pinned hG d) :=
  ((pinnedParameters_spec G hG d ρ).2.2 L L.characters L.extends_characters).1.exists.choose_spec

theorem realizesLocal : L.RealizesLocal := by
  refine ⟨L.extends_characters, ?_⟩
  intro H _ _ d T
  have h := (pinnedParameters_spec H T.reductive d ρ).2.2 L L.characters L.extends_characters
  have hp := L.realizes_pinned T.reductive d
  refine ⟨hp, h.2 _ hp _, ?_⟩
  intro R hR ω hω
  rw [(characterExtension_spec ρ L).1.unique hR L.extends_characters] at hω
  rw [h.1.unique hω hp]
  rfl

private theorem inverseFamily (M : TorusLaw ρ)
    (hinv : ∀ T hT a x, M.assign T hT a x = (L.assign T hT a x)⁻¹) :
    ExtendsLaw ρ M (fun G hG => (L.characters G hG)⁻¹) := by
  obtain ⟨ht, hc, he, hn⟩ := L.extends_characters
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T hT
    change (L.characters T.toGrp hT.isConnectedReductive_of_fieldSplitting)⁻¹ = _
    rw [ht T hT]
    exact MonoidHom.ext fun a => MonoidHom.ext fun x => (hinv T hT a x).symm
  · intro G hG a
    have h := hc G hG a
    let := hG.isAffineHom
    let := isAffine_of_isAffineHom G.X.hom
    let := Langlands.AlgebraicGeometry.PointTopology.rationalPointTopology F G.X
    exact Continuous.inv (f := L.characters G hG a) h
  · intro G hG a b hab
    exact congrArg Inv.inv (he G hG a b hab)
  · intro G H hG hH f a x
    exact congrArg Inv.inv (hn G H hG hH f a x)

private theorem opposite (M : TorusLaw ρ)
    (hinv : ∀ T hT a x, M.assign T hT a x = (L.assign T hT a x)⁻¹) :
    L.OppositeCharacters M := by
  refine ⟨L.realizesLocal, M.realizesLocal, ?_⟩
  intro H _ _ d T
  symm
  apply (M.realizesLocal.2 H d T).2.2 _ (L.inverseFamily M hinv) (L.pinned T.reductive d)⁻¹
  intro a b hb
  exact congrArg Inv.inv (L.realizes_pinned T.reductive d a b hb)

end TorusLaw

theorem localCharacters : LocalCharactersStatement := by
  refine ⟨?_, realTorusLaw.opposite _ oppositeRealTorusLaw_assign,
    complexTorusLaw.opposite _ oppositeComplexTorusLaw_assign⟩
  intro F _ _ _ _ _
  let := HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  exact (geometricTorusLaw F).opposite _ (arithmeticTorusLaw_assign F)

end Langlands.Endoscopy.MW
