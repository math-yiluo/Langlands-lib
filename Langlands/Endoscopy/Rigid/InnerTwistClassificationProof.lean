import Langlands.Endoscopy.Rigid.InnerTwistClassificationIff
import Langlands.Endoscopy.Rigid.InnerTwistExistence

/-! # Rigid inner twists are classified by `H¹(u → W, Z → G)` (Kaletha 2016, §5.1) -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme

universe u

namespace RigidInnerTwist

/-- Every class of `H¹(u → W, Z → G)` is the class of a rigid inner twist of the connected
reductive group `G`, and the target of that twist is again connected reductive. -/
theorem exists_of_cohomologyClass {F K : Type u} [Field F] [Field K] [Algebra F K]
    [CharZero F] [IsSepClosure F K] {W : UExtension F K}
    {G Z : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ G} [Mono z.hom.hom]
    (hG : IsConnectedReductive G) (hz : IsCentral z) (hZ : IsFinite Z.X.hom)
    (x : SchemeRigidH1 W z) :
    ∃ t : RigidInnerTwist W G z, IsConnectedReductive t.target ∧ t.cohomologyClass = x := by
  have : IsGalois F K := inferInstance
  have : Algebra.IsAlgebraic F K := inferInstance
  obtain ⟨t, -, ht⟩ := exists_rigidInnerTwist_of_class W hG.isAffineHom hZ.toIsAffineHom hz x
  exact ⟨t, t.isConnectedReductive_target hG, ht⟩

end RigidInnerTwist

/-- **Kaletha 2016, §5.1.** The isomorphism classes of rigid inner twists of a connected
reductive group `G` realized by a finite central subgroup `Z` are classified by
`H¹(u → W, Z → G)`. -/
theorem rigidInnerTwistClassification : RigidInnerTwistClassificationStatement.{u} := by
  intro F K _ _ _ _ _ W G Z z _ hG hz hZ
  exact ⟨fun t₁ t₂ => RigidInnerTwist.isIsomorphic_iff_cohomologyClass_eq hG t₁ t₂,
    fun x => RigidInnerTwist.exists_of_cohomologyClass hG hz hZ x⟩

end Langlands.Endoscopy.Rigid
