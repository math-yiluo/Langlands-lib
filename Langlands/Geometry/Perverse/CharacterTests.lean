import Langlands.Geometry.Perverse.CharacterCovers
import Langlands.Geometry.Perverse.EtaleTests
import Langlands.Geometry.Perverse.FourierWeightDetection

/-! # Testing after twists trivialized by finite étale covers -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.ProEtale.CondensedRing Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    {ι : PadicAlgCl ℓ →+* ℂ} {w : ℝ}

variable {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

set_option maxHeartbeats 700000 in
def pullTrivialTensor (p : Y ⟶ X) (A K : Db ℓ X.left)
    (e : (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ p).obj K ≅ 𝟙_ _) :
    (pull ℓ p.left).obj (A ⊗ K) ≅ (pull ℓ p.left).obj A := by
  let E : (pull ℓ p.left).obj A ⊗ (pull ℓ p.left).obj K ≅ (pull ℓ p.left).obj (A ⊗ K) :=
    ObjectProperty.isoMk _
      (Functor.Monoidal.μIso L((p.left)^*⟦Profinite.padicAlgClRingObj ℓ⟧) A.obj K.obj)
  exact E.symm ≪≫ (tensorLeft ((pull ℓ p.left).obj A)).mapIso e ≪≫ ρ_ _

/-- Trivializing the twist on a cover reduces the affine tests to the original ones. -/
lemma Tested.tensor {A K : Db ℓ X.left} (h : Tested ι w X A) (ht : TrivialOnCover K) :
    Tested ι w X (A ⊗ K) := by
  obtain ⟨Y, _, _, _, p, _, _, _, ⟨e⟩⟩ := TrivialOnCover.exists_over (X := X) ht
  exact Tested.of_cover p (Tested.of_iso (pullTrivialTensor p A K e).symm (h.pullback p))

lemma RealizedUpper.of_iso {A B : Db ℓ X.left} (e : A ≅ B) (h : ArithmeticWeightLE ι w X A) :
    ArithmeticWeightLE ι w X B := by
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  unfold ArithmeticWeightLE at *
  exact h.of_iso ((weilRealization k ℓ X).mapIso e)

lemma RealizedUpper.pullback (p : Y ⟶ X) [LocallyOfFiniteType p.left] [QuasiCompact p.left]
    [IsSeparated p.left] {A : Db ℓ X.left} (h : ArithmeticWeightLE ι w X A) :
    ArithmeticWeightLE ι w Y ((pull ℓ p.left).obj A) := by
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : LocallyOfFiniteType (Y.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType Y.hom›
  have : QuasiCompact (Y.left ↘ Spec (.of k)) := ‹QuasiCompact Y.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have : IsSeparated (Y.left ↘ Spec (.of k)) := ‹IsSeparated Y.hom›
  have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  exact ((finiteWeightDetection k ℓ ι _ _ p.left).1 _ _ h).of_iso
    ((weilRealizationUpperStarIso ℓ p).app A).symm

lemma RealizedUpper.of_surjective (p : Y ⟶ X) [LocallyOfFiniteType p.left] [QuasiCompact p.left]
    [IsSeparated p.left] [Surjective p.left] {A : Db ℓ X.left} (hm : ArithmeticMixed ι X A)
    (h : ArithmeticWeightLE ι w Y ((pull ℓ p.left).obj A)) : ArithmeticWeightLE ι w X A := by
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : LocallyOfFiniteType (Y.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType Y.hom›
  have : QuasiCompact (Y.left ↘ Spec (.of k)) := ‹QuasiCompact Y.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  unfold ArithmeticWeightLE at h
  exact boundOfSurjective p.left hm (h.of_iso ((weilRealizationUpperStarIso ℓ p).app A))

/-- The upper bound on a twist detects the same bound on a mixed complex. -/
lemma RealizedUpper.of_tensor {A K : Db ℓ X.left} (hm : ArithmeticMixed ι X A)
    (ht : TrivialOnCover K) (h : ArithmeticWeightLE ι w X (A ⊗ K)) : ArithmeticWeightLE ι w X A := by
  obtain ⟨Y, _, _, _, p, _, _, _, ⟨e⟩⟩ := TrivialOnCover.exists_over (X := X) ht
  exact RealizedUpper.of_surjective p hm (RealizedUpper.of_iso (pullTrivialTensor p A K e)
    (RealizedUpper.pullback p h))

end Langlands.Geometry.Perverse.WeightAmplification
