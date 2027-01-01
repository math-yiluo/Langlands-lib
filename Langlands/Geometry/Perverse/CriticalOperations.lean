import Langlands.Geometry.Perverse.CriticalSupport
import Langlands.Geometry.Perverse.CharacterTests
import Langlands.Geometry.Perverse.OpenRestrictionProof

/-! # Behaviour of equality in the perverse support bound -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime]

section
variable {X Y : Scheme.{u}}

lemma criticalSupport_of_stalk {A B : Db ℓ X}
    (h : ∀ x i, IsZero ((stalk ℓ X x i).obj A) → IsZero ((stalk ℓ X x i).obj B)) :
    criticalSupport B ⊆ criticalSupport A := by
  rintro x ⟨i, hi, hd⟩
  exact ⟨i, fun ha ↦ hi (h x i ha), hd⟩

lemma criticalSupport_of_iso {A B : Db ℓ X} (e : A ≅ B) :
    criticalSupport B ⊆ criticalSupport A :=
  criticalSupport_of_stalk fun x i h ↦ ((stalk ℓ X x i).mapIso e).isZero_iff.mp h

lemma criticalSupport_integral (f : Y ⟶ X) [IsIntegralHom f] (A : Db ℓ X) :
    criticalSupport ((pull ℓ f).obj A) ⊆ f ⁻¹' criticalSupport A := by
  rintro y ⟨i, hi, hd⟩
  rw [dim_closure_integral f y] at hd
  exact ⟨i, fun h ↦ hi ((stalkZero_pull_iff ℓ f A y i).mp h), hd⟩

private lemma zero_extend_outside (j : Y ⟶ X) [IsOpenImmersion j]
    (r : OpenExtensionStable ℓ j) (A : Db ℓ Y) (x : X) (hx : x ∉ Set.range j) (i : ℤ) :
    IsZero ((stalk ℓ X x i).obj ((extendByZero ℓ j r).obj A)) := by
  let I := Scheme.IdealSheafData.vanishingIdeal j.opensRange.compl
  let c := I.subschemeι
  have hc : Set.range c.base = (Set.range j.base)ᶜ := by
    rw [show c = I.subschemeι from rfl, I.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hd : Disjoint (Set.range j.base) (Set.range c.base) := hc.symm ▸ disjoint_compl_right
  have hz := isZero_leftDerivedUpperStar_obj_openImmersionLowerShriek_of_disjoint
    (Profinite.padicAlgClRingObj ℓ) j c hd A.obj
  obtain ⟨y, rfl⟩ := show x ∈ Set.range c.base by rw [hc]; exact hx
  apply (isZero_stalk_pull_iff ℓ c _ y i).mpr
  exact (fiber ℓ I.subscheme y).map_isZero ((DerivedCategory.homologyFunctor _ i).map_isZero hz)

end

variable {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]
    {X U : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]

lemma zero_stalk_tensor_trivial {A K : Db ℓ X.left} (ht : TrivialOnCover K) (x : X.left)
    (i : ℤ) (h : IsZero ((stalk ℓ X.left x i).obj A)) :
    IsZero ((stalk ℓ X.left x i).obj (A ⊗ K)) := by
  obtain ⟨Y, _, _, _, p, _, _, _, ⟨e⟩⟩ := TrivialOnCover.exists_over (X := X) ht
  obtain ⟨y, rfl⟩ := p.left.surjective x
  apply (stalkZero_pull_iff ℓ p.left (A ⊗ K) y i).mpr
  exact ((stalk ℓ Y.left y i).mapIso (pullTrivialTensor p A K e)).isZero_iff.mpr
    ((stalkZero_pull_iff ℓ p.left A y i).mp h)

lemma criticalSupport_tensor {A K : Db ℓ X.left} (ht : TrivialOnCover K) :
    criticalSupport (A ⊗ K) ⊆ criticalSupport A :=
  criticalSupport_of_stalk (zero_stalk_tensor_trivial (X := X) ht)

set_option maxHeartbeats 1000000 in
/-- Restriction to an open, twisting there and extending by zero introduce
no new points of equality in the perverse support bound. -/
lemma criticalSupport_openTwist (j : U ⟶ X) [IsOpenImmersion j.left] [QuasiCompact j.left]
    (A : Db ℓ X.left) {K : Db ℓ U.left} (ht : TrivialOnCover K) :
    criticalSupport ((boundedConstructibleLowerShriek ℓ j).obj ((pull ℓ j.left).obj A ⊗ K)) ⊆
      criticalSupport A := by
  let : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  let B := (pull ℓ j.left).obj A ⊗ K
  have r := openExtensionStable ℓ j.left
  refine (criticalSupport_of_iso
    ((boundedConstructibleLowerShriekIsoOpenImmersionLowerShriek ℓ j).app B).symm).trans ?_
  apply criticalSupport_of_stalk
  intro x i h
  by_cases hx : x ∈ Set.range j.left
  · obtain ⟨u, rfl⟩ := hx
    apply (isZero_stalk_pull_iff ℓ j.left _ u i).mpr
    apply ((stalk ℓ U.left u i).mapIso (asIso ((extendPull ℓ j.left r).unit.app B))).isZero_iff.mp
    exact zero_stalk_tensor_trivial (X := U) ht u i ((stalkZero_pull_iff ℓ j.left A u i).mp h)
  · exact zero_extend_outside j.left r B x hx i

end Langlands.Geometry.Perverse.WeightAmplification
