import Langlands.Geometry.Perverse.AffineShriekTests
import Langlands.Geometry.Perverse.GeometricBoundsProof

/-! # The unit for a finite étale cover in the perverse heart -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived

private lemma map_zero_of_unit {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] {F : C ⥤ D} {G : D ⥤ C}
    [F.PreservesZeroMorphisms] (a : F ⊣ G) {T A : C} (i : T ⟶ A)
    (h : i ≫ a.unit.app A = 0) : F.map i = 0 := by
  have e := congrArg (fun g : T ⟶ G.obj (F.obj A) ↦ F.map g ≫ a.counit.app (F.obj A)) h
  rwa [F.map_comp, Category.assoc, a.left_triangle_components, Category.comp_id,
    F.map_zero, zero_comp] at e

section

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y]
    (p : Y ⟶ X)

set_option maxHeartbeats 900000 in
private lemma zero_of_pull_mono [Surjective p] (hp : PreservesHeart ℓ p)
    (hX : HasMiddleCut ℓ X 0) (hY : HasMiddleCut ℓ Y 0)
    {T A : Heart ℓ X} (i : T ⟶ A) [Mono i]
    (hi : (pull ℓ p).map i.hom = 0) : IsZero T := by
  let : Abelian (Heart ℓ X) := (middleTStructure ℓ X hX).abelianHeartFullSubcategory
  let P := restrictHeart ℓ p hp
  have hs : (ShortComplex.cokernelSequence i).ShortExact :=
    .mk' (ShortComplex.cokernelSequence_exact _) (inferInstanceAs (Mono i)) inferInstance
  obtain ⟨δ, hδ⟩ := (heart_shortExact_iff ℓ hX _).mp hs
  have he : (ShortComplex.mk (P.map i) (P.map (cokernel.π i)) (by
      rw [← P.map_comp, cokernel.condition]
      apply ObjectProperty.hom_ext
      exact (pull ℓ p).map_zero _ _)).ShortExact := by
    apply (heart_shortExact_iff ℓ hY _).mpr
    exact ⟨_, (pull ℓ p).map_distinguished (Triangle.mk i.hom (cokernel.π i).hom δ) hδ⟩
  have hm : Mono (P.map i) := he.mono_f
  have heq : P.map i = 0 := ObjectProperty.hom_ext _ hi
  rw [heq] at hm
  have hz : IsZero ((pull ℓ p).obj T.obj) :=
    (isZero_heart_iff ℓ _).mp (IsZero.of_mono_zero (P.obj T) (P.obj A))
  apply (isZero_heart_iff ℓ _).mpr
  apply (isZero_iff_stalks ℓ T.obj).mpr
  intro x n
  obtain ⟨y, rfl⟩ := p.surjective x
  exact (stalkZero_pull_iff ℓ p T.obj y n).mpr ((isZero_iff_stalks ℓ _).mp hz y n)

omit [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y] in
lemma ge_push_integral [IsIntegralHom p] (r : PushStable ℓ p)
    {A : Db ℓ Y} {n : ℤ} (h : ge ℓ Y n A) : ge ℓ X n ((push ℓ p r).obj A) := by
  intro B hB g
  apply ((pullPush ℓ p r).homEquiv B A).symm.injective
  exact (h _ (le_pull_integral ℓ p B _ hB) _).trans (h _ (le_pull_integral ℓ p B _ hB) _).symm

end

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

set_option maxHeartbeats 1200000 in
/-- A perverse object embeds into the finite direct image of its pullback
along a finite étale cover. -/
lemma etaleUnit (p : Y ⟶ X) [IsFinite p.left] [Etale p.left] [Surjective p.left]
    (r : PushStable ℓ p.left) (A : Heart ℓ X.left) :
    ∃ (B : Heart ℓ X.left) (i : A ⟶ B), Mono i ∧
      B.obj = (push ℓ p.left r).obj ((pull ℓ p.left).obj A.obj) := by
  let : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  let := abelianMiddle k (.inl inferInstance) ℓ Fact.out X.left X.hom
  have hX := hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0
  have hY := hasMiddleCut k (.inl inferInstance) ℓ Fact.out Y.left Y.hom 0
  have hp : PreservesHeart ℓ p.left := heart_pull_etale ℓ p
  let B : Heart ℓ X.left := ⟨(push ℓ p.left r).obj ((pull ℓ p.left).obj A.obj),
    affineUpper k (.inl inferInstance) ℓ Fact.out _ _ X.hom p.left r _ 0 (hp A).1,
    ge_push_integral p.left r (hp A).2⟩
  let i : A ⟶ B := ObjectProperty.homMk ((pullPush ℓ p.left r).unit.app A.obj)
  refine ⟨B, i, ?_, rfl⟩
  apply Abelian.mono_of_kernel_ι_eq_zero
  have h : (kernel.ι i).hom ≫ (pullPush ℓ p.left r).unit.app A.obj = 0 :=
    congrArg (fun f : kernel i ⟶ B ↦ f.hom) (kernel.condition i)
  exact (zero_of_pull_mono p.left hp hX hY (kernel.ι i)
    (map_zero_of_unit (pullPush ℓ p.left r) _ h)).eq_of_src _ _

end Langlands.Geometry.Perverse.WeightAmplification
