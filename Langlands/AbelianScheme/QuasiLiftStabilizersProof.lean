import Langlands.AbelianScheme.QuasiLiftStabilizers
import Langlands.AbelianScheme.MultiplicationIsogenyProof
import Langlands.GroupScheme.FieldSeparatedProof

/-! # Finiteness of stabilizers for the induced abelian action -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Langlands.GroupScheme.ActionStabilizer

variable {S : Scheme.{u}} {P H : GroupScheme S} {X : Over S}
  (b : SchemeAction P X) (f : H ⟶ P)

/-- The map on stabilizers induced by restriction of the acting group. -/
def restrictMap : stab (b.restrict f) ⟶ stab b :=
  stabLift b (stabGroup (b.restrict f) ≫ f.hom.hom) (stabProj (b.restrict f)) (by
    rw [← b.restrict_act, act_stabGroup_stabProj])

lemma restrictMap_proj : restrictMap b f ≫ stabProj b = stabProj (b.restrict f) :=
  stabLift_stabProj _ _ _ _

lemma restrictMap_group : restrictMap b f ≫ stabGroup b = stabGroup (b.restrict f) ≫ f.hom.hom :=
  stabLift_stabGroup _ _ _ _

/-- A stabilizer for the restricted action is the inverse image of the original
stabilizer, as an object over the base. -/
lemma isPullback_restrictMap :
    IsPullback (stabGroup (b.restrict f)) (restrictMap b f) f.hom.hom (stabGroup b) := by
  have hw := (restrictMap_group b f).symm
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw (fun s =>
    stabLift (b.restrict f) s.fst (s.snd ≫ stabProj b) ?_) ?_ ?_ ?_⟩⟩
  · rw [b.restrict_act, s.condition, ← b.naturality, act_stabGroup_stabProj]
  · intro s
    exact stabLift_stabGroup _ _ _ _
  · intro s
    apply stab_hom_ext b
    · rw [Category.assoc, restrictMap_group, ← Category.assoc, stabLift_stabGroup, s.condition]
    · rw [Category.assoc, restrictMap_proj, stabLift_stabProj]
  · intro s m hm hn
    apply stab_hom_ext (b.restrict f)
    · rw [hm, stabLift_stabGroup]
    · rw [stabLift_stabProj, ← hn, Category.assoc, restrictMap_proj]

/-- Restriction along an affine homomorphism preserves affine geometric stabilizers. -/
lemma affine_restrict (hf : IsAffineHom f.hom.hom.left) (hb : b.HasAffineStabilizers) :
    (b.restrict f).HasAffineStabilizers := by
  have h : IsAffineHom (restrictMap b f).left :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      ((isPullback_restrictMap b f).map (Over.forget S)) hf
  intro K _ _ x
  let p := (stabProj (b.restrict f)).left
  let q := (stabProj b).left
  let i := (restrictMap b f).left
  have hi : i ≫ q = p := congrArg (fun u => u.left) (restrictMap_proj b f)
  let j : pullback p x ⟶ pullback q x := pullback.lift (pullback.fst p x ≫ i)
    (pullback.snd p x) (by rw [Category.assoc, hi, pullback.condition])
  have sq : IsPullback (pullback.fst p x) j i (pullback.fst q x) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback q x)
    rw [show j ≫ pullback.snd q x = pullback.snd p x from pullback.lift_snd _ _ _, hi]
    exact IsPullback.of_hasPullback p x
  have : IsAffine (pullback q x) := hb K x
  have : IsAffineHom j := MorphismProperty.of_isPullback (P := @IsAffineHom) sq h
  exact isAffine_of_isAffineHom j

/-- Affine geometric stabilizers of a proper group scheme are finite. -/
lemma finite_of_proper [IsProper P.X.hom] (hb : b.HasAffineStabilizers) :
    b.HasFiniteStabilizers := by
  intro K _ _ x
  have : IsAffine (pullback (stabProj b).left x) := hb K x
  refine IsFinite.iff_isProper_and_isAffineHom.mpr ⟨?_, inferInstance⟩
  have : IsClosedImmersion (fibreIncl b x) := isClosedImmersion_fibreIncl b x
  rw [← show fibreIncl b x ≫ pullback.snd _ _ = pullback.snd (stabProj b).left x from
    pullback.lift_snd _ _ _]
  infer_instance

end Langlands.GroupScheme.ActionStabilizer

namespace Langlands.AbelianScheme

open GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj CategoryTheory.Obj

/-- A lift of positive multiplication on an abelian variety through a group scheme
over the ground field is finite. -/
lemma finite_quasiLift {k : Type u} [Field k] (P : CommGroupScheme (Spec (.of k)))
    (A : AbelianScheme (Spec (.of k))) (q : P ⟶ A.toCommGroupScheme)
    (N : ℕ) (a : A.toCommGroupScheme ⟶ P) (hn : 0 < N)
    (ha : a ≫ q = N • 𝟙 A.toCommGroupScheme) : IsFinite (CommGroupScheme.hom a) := by
  have : IsFinite (CommGroupScheme.hom a ≫ CommGroupScheme.hom q) := by
    rw [← CommGroupScheme.hom_comp, ha]
    have eq : CommGroupScheme.groupHom (N • 𝟙 A.toCommGroupScheme) =
        GroupScheme.multiplication A.toGrp (N : ℤ) := by
      change (𝟙 A.toGrp) ^ N = (𝟙 A.toGrp) ^ (N : ℤ)
      rw [zpow_natCast]
    change IsFinite (CommGroupScheme.groupHom (N • 𝟙 A.toCommGroupScheme)).hom.hom.left
    rw [eq]
    exact (GroupScheme.multiplicationIsogeny _ A.toGrp A.smooth A.proper
      A.geometricallyConnected (N : ℤ) (by omega)).1
  have : IsSeparated (CommGroupScheme.hom q ≫ A.X.hom) := by
    rw [Over.w]
    exact GroupScheme.fieldSeparated k P.toGrp
  have : IsSeparated (CommGroupScheme.hom q) := IsSeparated.of_comp _ A.X.hom
  exact IsFinite.of_comp _ (CommGroupScheme.hom q)

/-- A quasi-lift is finite and gives finite geometric stabilizers on restriction
of any action with affine geometric stabilizers. -/
theorem quasiLiftStabilizers : QuasiLiftStabilizersStatement.{u} := by
  intro k _ P A q N a hn ha
  have h := finite_quasiLift P A q N a hn ha
  refine ⟨h, ?_⟩
  intro X b hb
  exact finite_of_proper _ (affine_restrict b (CommGroupScheme.groupHom a)
    (IsFinite.iff_isProper_and_isAffineHom.mp h).2 hb)

end Langlands.AbelianScheme
