import Langlands.Covering.KazhdanPatterson.KPSegmentContragredient

/-! # The members of a contragredient genuine segment -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe uF uA uG uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

section Twist

variable {A : Type uA} [CommGroup A] {G : Type uG} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {r : ℕ}
  (ι : A →* G) (p : G →* GeneralLinear r F) (hp : Continuous p)
  (hpι : ∀ a, p (ι a) = 1) (ε : FaithfulCoefficientCharacter A)

/-- The dual of a real determinant-power twist has the opposite real exponent. -/
def kpRealPowerTwistContragredient (s : ℝ) (V : GenuineSmoothRep.{uA, uG, uV} ι ε) :
    ((kpRealPowerTwist ι p hp hpι ε s).obj V).contragredient ≅
      (kpRealPowerTwist ι p hp hpι ε.inverse (-s)).obj V.contragredient := by
  have hχ : (kpRealPowerCharacter p s)⁻¹ = kpRealPowerCharacter p (-s) := by
    ext g
    simp only [kpRealPowerCharacter, MonoidHom.inv_apply, MonoidHom.comp_apply,
      realPowerCharacter_neg]
  apply ObjectProperty.isoMk
  change (V.obj.twist (kpRealPowerCharacter p s)
      (isOpen_ker_kpRealPowerCharacter p hp s)).contragredient ≅
    V.obj.contragredient.twist (kpRealPowerCharacter p (-s))
      (isOpen_ker_kpRealPowerCharacter p hp (-s))
  simpa only [hχ] using V.obj.contragredientTwistIso (kpRealPowerCharacter p s)
    (isOpen_ker_kpRealPowerCharacter p hp s)

/-- Taking duals takes a finite determinant twist to its inverse. -/
theorem IsKPWeaklyEquivalent.contragredient {n : ℕ} (hn : (n : F) ≠ 0)
    {V W : GenuineSmoothRep.{uA, uG, uV} ι ε}
    (h : IsKPWeaklyEquivalent ι p hp hpι n hn ε V W) :
    IsKPWeaklyEquivalent ι p hp hpι n hn ε.inverse V.contragredient W.contragredient := by
  obtain ⟨χ, hχ, ⟨e⟩⟩ := h
  have hinv : ∀ x, χ⁻¹ x ^ n = 1 := fun x => by
    rw [MonoidHom.inv_apply, inv_pow, hχ, inv_one]
  refine ⟨χ⁻¹, hinv, ⟨ObjectProperty.isoMk _ ?_⟩⟩
  let U := (kpDeterminantTwist ι p hp hpι n hn ε χ hχ).obj V
  let E : U.obj ≅ W.obj := (ObjectProperty.ι _).mapIso e
  refine ?_ ≪≫ (SmoothRep.contragredientIso E).symm
  have hchar : (kpDeterminantCharacter p χ)⁻¹ = kpDeterminantCharacter p χ⁻¹ := by
    ext g
    simp only [kpDeterminantCharacter_apply, MonoidHom.inv_apply]
  change V.obj.contragredient.twist (kpDeterminantCharacter p χ⁻¹)
      (isOpen_ker_kpDeterminantCharacter p hp n hn χ⁻¹ hinv) ≅
    (V.obj.twist (kpDeterminantCharacter p χ)
      (isOpen_ker_kpDeterminantCharacter p hp n hn χ hχ)).contragredient
  simpa only [hchar] using (V.obj.contragredientTwistIso (kpDeterminantCharacter p χ)
    (isOpen_ker_kpDeterminantCharacter p hp n hn χ hχ)).symm

end Twist

namespace KPSegment

variable {A : Type uA} [CommGroup A]
  {σ : ∀ r, CentralTwoCocycle (GeneralLinear r F) A}
  {D : ∀ r, LocalSplitData (projection (σ r))} {ε : FaithfulCoefficientCharacter A}
  (Δ : KPSegment.{uF, uA, uV} σ D ε)

/-- At the reversed index of the dual segment, the member is the smooth dual
of the original member. -/
def memberContragredientIso (i : Fin Δ.length) :
    letI := (D Δ.rank).topology
    letI := (D Δ.rank).isTopologicalGroup
    (Δ.member i).contragredient ≅ Δ.contragredient.member i.rev := by
  letI := (D Δ.rank).topology
  letI := (D Δ.rank).isTopologicalGroup
  have hi : ((1 - Δ.start - (Δ.length : ℤ) : ℤ) : ℝ) + (i.rev.val : ℝ) =
      -((Δ.start : ℝ) + (i.val : ℝ)) := by
    have hi' : 1 - Δ.start - (Δ.length : ℤ) + (i.rev.val : ℤ) =
        -(Δ.start + (i.val : ℤ)) := by
      have hil := i.isLt
      change 1 - Δ.start - (Δ.length : ℤ) + ((Δ.length - (i.val + 1) : ℕ) : ℤ) = _
      omega
    exact_mod_cast hi'
  have he : Δ.exponent * (((1 - Δ.start - (Δ.length : ℤ) : ℤ) : ℝ) + (i.rev.val : ℝ)) =
      -(Δ.exponent * ((Δ.start : ℝ) + (i.val : ℝ))) := by
    rw [hi, mul_neg]
  dsimp only [member, contragredient]
  rw [he]
  exact kpRealPowerTwistContragredient (inl (σ Δ.rank)) (projection (σ Δ.rank))
    (D Δ.rank).continuous_projection (projection_inl (σ Δ.rank)) ε _ Δ.base

/-- Each dual of an ascending factor occurs in the corresponding descending
position of the dual segment. -/
def factorsContragredientIso (i : Fin Δ.shape.length) :
    letI : TopologicalSpace (σ (Δ.shape.size i)).Extension := (D (Δ.shape.size i)).topology
    letI : IsTopologicalGroup (σ (Δ.shape.size i)).Extension :=
      (D (Δ.shape.size i)).isTopologicalGroup
    (Δ.factors i).contragredient ≅ Δ.contragredient.factorsDown i := by
  letI : TopologicalSpace (σ Δ.rank).Extension := (D Δ.rank).topology
  letI := (D Δ.rank).isTopologicalGroup
  change (Δ.member i).contragredient ≅ Δ.contragredient.member (Δ.length - 1 - i.val)
  have h : Δ.length - (i.val + 1) = Δ.length - 1 - i.val := by omega
  simpa only [Fin.rev, h] using Δ.memberContragredientIso i

/-- The map on ranked isomorphism classes induced by the smooth dual. -/
def supportClassContragredient :
    (Σ r : ℕ, letI := (D r).topology;
      SmoothRep.IsoClass.{0, max uF uA, uV} ℂ (σ r).Extension) →
    (Σ r : ℕ, letI := (D r).topology;
      SmoothRep.IsoClass.{0, max uF uA, uV} ℂ (σ r).Extension) :=
  fun ⟨r, V⟩ =>
    letI := (D r).topology
    letI := (D r).isTopologicalGroup
    ⟨r, V.contragredient⟩

/-- The support of the dual segment consists of the duals of the members of
the support of the original segment. -/
theorem support_contragredient : Δ.contragredient.support =
    supportClassContragredient (D := D) '' Δ.support := by
  let f := supportClassContragredient (D := D)
  let _ : TopologicalSpace (σ Δ.rank).Extension := (D Δ.rank).topology
  let _ := (D Δ.rank).isTopologicalGroup
  have h (i : Fin Δ.length) :
      f ⟨Δ.rank, (Δ.member i).obj.isoClass⟩ =
        ⟨Δ.contragredient.rank, letI := (D Δ.contragredient.rank).topology
          (Δ.contragredient.member i.rev).obj.isoClass⟩ := by
    apply congrArg (Sigma.mk Δ.rank)
    exact (SmoothRep.isoClass_eq_iff _ _).mpr ⟨(ObjectProperty.ι _).mapIso
      (Δ.memberContragredientIso i)⟩
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    let j : Fin Δ.length := i
    refine ⟨_, ⟨j.rev, rfl⟩, ?_⟩
    change f _ = ⟨Δ.contragredient.rank, letI := (D Δ.contragredient.rank).topology
      (Δ.contragredient.member j).obj.isoClass⟩
    convert h j.rev using 2
    rw [Fin.rev_rev]
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i.rev, (h i).symm⟩

end KPSegment

end Langlands.KazhdanPatterson
