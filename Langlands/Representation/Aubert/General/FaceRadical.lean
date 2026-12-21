import Langlands.Representation.Aubert.General.JacquetStages

/-! # Successive coinvariants for conjugated Levi faces -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
open CategoryTheory
universe uG uV

namespace Langlands.Aubert.General.FaceStage
open Jacquet.Localization SmoothRep

variable {G B : Type uG} [Group G] [Group B] [TopologicalSpace G] [TopologicalSpace B]
  [LocallyCompactSpace G] [NonarchimedeanGroup G] [IsTopologicalGroup B]
  {Q M N : Subgroup G} (h : IsSemidirectDecomposition Q M N) (hc : IsClosed (N : Set G))
  (b : B ≃ₜ* M) (n : G) (V : Subgroup B) (W : Subgroup G)

/-- The conjugated subgroup is the product of the inner subgroup and the coarse radical. -/
def IsProduct (N : Subgroup G) (b : B ≃ₜ* M) (n : G) (V : Subgroup B) (W : Subgroup G) : Prop :=
  ∀ x : G, n⁻¹ * x * n ∈ W ↔ ∃ v : V, ∃ u : N, x = (b v : G) * u

/-- The normalized coarse Jacquet functor in the chosen Levi coordinates. -/
abbrev coarseJacquet : SmoothRep.{0,uG,uV} ℂ G ⥤ SmoothRep.{0,uG,uV} ℂ B :=
  jacquetFunctor h hc ⋙ pullbackFunctor b

variable (hV : IsLimitOfCompactSubgroups V) (hw : IsProduct N b n V W)
  (A : SmoothRep.{0,uG,uV} ℂ G)

local notation "X" => Functor.obj (coarseJacquet h hc b) A

/-- Projection onto the two successive coinvariant quotients. -/
def doubleClass : A →ₗ[ℂ] Coinvariants (X).representation V 1 :=
  mk (X).representation V 1 ∘ₗ mk A.representation N 1

omit [IsTopologicalGroup B] in
theorem doubleClass_surjective : Function.Surjective (doubleClass h hc b V A) :=
  (mk_surjective (X).representation V 1).comp (mk_surjective A.representation N 1)

omit [IsTopologicalGroup B] [LocallyCompactSpace G] [NonarchimedeanGroup G] in
private theorem mk_mul (x y : G) (hx : x ∈ W) (a : A) :
    mk A.representation W 1 (A.representation (x * y) a) =
    mk A.representation W 1 (A.representation y a) := by
  rw [map_mul, Module.End.mul_apply]
  simpa using mk_apply_subgroup A.representation W 1 ⟨x, hx⟩ (A.representation y a)

include hV in
private theorem coarse_action (v : V) (a : A) :
    (X).representation v (mk A.representation N 1 a) =
      mk A.representation N 1 (A.representation (b v : G) a) := by
  let χ := HaarModulus.closedRestrictCharacter N hc M h.levi_le_normalizer
  have hχ : IsOpen ((χ.comp b.toMonoidHom).ker : Set B) :=
    (HaarModulus.isOpen_ker_closedRestrictCharacter N hc M h.levi_le_normalizer).preimage b.continuous
  have he : HaarModulus.closedInverseHalfCharacter N hc M h.levi_le_normalizer (b v) = 1 := by
    apply (Jacquet.inverseHalfCharacter_eq_one _ _).mpr
    exact positiveCharacter_eq_one_on_compactLimit _ hχ V hV v
  change ((HaarModulus.closedInverseHalfCharacter N hc M h.levi_le_normalizer (b v) : ℂˣ) : ℂ) •
    mk A.representation N 1 (A.representation (b v : G) a) = _
  rw [he, Units.val_one, one_smul]

include hw in
omit [IsTopologicalGroup B] [LocallyCompactSpace G] [NonarchimedeanGroup G] in
private theorem coarse_le (u : N) : n⁻¹ * (u : G) * n ∈ W :=
  (hw _).mpr ⟨1, u, by simp⟩

include hw in
omit [IsTopologicalGroup B] [LocallyCompactSpace G] [NonarchimedeanGroup G] in
private theorem inner_le (v : V) : n⁻¹ * (b v : G) * n ∈ W :=
  (hw _).mpr ⟨v, 1, by simp⟩

/-- The first quotient suffices to take the translated class in the fine radical. -/
private def firstCollapse : Coinvariants A.representation N 1 →ₗ[ℂ] Coinvariants A.representation W 1 := by
  refine lift A.representation N 1 (mk A.representation W 1 ∘ₗ A.representation n⁻¹) ?_
  intro u a
  simp only [LinearMap.comp_apply, MonoidHom.one_apply, Units.val_one, one_smul]
  rw [← Module.End.mul_apply, ← map_mul,
    show n⁻¹ * (u : G) = (n⁻¹ * (u : G) * n) * n⁻¹ by group]
  exact mk_mul W A _ _ (coarse_le b n V W hw u) a

/-- Translate a double class by the inverse lift and take its fine class. -/
def collapse : Coinvariants (X).representation V 1 →ₗ[ℂ] Coinvariants A.representation W 1 := by
  refine lift (X).representation V 1 (firstCollapse b n V W hw A) ?_
  intro v x
  obtain ⟨a, rfl⟩ := mk_surjective A.representation N 1 x
  rw [coarse_action h hc b V hV A v a, MonoidHom.one_apply, Units.val_one, one_smul]
  change mk A.representation W 1 (A.representation n⁻¹ (A.representation (b v : G) a)) =
    mk A.representation W 1 (A.representation n⁻¹ a)
  rw [← Module.End.mul_apply, ← map_mul,
    show n⁻¹ * (b v : G) = (n⁻¹ * (b v : G) * n) * n⁻¹ by group]
  exact mk_mul W A _ _ (inner_le b n V W hw v) a

theorem collapse_doubleClass (a : A) :
    collapse h hc b n V W hV hw A (doubleClass h hc b V A a) =
      mk A.representation W 1 (A.representation n⁻¹ a) := rfl

/-- The reverse translation into the iterated quotient. -/
def expand : Coinvariants A.representation W 1 →ₗ[ℂ] Coinvariants (X).representation V 1 := by
  refine lift A.representation W 1 (doubleClass h hc b V A ∘ₗ A.representation n) ?_
  intro w a
  obtain ⟨v, u, he⟩ := (hw (n * (w : G) * n⁻¹)).mp (by simp [mul_assoc])
  simp only [LinearMap.comp_apply, MonoidHom.one_apply, Units.val_one, one_smul]
  rw [← Module.End.mul_apply, ← map_mul,
    show n * (w : G) = (b v : G) * (u : G) * n by rw [← he]; group,
    map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply]
  change mk (X).representation V 1 (mk A.representation N 1 (A.representation (b v : G)
    (A.representation u (A.representation n a)))) =
    mk (X).representation V 1 (mk A.representation N 1 (A.representation n a))
  rw [← coarse_action h hc b V hV A v, mk_apply_subgroup, mk_apply_subgroup]
  simp

/-- The fine class space is canonically identified with successive quotients
once the conjugating lift and Levi coordinates have been fixed. -/
def collapseEquiv : Coinvariants (X).representation V 1 ≃ₗ[ℂ] Coinvariants A.representation W 1 :=
  LinearEquiv.ofLinearMap (collapse h hc b n V W hV hw A) (expand h hc b n V W hV hw A)
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨a, rfl⟩ := mk_surjective A.representation W 1 x
      change mk A.representation W 1 (A.representation n⁻¹ (A.representation n a)) = _
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      rfl)
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨a, rfl⟩ := doubleClass_surjective h hc b V A x
      change doubleClass h hc b V A (A.representation n (A.representation n⁻¹ a)) = _
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      rfl)

end Langlands.Aubert.General.FaceStage
