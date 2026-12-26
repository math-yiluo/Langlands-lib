import Langlands.Endoscopy.TorusLLC.FundamentalEquivalence
import Langlands.Endoscopy.TorusLLC.Reciprocity

/-! # Normalized families and their torus laws -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Cover LocalDuality MW
open scoped _root_.CategoryTheory.MonObj

section Inversion

universe u v

variable {F : Type u} [Field F] {W : Type v} [Group W] [TopologicalSpace W]
  {ρ : W →ₜ* Gal(AlgebraicClosure F/F)}

@[simp] theorem Reciprocity.inv_inv (r : Reciprocity ρ) : r.inv.inv = r := by
  funext E hE
  exact _root_.inv_inv (r E)

variable [TopologicalSpace F]

@[simp] theorem Correspondence.inv_inv (L : Correspondence ρ) : L.inv.inv = L := by
  funext T hT
  exact _root_.inv_inv (L T hT)

/-- Inverting the character and the reciprocity maps preserves normalization. -/
theorem IsNormalizedTorusLLC.inv [CharZero F] {r : Reciprocity ρ} {L : Correspondence ρ}
    (h : IsNormalizedTorusLLC ρ r L) : IsNormalizedTorusLLC ρ r.inv L.inv := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro T hT
    obtain ⟨hs, he, hu⟩ := h.1.1 T hT
    refine ⟨?_, ?_, ?_⟩
    · intro χ
      obtain ⟨z, hz⟩ := hs χ⁻¹
      refine ⟨z, DFunLike.ext _ _ fun x => ?_⟩
      rw [Correspondence.inv_apply, hz]
      exact inv_inv (χ x)
    · intro z z'
      change (L T hT z)⁻¹ = (L T hT z')⁻¹ ↔ _
      rw [← he]
      refine ⟨fun H => DFunLike.ext _ _ fun x => ?_, congrArg Inv.inv⟩
      exact inv_injective (DFunLike.congr_fun H x)
    · intro z
      rw [hu]
      apply forall_congr'
      intro x
      rw [Correspondence.inv_apply, Units.val_inv_eq_inv_val, norm_inv, inv_eq_one]
  · intro T U hT hU f z z' hz x
    rw [Correspondence.inv_apply, Correspondence.inv_apply, h.1.2 T U hT hU f z z' hz x]
  · intro E hE z w
    rw [Correspondence.inv_apply, Reciprocity.inv_apply, map_inv, map_inv, inv_inv]
    exact h.2 E z w

variable [IsTopologicalGroup W]

/-- The inverse data induce the same abelianization up to inversion of the target. -/
theorem IsWeilReciprocity.inv {r : Reciprocity ρ} (hr : IsWeilReciprocity ρ r) :
    IsWeilReciprocity ρ r.inv := by
  intro E hE
  let : TopologicalSpace E := moduleTopology F E
  obtain ⟨hc, hs, hk⟩ := hr E
  have hi : Continuous (fun x : Eˣ => x⁻¹) :=
    Units.continuous_iff.mpr ⟨Units.continuous_coe_inv, Units.continuous_val⟩
  refine ⟨hi.comp hc, ?_, ?_⟩
  · intro x
    obtain ⟨w, hw⟩ := hs x⁻¹
    exact ⟨w, by rw [Reciprocity.inv_apply, hw, inv_inv]⟩
  · rw [← hk]
    ext w
    simp only [MonoidHom.mem_ker, Reciprocity.inv_apply, inv_eq_one]

end Inversion

variable {F : Type} [Field F] [TopologicalSpace F] [CharZero F]
  {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  {ρ : W →ₜ* Gal(AlgebraicClosure F/F)}

/-- A single correspondence on all tori over `F`, with its normalization and uniqueness
for the specified projection and reciprocity maps. -/
structure NormalizedFamily (ρ : W →ₜ* Gal(AlgebraicClosure F/F)) (r : Reciprocity ρ) where
  correspondence : Correspondence ρ
  abelianization : IsWeilReciprocity ρ r
  normalized : IsNormalizedTorusLLC ρ r correspondence
  unique : ∀ L, IsNormalizedTorusLLC ρ r L → L = correspondence

namespace NormalizedFamily

variable {r : Reciprocity ρ}

instance : Subsingleton (NormalizedFamily ρ r) where
  allEq A B := by
    have h := B.unique _ A.normalized
    cases A
    cases B
    cases h
    rfl

variable (A : NormalizedFamily ρ r)
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)

/-- The ordinary correspondence in cocharacter coordinates. -/
theorem ordinary :
    IsOrdinaryTorusLLC (torusAction F (AlgebraicClosure F) T) ρ (A.correspondence T hT) :=
  A.normalized.1.1 T hT

theorem natural (U : CommGroupScheme (Spec (CommRingCat.of F))) (hU : IsTorus U.toGrp)
    (f : T ⟶ U) :
    IsNaturalTorusLLC (torusLatticeHom F (AlgebraicClosure F) f) ρ
      (A.correspondence U hU) (A.correspondence T hT) (pointsHom f) :=
  A.normalized.1.2 T U hT hU f

theorem induced : IsInducedNormalized ρ r A.correspondence := A.normalized.2

/-- The law in algebraic fundamental group coordinates with the same normalization. -/
def law : TorusLaw ρ := toTorusLaw ρ A.correspondence A.normalized.1

theorem law_assign (a : CentralParameters ρ hT.isConnectedReductive_of_fieldSplitting)
    (x : rationalPoints T.toGrp) :
    A.law.assign T hT a x =
      A.correspondence T hT (cocharacterCocycle ρ T hT a) (rationalPointsMulEquiv T x) :=
  toTorusLaw_assign ρ A.correspondence A.normalized.1 T hT a x

theorem law_assign_symm (z : ordinaryCocycles (torusAction F (AlgebraicClosure F) T) ρ)
    (x : TorusPoints F T) :
    A.law.assign T hT ((cocharacterCocycleEquiv ρ T hT).symm z)
      ((rationalPointsMulEquiv T).symm x) = A.correspondence T hT z x :=
  toTorusLaw_assign_symm ρ A.correspondence A.normalized.1 T hT z x

theorem law_surjective (χ : rationalPoints T.toGrp →* ℂˣ)
    (hχ : PointContinuous hT.isConnectedReductive_of_fieldSplitting χ) :
    ∃ a, A.law.assign T hT a = χ :=
  toTorusLaw_surjective ρ A.correspondence A.normalized.1 T hT χ hχ

theorem law_assign_eq_iff (a b : CentralParameters ρ hT.isConnectedReductive_of_fieldSplitting) :
    A.law.assign T hT a = A.law.assign T hT b ↔ SameParameter ρ a b :=
  toTorusLaw_assign_eq_iff ρ A.correspondence A.normalized.1 T hT a b

theorem law_unitary_iff (a : CentralParameters ρ hT.isConnectedReductive_of_fieldSplitting) :
    (∀ x, ‖(A.law.assign T hT a x : ℂ)‖ = 1) ↔ IsBoundedCochain a.val :=
  toTorusLaw_unitary_iff ρ A.correspondence A.normalized.1 T hT a

theorem law_induced (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E]
    (a : CentralParameters ρ (inducedTorus_isTorus E).isConnectedReductive_of_fieldSplitting)
    (w : weilSubgroup ρ E) :
    A.law.assign (inducedTorus E) (inducedTorus_isTorus E) a
      ((rationalPointsMulEquiv (inducedTorus E)).symm ((inducedPointsEquiv E).symm (r E w))) =
      AnalyticDual.character _ (a.val w) (Multiplicative.ofAdd
        (torusToFundamental F (AlgebraicClosure F) (inducedTorus E) (inducedTorus_isTorus E)
          (identityCocharacter E))) :=
  toTorusLaw_induced ρ A.correspondence A.normalized.1 r A.induced E a w

/-- Reverse the reciprocity convention, pointwise on every torus. -/
def opposite : NormalizedFamily ρ r.inv where
  correspondence := A.correspondence.inv
  abelianization := A.abelianization.inv
  normalized := A.normalized.inv
  unique L h := by
    have hn := h.inv
    rw [Reciprocity.inv_inv] at hn
    rw [← A.unique _ hn, Correspondence.inv_inv]

@[simp] theorem opposite_correspondence : A.opposite.correspondence = A.correspondence.inv := rfl

theorem opposite_law_assign (a : CentralParameters ρ hT.isConnectedReductive_of_fieldSplitting)
    (x : rationalPoints T.toGrp) :
    A.opposite.law.assign T hT a x = (A.law.assign T hT a x)⁻¹ := rfl

end NormalizedFamily

end Langlands.Endoscopy.TorusLLC
