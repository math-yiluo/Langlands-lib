import Langlands.Ngo.Counting.FrobeniusPowers
import Langlands.Ngo.Counting.SchemeTwist
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Density of Frobenius powers and comparison of lisse sheaves on smooth bases -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry ProEtale Scheme.FiniteEtale Filter

namespace Langlands.Ngo.Counting

universe u

variable {k : Type u} [Field k] [Finite k] {S : Scheme.{u}} (p : S ⟶ Spec (.of k))
  [Smooth p] [ConnectedSpace S] (t : Spec (.of (AlgebraicClosure k)) ⟶ S)

theorem twistedPointCondition_of_smooth : TwistedPointCondition p :=
  fun P _ r => hasTwistedPoint_of_smooth p P r

/-- At every finite point one may discard an arbitrary finite initial segment of powers. -/
theorem dense_frobeniusPowerClasses (N : S.finitePoints → ℕ) :
    Dense (frobeniusPowerClasses p t N) :=
  (dense_frobeniusPowerClasses_iff p t N).mpr (twistedPointCondition_of_smooth p)

variable {ℓ : ℕ} [Fact ℓ.Prime] (M : LisseMonodromy ℓ S k) (A B : LisseSheaf ℓ S)

/-- A pointwise tail of the sequence of traces determines semisimplification. -/
theorem common_lisseModel_iff_eventually (hM : M.IsEquivalenceAt t) :
    (∃ D : LisseSheaf ℓ S, LisseModel M t A D ∧ LisseModel M t B D) ↔
      ∀ x, ∀ᶠ m in atTop, lissePointPowerTrace p M A x m = lissePointPowerTrace p M B x m := by
  have h (N : S.finitePoints → ℕ) := common_lisseModel_iff_powerTrace p t N M A B hM
    (twistedPointCondition_of_smooth p)
  constructor
  · intro hd x
    exact (eventually_gt_atTop 0).mono fun m hm => (h (fun _ => 0)).mp hd x m hm
  · intro ht
    choose N hN using fun x => eventually_atTop.1 (ht x)
    exact (h N).mpr fun x m hm => hN x m hm.le

variable [QuasiCompact p]

/-- Monodromy on a smooth connected finite type scheme over a finite field. -/
def smoothMonodromy (p : S ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p]
    (ℓ : ℕ) [Fact ℓ.Prime] : LisseMonodromy ℓ S k := by
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace p
  have : IsRegular S := ⟨Smooth.isRegularLocalRing_stalk p⟩
  exact regularMonodromy ℓ S k

omit [Finite k] in
theorem smoothMonodromy_equivalence : (smoothMonodromy p ℓ).IsEquivalenceAt t := by
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace p
  have : IsRegular S := ⟨Smooth.isRegularLocalRing_stalk p⟩
  exact regularMonodromy_equivalence (ℓ := ℓ) t

theorem smooth_common_lisseModel_iff :
    (∃ D : LisseSheaf ℓ S, LisseModel (smoothMonodromy p ℓ) t A D ∧
      LisseModel (smoothMonodromy p ℓ) t B D) ↔
      ∀ x, ∀ᶠ m in atTop, lissePointPowerTrace p (smoothMonodromy p ℓ) A x m =
        lissePointPowerTrace p (smoothMonodromy p ℓ) B x m :=
  common_lisseModel_iff_eventually p t _ A B (smoothMonodromy_equivalence p t)

theorem smooth_lisseModel_iso_of_eventually {C D : LisseSheaf ℓ S}
    (hC : LisseModel (smoothMonodromy p ℓ) t A C)
    (hD : LisseModel (smoothMonodromy p ℓ) t B D)
    (h : ∀ x, ∀ᶠ m in atTop, lissePointPowerTrace p (smoothMonodromy p ℓ) A x m =
      lissePointPowerTrace p (smoothMonodromy p ℓ) B x m) : Nonempty (C ≅ D) := by
  obtain ⟨E, hA, hB⟩ := (smooth_common_lisseModel_iff p t A B).mpr h
  have hM := smoothMonodromy_equivalence (ℓ := ℓ) p t
  obtain ⟨i⟩ := LisseModel.unique _ _ _ _ _ hM hC hA
  obtain ⟨j⟩ := LisseModel.unique _ _ _ _ _ hM hB hD
  exact ⟨i ≪≫ j⟩

end Langlands.Ngo.Counting
