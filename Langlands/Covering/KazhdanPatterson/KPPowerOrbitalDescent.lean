import Langlands.Covering.KazhdanPatterson.KPOrbitalEquiv
import Langlands.Covering.KazhdanPatterson.KPIdempotentDescent
import Langlands.HarmonicAnalysis.UnitConjugation.SemisimpleElementCentralizer

/-! # Normalized orbital descent from a semisimple power centralizer -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis UnitConjugation UnitConjugation.IdempotentCentralizer
open Module _root_.Polynomial

variable {F A : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  [TopologicalSpace A] [IsModuleTopology F A]

/-- Simultaneous descent between embedded subalgebras, retaining semisimplicity
of the target for further descent. The unit groups carry their Borel structures. -/
def KPEmbeddedDescent (S T : Subalgebra F A) : Prop :=
  letI : IsModuleTopology F S := UnitConjugation.isModuleTopology_submodule S.toSubmodule
  letI : IsModuleTopology F T := UnitConjugation.isModuleTopology_submodule T.toSubmodule
  letI : IsTopologicalRing S := IsModuleTopology.isTopologicalRing F S
  letI : IsTopologicalRing T := IsModuleTopology.isTopologicalRing F T
  letI : MeasurableSpace Sˣ := borel _
  letI : BorelSpace Sˣ := ⟨rfl⟩
  letI : MeasurableSpace Tˣ := borel _
  letI : BorelSpace Tˣ := ⟨rfl⟩
  IsSemisimpleRing T ∧ ∃ h : T ≤ S, KPOrbitalDescent (Subalgebra.inclusion h)

theorem KPEmbeddedDescent.refl (S : Subalgebra F A) [IsSemisimpleRing S] :
    KPEmbeddedDescent S S := by
  let : IsModuleTopology F S := UnitConjugation.isModuleTopology_submodule S.toSubmodule
  let : IsTopologicalRing S := IsModuleTopology.isTopologicalRing F S
  let : MeasurableSpace Sˣ := borel _
  let : BorelSpace Sˣ := ⟨rfl⟩
  exact ⟨inferInstance, le_rfl, kpOrbitalDescent_equiv (AlgEquiv.refl : S ≃ₐ[F] S)⟩

variable [CharZero F]

theorem KPEmbeddedDescent.step {S T : Subalgebra F A} (a : T) (ha : IsIdempotentElem a)
    (h : KPEmbeddedDescent S T) : KPEmbeddedDescent S (kpCentralizerStep T a) := by
  let U := kpCentralizerStep T a
  let M := Subalgebra.centralizer F ({a} : Set T)
  let : IsModuleTopology F S := UnitConjugation.isModuleTopology_submodule S.toSubmodule
  let : IsModuleTopology F T := UnitConjugation.isModuleTopology_submodule T.toSubmodule
  let : IsModuleTopology F U := UnitConjugation.isModuleTopology_submodule U.toSubmodule
  let : IsModuleTopology F M := UnitConjugation.isModuleTopology_submodule M.toSubmodule
  let : IsTopologicalRing S := IsModuleTopology.isTopologicalRing F S
  let : IsTopologicalRing T := IsModuleTopology.isTopologicalRing F T
  let : IsTopologicalRing U := IsModuleTopology.isTopologicalRing F U
  let : IsTopologicalRing M := IsModuleTopology.isTopologicalRing F M
  let : MeasurableSpace Sˣ := borel _
  let : BorelSpace Sˣ := ⟨rfl⟩
  let : MeasurableSpace Tˣ := borel _
  let : BorelSpace Tˣ := ⟨rfl⟩
  let : MeasurableSpace Uˣ := borel _
  let : BorelSpace Uˣ := ⟨rfl⟩
  let : MeasurableSpace Mˣ := borel _
  let : BorelSpace Mˣ := ⟨rfl⟩
  obtain ⟨hT, hle, ht⟩ := h
  have : IsSemisimpleRing M := isSemisimpleRing_centralizer F ha
  let E : M ≃ₐ[F] U := kpCentralizerStepEquiv T a
  have hu : IsSemisimpleRing U := E.toRingEquiv.isSemisimpleRing
  have hm : KPOrbitalDescent M.val := kpOrbitalDescent_idempotent (F := F) ha
  have he := kpOrbitalDescent_equiv E.symm
  have hUS : U ≤ S := le_trans inf_le_left hle
  have heq : Subalgebra.inclusion hUS =
      ((Subalgebra.inclusion hle).comp M.val).comp E.symm.toAlgHom := by
    ext x; rfl
  refine ⟨hu, hUS, ?_⟩
  rw [heq]
  exact (ht.comp hm).comp he

variable {M : Type*} [AddCommGroup M] [Module F M] [FiniteDimensional F M]
  [TopologicalSpace (End F M)] [IsModuleTopology F (End F M)] {n r : ℕ} {c : ℤ} {ζ : F}

/-- Descend normalized Lie algebra orbital integrals from the centralizer of the
semisimple power to that of the root, using one test transformation for all
regular elements of the power centralizer lying in the smaller algebra. -/
theorem kpPowerOrbitalDescent (h : KPMezoAssumptionOne n r c) (hr : finrank F M ≤ r)
    (hζ : IsPrimitiveRoot ζ n) (hn : (n : F) ≠ 0) (x : (End F M)ˣ)
    (hs : ((x : End F M) ^ n).IsSemisimple) :
    KPEmbeddedDescent (Subalgebra.centralizer F ({(x : End F M) ^ n} : Set (End F M)))
      (Subalgebra.centralizer F ({(x : End F M)} : Set (End F M))) := by
  let y := (x : End F M) ^ n
  have hy : (_root_.Algebra.lmul F (End F M) y).IsSemisimple := by
    apply End.isSemisimple_of_squarefree_aeval_eq_zero hs.minpoly_squarefree
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  have : IsSemisimpleRing (End F M) := IsSemisimpleRing.moduleEnd F M
  have : IsSemisimpleRing (Subalgebra.centralizer F ({y} : Set (End F M))) :=
    isSemisimpleRing_centralizer_of_isSemisimple hy
  exact kpPowerCentralizer_induction h hr hζ hn x hs (KPEmbeddedDescent _)
    (KPEmbeddedDescent.refl _) (fun _ a ha ht => ht.step a ha)

end Langlands.KazhdanPatterson
