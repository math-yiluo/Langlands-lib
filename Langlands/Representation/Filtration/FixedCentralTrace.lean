import Langlands.Representation.Filtration.ObjectDefinitions
import Langlands.Representation.Jacquet.StableCompressionPropagation
import Langlands.Representation.Smooth.Transfer.SubquotientProof
import Langlands.Representation.Compact.CharZeroAverage
import Langlands.LinearAlgebra.PositiveTraceForms

/-! # Central traces on compact open invariants of filtered representations -/

noncomputable section
set_option autoImplicit false
namespace Langlands
open _root_.CategoryTheory

variable {G : Type*} [Group G] {V W U : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]

/-- Restriction of the action of a central element to subgroup invariants. -/
def fixedCentralEnd (ρ : Representation ℂ G V) (L : Subgroup G) (z : Subgroup.center G) :
    Module.End ℂ (fixedVectors ρ L) :=
  (ρ z.val).restrict (by
    intro v hv k
    change ρ k.val (ρ z.val v) = ρ z.val v
    rw [← Module.End.mul_apply, ← map_mul, Subgroup.mem_center_iff.mp z.property k.val,
      map_mul, Module.End.mul_apply, show ρ k.val v = v from hv k])

theorem trace_fixedCentralEnd_equiv {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : ρ.Equiv σ) (L : Subgroup G) (z : Subgroup.center G) :
    LinearMap.trace ℂ _ (fixedCentralEnd ρ L z) = LinearMap.trace ℂ _ (fixedCentralEnd σ L z) := by
  let E := fixedVectorsEquiv e L
  have h : fixedCentralEnd σ L z = E.conj (fixedCentralEnd ρ L z) := by
    apply LinearMap.ext
    intro v
    rw [LinearEquiv.conj_apply_apply]
    apply Subtype.ext
    change σ z.val v.val = e.toIntertwiningMap (ρ z.val (e.symm v.val))
    rw [e.toIntertwiningMap.isIntertwining]
    change _ = σ z.val (e (e.symm v.val))
    rw [e.apply_symm_apply]
  rw [h, LinearMap.trace_conj']

theorem trace_fixedCentralEnd_scalar (ρ : Representation ℂ G V) (L : Subgroup G)
    [FiniteDimensional ℂ (fixedVectors ρ L)]
    (z : Subgroup.center G) (c : ℂ) (h : ∀ v, ρ z.val v = c • v) :
    LinearMap.trace ℂ _ (fixedCentralEnd ρ L z) = c * Module.finrank ℂ (fixedVectors ρ L) := by
  have he : fixedCentralEnd ρ L z = c • LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (h v.val)
  rw [he, map_smul, LinearMap.trace_id, smul_eq_mul]

variable [TopologicalSpace G] [IsTopologicalGroup G]
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G))

include hK in
/-- Additivity along a short exact sequence. Only the middle term requires
an explicit smoothness and fixed dimension hypothesis. -/
theorem trace_fixedCentralEnd_exact {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    {τ : Representation ℂ G U} (hσ : IsSmooth σ) [FiniteDimensional ℂ (fixedVectors σ K.toSubgroup)]
    (f : ρ.IntertwiningMap σ) (g : σ.IntertwiningMap τ) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hex : LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap)
    (z : Subgroup.center G) :
    LinearMap.trace ℂ _ (fixedCentralEnd σ K.toSubgroup z) =
    LinearMap.trace ℂ _ (fixedCentralEnd ρ K.toSubgroup z) +
    LinearMap.trace ℂ _ (fixedCentralEnd τ K.toSubgroup z) := by
  let i := fixedVectorsMap f K.toSubgroup
  let p := fixedVectorsMap g K.toSubgroup
  have hi : Function.Injective i := fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))
  have hp : Function.Surjective p := Compact.CharZero.fixedVectorMap_surjective σ τ hσ
    (isSmooth_of_surjective g hg hσ) K hK g hg
  have he := Jacquet.fixedVectorsMap_range_eq_ker (isSmooth_of_injective f hf hσ) hσ K hK f g hex
  have := Module.Finite.of_injective i hi
  have := Module.Finite.of_surjective p hp
  apply PositiveTraceForms.trace_eq_add_of_exact i p hi hp he
  · apply LinearMap.ext
    intro v
    apply Subtype.ext
    change σ z.val (f v.val) = f (ρ z.val v.val)
    rw [f.isIntertwining]
  · apply LinearMap.ext
    intro v
    apply Subtype.ext
    change g (σ z.val v.val) = τ z.val (g v.val)
    rw [g.isIntertwining]

include hK in
/-- A central element has trace on compact open invariants equal to the sum
of the traces on invariants of the actual successive quotients. -/
theorem ObjectRepFiltration.trace_fixedCentralEnd {A : Rep ℂ G} {m : ℕ}
    (s : ObjectRepFiltration A m) (hA : IsSmooth A.ρ)
    [FiniteDimensional ℂ (fixedVectors A.ρ K.toSubgroup)] (z : Subgroup.center G) :
    LinearMap.trace ℂ _ (fixedCentralEnd A.ρ K.toSubgroup z) =
    ∑ i : Fin m, LinearMap.trace ℂ _ (fixedCentralEnd (s.gradedRepresentation i).ρ K.toSubgroup z) := by
  let d (i : Fin (m+1)) := LinearMap.trace ℂ _
    (fixedCentralEnd (s.subrepresentation i).toRepresentation K.toSubgroup z)
  have hz : d 0 = 0 := by
    dsimp only [d]
    rw [s.subrepresentation_zero]
    let : Subsingleton (⊥ : Subrepresentation A.ρ).toSubmodule :=
      inferInstanceAs (Subsingleton (⊥ : Submodule ℂ A))
    rw [Subsingleton.elim (fixedCentralEnd _ _ _) 0, map_zero]
  have ht : d (Fin.last m) = LinearMap.trace ℂ _ (fixedCentralEnd A.ρ K.toSubgroup z) := by
    dsimp only [d]
    rw [s.subrepresentation_last]
    let e : (⊤ : Subrepresentation A.ρ).toRepresentation.Equiv A.ρ :=
      Representation.Equiv.mk Submodule.topEquiv (fun _ => rfl)
    exact trace_fixedCentralEnd_equiv e _ _
  have hstep (i : Fin m) : d i.succ = d i.castSucc +
      LinearMap.trace ℂ _ (fixedCentralEnd (s.gradedRepresentation i).ρ K.toSubgroup z) := by
    let C := s.subrepresentation i.castSucc
    let D := s.subrepresentation i.succ
    have hCD : C ≤ D := s.monotone_subrepresentation (Nat.le_succ i.val)
    let f : C.toRepresentation.IntertwiningMap D.toRepresentation :=
      ⟨Submodule.inclusion hCD, fun _ => rfl⟩
    let q := (s.gradedProjection i).hom
    let L := (s.step i.castSucc).lowerInUpper (s.step i.succ) (Discrete.mk PUnit.unit)
    have hex : LinearMap.range f.toLinearMap = LinearMap.ker q.toLinearMap := by
      apply Submodule.ext
      intro v
      rw [LinearMap.mem_range, LinearMap.mem_ker]
      change (∃ w : C.toSubmodule, Submodule.inclusion hCD w = v) ↔
        (Submodule.Quotient.mk v : _ ⧸ L.toSubmodule) = 0
      exact ⟨fun ⟨w, hw⟩ => (Submodule.Quotient.mk_eq_zero L.toSubmodule).mpr (hw ▸ w.property),
        fun hv => ⟨⟨v.val, (Submodule.Quotient.mk_eq_zero L.toSubmodule).mp hv⟩, rfl⟩⟩
    let j : D.toRepresentation.IntertwiningMap A.ρ := ⟨D.toSubmodule.subtype, fun _ => rfl⟩
    have hD := isSmooth_of_injective j Subtype.val_injective hA
    have : FiniteDimensional ℂ (fixedVectors D.toRepresentation K.toSubgroup) :=
      Module.Finite.of_injective (fixedVectorsMap j K.toSubgroup) (by
        intro x y h
        have he := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext he))
    exact trace_fixedCentralEnd_exact K hK hD f q (Submodule.inclusion_injective hCD)
      (s.gradedProjection_surjective i) hex z
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hstep i)
  rw [Finset.sum_add_distrib] at hs
  have hc := (Fin.sum_univ_succ d).symm.trans (Fin.sum_univ_castSucc d)
  rw [hz, zero_add, hs, ht] at hc
  exact (add_left_cancel hc).symm

end Langlands
