import Langlands.Representation.Filtration.CentralCharacterSplitting
import Langlands.Representation.Filtration.CentralEigenspaceSingleGrade

/-! # A direct summand for one isolated scalar central character -/

noncomputable section

open Polynomial

namespace Langlands.CentralCharacterSplitting

open CentralEigenspaceSplitting

universe uK uG uV

variable {k : Type uK} [Field k] {G : Type uG} [Group G]
  {A : Rep.{uV} k G} {n : ℕ}

private theorem exists_separating_at [Infinite k] (χ : Fin n → Subgroup.center G →* kˣ)
    (i : Fin n) (hχ : ∀ j, j ≠ i → χ j ≠ χ i) :
    ∃ t : Subgroup.center G →₀ k, ∀ j, j ≠ i →
      characterValue (χ j) t ≠ characterValue (χ i) t := by
  let f (j : {j : Fin n // j ≠ i}) := characterValue (χ j.val) - characterValue (χ i)
  have hf : ∀ j, ∃ t, f j t ≠ 0 := by
    intro j
    obtain ⟨z, hz⟩ := DFunLike.ne_iff.mp (hχ j.val j.property)
    refine ⟨Finsupp.single z 1, ?_⟩
    simpa [f, characterValue, sub_ne_zero, Units.val_inj] using hz
  obtain ⟨t, ht⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f hf
  exact ⟨t, fun j hj => sub_ne_zero.mp (ht ⟨j, hj⟩)⟩

private theorem commute_centralAlgebra_action (D : Module.End k A)
    (hD : ∀ z : Subgroup.center G, Commute D (A.ρ (z : G))) (t : Subgroup.center G →₀ k) :
    Commute D (A.ρ.asAlgebraHom (centralAlgebra t)) := by
  induction t using Finsupp.induction_linear with
  | zero => simp
  | add t u ht hu => simpa only [map_add] using ht.add_right hu
  | single z a =>
      change Commute D (A.ρ.asAlgebraHom (centralAlgebra (Finsupp.single z a)))
      simp only [centralAlgebra, Finsupp.linearCombination_single, map_smul,
        Representation.asAlgebraHom_of]
      change D * (a • A.ρ (z : G)) = (a • A.ρ (z : G)) * D
      rw [mul_smul_comm, smul_mul_assoc, (hD z).eq]

/-- The scalar-character space for the selected grade is equivalent to that
grade and admits a projection commuting with all linear maps that commute with
the center. Distinctness is required only against the selected character. -/
def SingleCentralCharacterSummandStatement [Infinite k] (s : ObjectRepFiltration A n)
    (χ : Fin n → Subgroup.center G →* kˣ) (i : Fin n) : Prop :=
  (∀ j, j ≠ i → χ j ≠ χ i) →
  (∀ (j : Fin n) (z : Subgroup.center G) (v : s.gradedRepresentation j),
    (s.gradedRepresentation j).ρ (z : G) v = (χ j z : k) • v) →
  let S := centralCharacterSpace A.ρ (χ i) 1
  Nonempty (S.toRepresentation.Equiv (s.gradedRepresentation i).ρ) ∧
  ∃ P : A.ρ.IntertwiningMap A.ρ,
    (∀ v, P v ∈ S) ∧ (∀ v, v ∈ S → P v = v) ∧
    ∀ D : Module.End k A,
      (∀ z : Subgroup.center G, Commute D (A.ρ (z : G))) → Commute D P.toLinearMap

set_option maxHeartbeats 2500000 in
theorem singleCentralCharacterSummand [Infinite k] (s : ObjectRepFiltration A n)
    (χ : Fin n → Subgroup.center G →* kˣ) (i : Fin n) :
    SingleCentralCharacterSummandStatement s χ i := by
  intro hχ hgr
  obtain ⟨t, ht⟩ := exists_separating_at χ i hχ
  let B := Rep.of (algebraRepresentation A.ρ)
  let sb := algebraFiltration s
  let z := centralAlgebra t
  let hz : ∀ x, z * x = x * z := centralAlgebra_commute t
  let c : Fin n → k := fun j => characterValue (χ j) t
  have hg (j : Fin n) (v : sb.gradedRepresentation j) :
      (sb.gradedRepresentation j).ρ z v = c j • v :=
    (algebraFiltration_graded_action s j z v).trans
      (centralAlgebra_acts_scalar _ (χ j) v (fun a => hgr j a v) t)
  let E := eigenSubrep B.ρ z hz (c i)
  let S : Subrepresentation A.ρ :=
    { toSubmodule := E.toSubmodule
      apply_mem_toSubmodule g v hv := by
        have hw := E.apply_mem_toSubmodule (MonoidAlgebra.of k G g) hv
        change A.ρ.asAlgebraHom (MonoidAlgebra.of k G g) v ∈ E.toSubmodule at hw
        rwa [Representation.asAlgebraHom_of] at hw }
  let qAlg := eigenEquivGraded_of_uniqueScalar c i ht sb z hz hg
  let q : S.toRepresentation.IntertwiningMap (s.gradedRepresentation i).ρ :=
    { toLinearMap := qAlg.toLinearEquiv.toLinearMap
      isIntertwining' g := by
        ext v
        let x := MonoidAlgebra.of k G g
        have hleft : E.toRepresentation x v = S.toRepresentation g v := by
          apply Subtype.ext
          change A.ρ.asAlgebraHom (MonoidAlgebra.of k G g) v = A.ρ g v
          rw [Representation.asAlgebraHom_of]
        have hw := Representation.IntertwiningMap.isIntertwining _ _ qAlg.toIntertwiningMap x v
        change qAlg (E.toRepresentation x v) =
          ((algebraFiltration s).gradedRepresentation i).ρ x (qAlg v) at hw
        have hright : ((algebraFiltration s).gradedRepresentation i).ρ x (qAlg v) =
            (s.gradedRepresentation i).ρ g (qAlg v) :=
          (algebraFiltration_graded_action s i x (qAlg v)).trans (by
            change (s.gradedRepresentation i).ρ.asAlgebraHom (MonoidAlgebra.of k G g) (qAlg v) = _
            rw [Representation.asAlgebraHom_of])
        rw [hleft] at hw
        exact hw.trans hright }
  have hq : Function.Bijective q := qAlg.toLinearEquiv.bijective
  have hS : S = centralCharacterSpace A.ρ (χ i) 1 := by
    apply le_antisymm
    · intro v hv
      rw [mem_centralCharacterSpace_one]
      intro a
      let w : S.toSubmodule := ⟨v, hv⟩
      have hw : S.toRepresentation (a : G) w = (χ i a : k) • w := by
        apply hq.1
        rw [q.isIntertwining, map_smul, hgr]
      exact congrArg Subtype.val hw
    · intro v hv
      change v ∈ E
      apply mem_eigenSubrep.mpr
      exact centralAlgebra_acts_scalar A.ρ (χ i) v
        ((mem_centralCharacterSpace_one A.ρ (χ i) v).mp hv) t
  let proj := singleGradeProjection c i sb z hz hg
  let P : A.ρ.IntertwiningMap A.ρ :=
    { toLinearMap := E.toSubmodule.subtype ∘ₗ proj.toLinearMap
      isIntertwining' g := by
        ext v
        have hw := Representation.IntertwiningMap.isIntertwining _ _ proj
          (MonoidAlgebra.of k G g) v
        have h := congrArg Subtype.val hw
        change (proj (A.ρ.asAlgebraHom (MonoidAlgebra.of k G g) v) : A) =
          A.ρ.asAlgebraHom (MonoidAlgebra.of k G g) (proj v : A) at h
        rwa [Representation.asAlgebraHom_of] at h }
  rw [← hS]
  refine ⟨⟨q.ofBijective hq⟩, P, fun v => (proj v).property, ?_, ?_⟩
  · intro v hv
    have hact : B.ρ z v = c i • v :=
      (mem_eigenSubrep (ρ := B.ρ) (z := z) (hz := hz) (a := c i)).mp hv
    change aeval (B.ρ z) (singleGradeProjectionPoly c i) v = v
    rw [Module.End.aeval_apply_of_mem_apply_eq_smul hact, singleGradeProjectionPoly_eval c i ht,
      one_smul]
  · intro D hD
    have hDz : Commute D (B.ρ z) := commute_centralAlgebra_action D hD t
    change Commute D (aeval (B.ρ z) (singleGradeProjectionPoly c i))
    generalize singleGradeProjectionPoly c i = f
    induction f using Polynomial.induction_on' with
    | add f g hf hg' => simpa only [map_add] using hf.add_right hg'
    | monomial j a =>
        rw [aeval_monomial]
        have hconst : Commute D (algebraMap k (Module.End k A) a) := (Algebra.commutes a D).symm
        exact hconst.mul_right (hDz.pow_right j)

end Langlands.CentralCharacterSplitting
