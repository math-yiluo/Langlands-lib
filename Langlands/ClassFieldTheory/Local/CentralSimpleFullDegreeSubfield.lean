import Langlands.ClassFieldTheory.Local.DivisionEmbeddingFromSplitting
import Langlands.ClassFieldTheory.Local.FiniteUnramifiedDegree
import Langlands.LocalField.FiniteExtension

/-! # Subfields of full degree in central simple algebras over local fields -/

noncomputable section

open Module

namespace Langlands.CentralSimple

universe u

/-- If the matrix algebra `M_r(D)` with `r ≠ 0` is central over `K`, so is `D`. -/
theorem isCentral_of_isCentral_matrix {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
    {r : ℕ} [NeZero r] [Algebra.IsCentral K (Matrix (Fin r) (Fin r) D)] :
    Algebra.IsCentral K D := by
  refine ⟨fun z hz => ?_⟩
  have hzc : Matrix.scalarAlgHom (Fin r) K z ∈
      Subalgebra.center K (Matrix (Fin r) (Fin r) D) := by
    rw [Matrix.subalgebraCenter_eq_scalarAlgHom_map]
    exact Subalgebra.mem_map.mpr ⟨z, hz, rfl⟩
  obtain ⟨k, hk⟩ := (Algebra.IsCentral.mem_center_iff K).mp hzc
  refine Algebra.mem_bot.mpr ⟨k, ?_⟩
  have h := congrFun (congrFun hk 0) 0
  simpa [Matrix.algebraMap_matrix_apply] using h.symm

/-- The `K`-algebra `B` contains a field extension of `K` of degree `d`: there are a field `T`
of finite degree `d` over `K` and an injective `K`-algebra homomorphism `T →ₐ[K] B`. -/
def HasSubfieldOfDegree (K : Type u) [Field K] (B : Type u) [Ring B] [Algebra K B] (d : ℕ) :
    Prop :=
  ∃ (T : Type u) (_ : Field T) (_ : Algebra K T),
    FiniteDimensional K T ∧ finrank K T = d ∧ ∃ f : T →ₐ[K] B, Function.Injective f

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- A central simple algebra of dimension `d²` over a nonarchimedean local field contains a
field extension of degree `d`. -/
theorem hasSubfieldOfDegree_of_finrank (B : Type u) [Ring B] [Algebra K B]
    [FiniteDimensional K B] [Algebra.IsCentral K B] [IsSimpleRing B] {d : ℕ}
    (hd : finrank K B = d * d) : HasSubfieldOfDegree K B d := by
  have : IsArtinianRing B := IsArtinianRing.of_finite K B
  obtain ⟨r, hr, D, _, _, _, ⟨eB⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite K B
  have : Algebra.IsCentral K (Matrix (Fin r) (Fin r) D) := Algebra.IsCentral.of_algEquiv K B _ eB
  have : Algebra.IsCentral K D := isCentral_of_isCentral_matrix (r := r)
  have hs : finrank K D = reducedDegree K D * reducedDegree K D :=
    finrank_eq_reducedDegree_mul_self K D
  have hdrs : d = r * reducedDegree K D := by
    have h1 : finrank K B = r * r * (reducedDegree K D * reducedDegree K D) := by
      rw [eB.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin, hs]
    exact Nat.mul_self_inj.mp (by rw [← hd, h1]; ring)
  obtain ⟨E, _, _, _, hE, hsplit⟩ :=
    CentralDivision.exists_localDivision_splittingDegree K D hs
  have hsplit' : Brauer.IsSplit (Brauer.baseChange E (CentralDivision.divisionAlgebraCSA K D)) := by
    rw [Brauer.scalarExtension_classOf] at hsplit
    exact (Brauer.classOf_eq_zero_iff _).mp hsplit
  let f : E →ₐ[K] D := CentralDivision.embeddingOfSplitOfReducedDegree K D E hE hsplit'
  let := LocalField.FiniteExtension.normedField K E
  let := LocalField.FiniteExtension.valuativeRel K E
  have := LocalField.FiniteExtension.isLocalField K E
  have hr0 : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  let L := ClassFieldTheory.Local.finiteUnramifiedFieldOfDegree E r hr0
  have hL : finrank E L = r := ClassFieldTheory.Local.finiteUnramifiedFieldOfDegree_finrank E r hr0
  have : IsScalarTower K E L := inferInstance
  let ρ : L →ₐ[K] Matrix (Fin r) (Fin r) E :=
    (Algebra.leftMulMatrix (Module.finBasisOfFinrankEq E L hL)).restrictScalars K
  refine ⟨L, inferInstance, inferInstance, Module.Finite.trans E L, ?_,
    eB.symm.toAlgHom.comp (f.mapMatrix.comp ρ), RingHom.injective _⟩
  rw [← Module.finrank_mul_finrank K E L, hE, hL, hdrs, mul_comm]

/-- A central simple algebra of dimension `d²` over a nonarchimedean local field and the
matrix algebra `M_d(K)` contain a common field extension of degree `d`. -/
theorem exists_common_field_algHom_of_finrank (B : Type u) [Ring B] [Algebra K B]
    [FiniteDimensional K B] [Algebra.IsCentral K B] [IsSimpleRing B] {d : ℕ}
    (hd : finrank K B = d * d) :
    ∃ (T : Type u) (_ : Field T) (_ : Algebra K T),
      finrank K T = d ∧ Nonempty (T →ₐ[K] Matrix (Fin d) (Fin d) K) ∧
        Nonempty (T →ₐ[K] B) := by
  obtain ⟨T, _, _, _, hT, g, -⟩ := hasSubfieldOfDegree_of_finrank K B hd
  exact ⟨T, inferInstance, inferInstance, hT,
    ⟨Algebra.leftMulMatrix (Module.finBasisOfFinrankEq K T hT)⟩, ⟨g⟩⟩

end Langlands.CentralSimple
