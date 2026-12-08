import Langlands.Representation.Archimedean.RealGKFiniteHermitianDual

/-! # Transposition through invariant Hermitian pairings -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

universe uK uL uV uV' uW uW'

variable {K : Type uK} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  {L : Type uL} [AddCommGroup L] [Module ℝ L]
  {V : Type uV} {V' : Type uV'} {W : Type uW} {W' : Type uW'}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρV : Representation ℂ K V} {ρV' : Representation ℂ K V'}
  {ρW : Representation ℂ K W} {ρW' : Representation ℂ K W'}
  {πV : ℂ ⊗[ℝ] L →ₗ[ℂ] Module.End ℂ V} {πV' : ℂ ⊗[ℝ] L →ₗ[ℂ] Module.End ℂ V'}
  {πW : ℂ ⊗[ℝ] L →ₗ[ℂ] Module.End ℂ W} {πW' : ℂ ⊗[ℝ] L →ₗ[ℂ] Module.End ℂ W'}

/-- An intertwiner of compact and real infinitesimal actions has a transpose through
invariant sesquilinear pairings when its source is admissible with continuous compact
coefficients. The transposed map intertwines the complexified infinitesimal actions. -/
theorem exists_hermitianTranspose
    (QV : V →ₗ⋆[ℂ] V' →ₗ[ℂ] ℂ) (QW : W →ₗ⋆[ℂ] W' →ₗ[ℂ] ℂ)
    (hV : ∀ v, FiniteVectors.IsFiniteVector ρV v)
    (hV' : ∀ v, FiniteVectors.IsFiniteVector ρV' v)
    (hW : ∀ w, FiniteVectors.IsFiniteVector ρW w)
    (hcont : ∀ (v : V') (ℓ : V' →ₗ[ℂ] ℂ), Continuous fun k => ℓ (ρV' k v))
    (hadm : IsAdmissibleGKModule ρV')
    (hQVleft : ∀ v, (∀ v', QV v v' = 0) → v = 0)
    (hQVright : ∀ v', (∀ v, QV v v' = 0) → v' = 0)
    (hQVK : ∀ k v v', QV (ρV k v) (ρV' k v') = QV v v')
    (hQWK : ∀ k w w', QW (ρW k w) (ρW' k w') = QW w w')
    (hQVL : ∀ (X : L) v v',
      QV (πV (1 ⊗ₜ X) v) v' + QV v (πV' (1 ⊗ₜ X) v') = 0)
    (hQWL : ∀ (X : L) w w',
      QW (πW (1 ⊗ₜ X) w) w' + QW w (πW' (1 ⊗ₜ X) w') = 0)
    (T : V' →ₗ[ℂ] W')
    (hTK : ∀ k v', T (ρV' k v') = ρW' k (T v'))
    (hTL : ∀ (X : L) v', T (πV' (1 ⊗ₜ X) v') = πW' (1 ⊗ₜ X) (T v')) :
    ∃ S : W →ₗ[ℂ] V,
      (∀ w v', QV (S w) v' = QW w (T v')) ∧
      (∀ k w, S (ρW k w) = ρV k (S w)) ∧
      (∀ X w, S (πW X w) = πV X (S w)) := by
  let Λ := QW.compl₂ T
  have hQVdual : ∀ k v, QV (ρV k v) = ρV'.dual k (QV v) := by
    intro k v
    apply LinearMap.ext
    intro v'
    rw [KFiniteDual.dual_apply_apply]
    have h := hQVK k v (ρV' k⁻¹ v')
    rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at h
  have hΛdual : ∀ k w, Λ (ρW k w) = ρV'.dual k (Λ w) := by
    intro k w
    apply LinearMap.ext
    intro v'
    rw [KFiniteDual.dual_apply_apply]
    change QW (ρW k w) (T v') = QW w (T (ρV' k⁻¹ v'))
    rw [hTK]
    have h := hQWK k w (ρW' k⁻¹ (T v'))
    rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at h
  have : IsSemisimpleModule (MonoidAlgebra ℂ K) ρV'.asModule :=
    KFiniteDual.isSemisimpleModule hV' hcont
  let paired : Subrepresentation ρV'.dual :=
    { toSubmodule := LinearMap.range QV
      apply_mem_toSubmodule := by
        rintro k _ ⟨v, rfl⟩
        exact ⟨ρV k v, hQVdual k v⟩ }
  have hpaired : ∀ ℓ ∈ paired, FiniteVectors.IsFiniteVector ρV'.dual ℓ := by
    rintro _ ⟨v, rfl⟩
    exact (hV v).map_conjugateLinear QV hQVdual
  have hsep : ∀ v', (∀ ℓ ∈ paired, ℓ v' = 0) → v' = 0 := by
    intro v' h
    exact hQVright v' fun v => h (QV v) ⟨v, rfl⟩
  have hΛrange : ∀ w, Λ w ∈ LinearMap.range QV := fun w =>
    KFiniteDual.mem_of_separating (KFiniteDual.finiteDimensional_block hV' hcont hadm)
      paired hpaired hsep ((hW w).map_conjugateLinear Λ hΛdual)
  have hQVinj : Function.Injective QV :=
    (injective_iff_map_eq_zero QV).2 fun v hv =>
      hQVleft v fun v' => by rw [hv, LinearMap.zero_apply]
  let e : V ≃ₗ⋆[ℂ] LinearMap.range QV := LinearEquiv.ofInjective QV hQVinj
  let S : W →ₗ[ℂ] V := e.symm.toLinearMap.comp (Λ.codRestrict _ hΛrange)
  have hSdual (w : W) : QV (S w) = Λ w :=
    congrArg Subtype.val (e.apply_symm_apply (Λ.codRestrict _ hΛrange w))
  have hS (w : W) (v' : V') : QV (S w) v' = QW w (T v') :=
    LinearMap.congr_fun (hSdual w) v'
  refine ⟨S, hS, ?_, ?_⟩
  · intro k w
    apply hQVinj
    rw [hSdual, hQVdual, hSdual, hΛdual]
  · have hreal (X : L) (w : W) : S (πW (1 ⊗ₜ X) w) = πV (1 ⊗ₜ X) (S w) := by
      apply hQVinj
      apply LinearMap.ext
      intro v'
      rw [hS]
      calc
        QW (πW (1 ⊗ₜ X) w) (T v') = -QW w (πW' (1 ⊗ₜ X) (T v')) :=
          eq_neg_of_add_eq_zero_left (hQWL X w (T v'))
        _ = -QV (S w) (πV' (1 ⊗ₜ X) v') := by rw [← hTL, ← hS]
        _ = QV (πV (1 ⊗ₜ X) (S w)) v' :=
          (eq_neg_of_add_eq_zero_left (hQVL X (S w) v')).symm
    intro X
    induction X using TensorProduct.inductionOn with
    | tmul c X =>
      intro w
      have h : c ⊗ₜ[ℝ] X = c • (1 ⊗ₜ[ℝ] X) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h]
      simp only [map_smul, LinearMap.smul_apply, hreal]
    | add X Y hX hY =>
      intro w
      simp only [map_add, LinearMap.add_apply, hX, hY]

/-- A surjective intertwiner has an injective transpose when the target pairing
separates its first argument. -/
theorem exists_injective_hermitianTranspose
    (QV : V →ₗ⋆[ℂ] V' →ₗ[ℂ] ℂ) (QW : W →ₗ⋆[ℂ] W' →ₗ[ℂ] ℂ)
    (hV : ∀ v, FiniteVectors.IsFiniteVector ρV v)
    (hV' : ∀ v, FiniteVectors.IsFiniteVector ρV' v)
    (hW : ∀ w, FiniteVectors.IsFiniteVector ρW w)
    (hcont : ∀ (v : V') (ℓ : V' →ₗ[ℂ] ℂ), Continuous fun k => ℓ (ρV' k v))
    (hadm : IsAdmissibleGKModule ρV')
    (hQVleft : ∀ v, (∀ v', QV v v' = 0) → v = 0)
    (hQVright : ∀ v', (∀ v, QV v v' = 0) → v' = 0)
    (hQWleft : ∀ w, (∀ w', QW w w' = 0) → w = 0)
    (hQVK : ∀ k v v', QV (ρV k v) (ρV' k v') = QV v v')
    (hQWK : ∀ k w w', QW (ρW k w) (ρW' k w') = QW w w')
    (hQVL : ∀ (X : L) v v',
      QV (πV (1 ⊗ₜ X) v) v' + QV v (πV' (1 ⊗ₜ X) v') = 0)
    (hQWL : ∀ (X : L) w w',
      QW (πW (1 ⊗ₜ X) w) w' + QW w (πW' (1 ⊗ₜ X) w') = 0)
    (T : V' →ₗ[ℂ] W') (hT : Function.Surjective T)
    (hTK : ∀ k v', T (ρV' k v') = ρW' k (T v'))
    (hTL : ∀ (X : L) v', T (πV' (1 ⊗ₜ X) v') = πW' (1 ⊗ₜ X) (T v')) :
    ∃ S : W →ₗ[ℂ] V, Function.Injective S ∧
      (∀ w v', QV (S w) v' = QW w (T v')) ∧
      (∀ k w, S (ρW k w) = ρV k (S w)) ∧
      (∀ X w, S (πW X w) = πV X (S w)) := by
  obtain ⟨S, hS, hSK, hSL⟩ := exists_hermitianTranspose
    QV QW hV hV' hW hcont hadm hQVleft hQVright hQVK hQWK hQVL hQWL T hTK hTL
  refine ⟨S, (injective_iff_map_eq_zero S).2 ?_, hS, hSK, hSL⟩
  intro w hw
  apply hQWleft
  intro w'
  obtain ⟨v', rfl⟩ := hT w'
  rw [← hS, hw, map_zero, LinearMap.zero_apply]

end Langlands.Archimedean
