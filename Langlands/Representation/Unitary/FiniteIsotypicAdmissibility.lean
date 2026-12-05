import Mathlib.RepresentationTheory.Subrepresentation
import Langlands.Representation.Unitary.IsotypicPolynomialIdentity
import Langlands.Representation.Unitary.IrreducibleIntertwining
import Langlands.Representation.Archimedean.CompactWeightedOrbit

/-! # Admissibility from finite-dimensional isotypic subspaces -/

noncomputable section

open Matrix InnerProductSpace
open scoped Matrix

set_option autoImplicit false

namespace Langlands.Archimedean

universe uV

variable {G E : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : G →* (E →L[ℂ] E)) (K : Subgroup G)

local notation "ρ" => normCompactRepresentation K π

/-- The sum of the images of all intertwiners from a given representation. -/
private def intertwinerSpan {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ K V) : Submodule ℂ E :=
  ⨆ T : τ.IntertwiningMap ρ, T.toLinearMap.range

omit [TopologicalSpace G] [CompleteSpace E] in
private theorem mem_intertwinerSpan {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {τ : Representation ℂ K V} (T : τ.IntertwiningMap ρ) (x : V) :
    T x ∈ intertwinerSpan π K τ :=
  le_iSup (fun T : τ.IntertwiningMap ρ => T.toLinearMap.range) T ⟨x, rfl⟩

omit [TopologicalSpace G] [CompleteSpace E] in
private theorem intertwinerSpan_invariant {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ K V) (k : K) :
    ∀ x ∈ intertwinerSpan π K τ, ρ k x ∈ intertwinerSpan π K τ := by
  have h : (intertwinerSpan π K τ).map (ρ k) ≤ intertwinerSpan π K τ := by
    rw [intertwinerSpan, Submodule.map_iSup]
    refine iSup_le fun T => ?_
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    change ρ k (T x) ∈ intertwinerSpan π K τ
    rw [← Representation.IntertwiningMap.isIntertwining τ ρ T k x]
    exact mem_intertwinerSpan π K T (τ k x)
  exact fun x hx => h (Submodule.mem_map_of_mem hx)

variable (hinner : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y)
  (hcont : ∀ x, Continuous fun g => π g x)
  (hfinite : ∀ (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ), Continuous τ →
    (∀ k, τ k ∈ unitaryGroup (Fin d) ℂ) →
    (∀ W : Submodule ℂ (Fin d → ℂ), (∀ k, ∀ x ∈ W, τ k *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤) →
    FiniteDimensional ℂ (Analysis.isotypicSubspace π K d τ))

omit [CompleteSpace E] in
include hinner hcont hfinite in
private theorem finite_intertwinerSpan_of_simple {V : Type uV} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (τ : Representation ℂ K V)
    (hs : ∀ U : Subrepresentation τ, U.toSubmodule = ⊥ ∨ U.toSubmodule = ⊤) :
    FiniteDimensional ℂ (intertwinerSpan π K τ) := by
  by_cases hz : ∀ T : τ.IntertwiningMap ρ, T = 0
  · have hb : intertwinerSpan π K τ = ⊥ := by simp [intertwinerSpan, hz]
    rw [hb]
    infer_instance
  push Not at hz
  obtain ⟨T, hT⟩ := hz
  have hinj : Function.Injective T.toLinearMap := by
    rcases hs T.ker with hbot | htop
    · exact LinearMap.ker_eq_bot.mp hbot
    · exact False.elim (hT (Representation.IntertwiningMap.ext (LinearMap.ker_eq_top.mp htop)))
  let S := T.toLinearMap.range
  let d := Module.finrank ℂ S
  let b : OrthonormalBasis (Fin d) ℂ S := stdOrthonormalBasis ℂ S
  let σ : Representation ℂ K S := T.range.toRepresentation
  let τ' : K →* Matrix (Fin d) (Fin d) ℂ :=
    (LinearMap.toMatrixAlgEquiv b.toBasis).toMonoidHom.comp σ
  let e : V ≃ₗ[ℂ] S := LinearEquiv.ofInjective T.toLinearMap hinj
  let J := b.toBasis.equivFun.symm.trans e.symm
  have hτ' (k : K) (i j : Fin d) : τ' k i j = inner ℂ ((b i : S) : E) (π (k : G) (b j)) := by
    change LinearMap.toMatrixAlgEquiv b.toBasis (σ k) i j = _
    rw [LinearMap.toMatrixAlgEquiv_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis, Submodule.coe_inner]
    rfl
  have hJ (k : K) (x : Fin d → ℂ) : J (τ' k *ᵥ x) = τ k (J x) := by
    apply hinj
    obtain ⟨y, rfl⟩ := b.toBasis.equivFun.surjective x
    have hmat : τ' k *ᵥ b.toBasis.equivFun y = b.toBasis.equivFun (σ k y) :=
      LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis (σ k) y
    rw [hmat]
    change T (J (b.toBasis.equivFun (σ k y))) = T (τ k (J (b.toBasis.equivFun y)))
    rw [Representation.IntertwiningMap.isIntertwining τ ρ T]
    simp only [J, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    change ((e (e.symm (σ k y)) : S) : E) = ρ k (e (e.symm y) : E)
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rfl
  have hc : Continuous τ' := continuous_matrix fun i j => by
    simp only [hτ']
    exact continuous_const.inner ((hcont _).comp continuous_subtype_val)
  have hu (k : K) : τ' k ∈ unitaryGroup (Fin d) ℂ := by
    have hstar : star (τ' k) = τ' k⁻¹ := by
      ext i j
      rw [Matrix.star_apply, hτ', hτ', ← inner_conj_symm, RCLike.star_def,
        starRingEnd_self_apply, ← hinner ((k⁻¹ : K) : G)]
      change inner ℂ (ρ k⁻¹ (ρ k (b i : S))) _ = _
      rw [Representation.inv_self_apply]
    rw [mem_unitaryGroup_iff, hstar, ← map_mul, mul_inv_cancel, map_one]
  have hi (U : Submodule ℂ (Fin d → ℂ))
      (hU : ∀ k, ∀ x ∈ U, τ' k *ᵥ x ∈ U) : U = ⊥ ∨ U = ⊤ := by
    let U' : Subrepresentation τ :=
      ⟨U.map J.toLinearMap, by
        rintro k _ ⟨x, hx, rfl⟩
        exact ⟨τ' k *ᵥ x, hU k x hx, hJ k x⟩⟩
    have hinj' := Submodule.map_injective_of_injective J.injective
    rcases hs U' with h | h
    · exact Or.inl (hinj' (h.trans (Submodule.map_bot _).symm))
    · exact Or.inr (hinj' (h.trans ((Submodule.map_top _).trans J.range).symm))
  let M := Analysis.isotypicSubspace π K d τ'
  let : FiniteDimensional ℂ M := hfinite d τ' hc hu hi
  apply Submodule.finiteDimensional_of_le (S₂ := M)
  refine iSup_le fun L => ?_
  let L' := L.toLinearMap.comp J.toLinearMap
  have hL' : L' ∈ intertwiners π K d τ' := fun k x => by
    change L (J (τ' k *ᵥ x)) = ρ k (L (J x))
    rw [hJ, Representation.IntertwiningMap.isIntertwining τ ρ L]
  rintro _ ⟨x, rfl⟩
  have hle : L'.range ≤ ⨆ L ∈ intertwiners π K d τ', LinearMap.range L :=
    le_iSup_of_le L' (le_iSup (fun _ : L' ∈ intertwiners π K d τ' => L'.range) hL')
  exact Submodule.le_topologicalClosure _ (hle ⟨J.symm x, by simp [L']⟩)

omit [CompleteSpace E] in
include hinner hcont hfinite in
private theorem finite_intertwinerSpan (m : ℕ) :
    ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = m →
      ∀ τ : Representation ℂ K V, FiniteDimensional ℂ (intertwinerSpan π K τ) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V _ _ _ hm τ
    by_cases hs : ∀ U : Subrepresentation τ, U.toSubmodule = ⊥ ∨ U.toSubmodule = ⊤
    · exact finite_intertwinerSpan_of_simple π K hinner hcont hfinite τ hs
    push Not at hs
    obtain ⟨U, hU0, hUtop⟩ := hs
    let M := intertwinerSpan π K U.toRepresentation
    let N := intertwinerSpan π K U.quotient
    have hM : Module.finrank ℂ U.toSubmodule < m := hm ▸ Submodule.finrank_lt hUtop
    have hN : Module.finrank ℂ (V ⧸ U.toSubmodule) < m := by
      have h := U.toSubmodule.finrank_quotient_add_finrank
      let : Nontrivial U.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hU0
      have hpos : 0 < Module.finrank ℂ U.toSubmodule := Module.finrank_pos
      omega
    let : FiniteDimensional ℂ M := ih _ hM rfl U.toRepresentation
    let : FiniteDimensional ℂ N := ih _ hN rfl U.quotient
    let : CompleteSpace M := FiniteDimensional.complete ℂ M
    have hnorm (k : K) (x : E) : ‖ρ k x‖ = ‖x‖ := by
      simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ)]
      exact congrArg (fun z : ℂ => Real.sqrt z.re) (hinner (k : G) x x)
    let P := M.starProjection.toLinearMap
    have hP (k : K) (x : E) : P (ρ k x) = ρ k (P x) :=
      Analysis.starProjection_map_of_invariant ρ hnorm M
        (intertwinerSpan_invariant π K U.toRepresentation) k x
    apply Submodule.finiteDimensional_of_le (S₂ := M ⊔ N)
    refine iSup_le fun T => ?_
    let T_U : U.toRepresentation.IntertwiningMap ρ :=
      ⟨T.toLinearMap.comp U.toSubmodule.subtype, fun k =>
        LinearMap.ext fun x => by
          change T (τ k (x : V)) = ρ k (T (x : V))
          exact Representation.IntertwiningMap.isIntertwining τ ρ T k x⟩
    let Q := T.toLinearMap - P.comp T.toLinearMap
    have hQ : U.toSubmodule ≤ Q.ker := by
      intro x hx
      have hxM : T x ∈ M := mem_intertwinerSpan π K T_U ⟨x, hx⟩
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (M.starProjection_eq_self_iff.mpr hxM).symm)
    let T_Q : U.quotient.IntertwiningMap ρ :=
      ⟨U.toSubmodule.liftQ Q hQ, fun k => by
        apply LinearMap.ext
        intro x
        obtain ⟨y, rfl⟩ := U.toSubmodule.mkQ_surjective x
        change T (τ k y) - P (T (τ k y)) = ρ k (T y - P (T y))
        rw [Representation.IntertwiningMap.isIntertwining τ ρ T, hP, map_sub]⟩
    rintro _ ⟨x, rfl⟩
    exact Submodule.mem_sup.mpr ⟨P (T x), M.starProjection_apply_mem _, Q x,
      mem_intertwinerSpan π K T_Q (U.toSubmodule.mkQ x), by
        change P (T x) + (T x - P (T x)) = T x
        abel⟩

/-- Finite isotypic dimensions imply finite spaces of intertwiners for all
finite-dimensional continuous compact representations. -/
def FiniteIsotypicAdmissibilityStatement : Prop :=
  ∀ {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : G →* (E →L[ℂ] E)) (K : Subgroup G),
    (∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y) →
    (∀ x, Continuous fun g => π g x) →
    (∀ (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ), Continuous τ →
      (∀ k, τ k ∈ unitaryGroup (Fin d) ℂ) →
      (∀ W : Submodule ℂ (Fin d → ℂ), (∀ k, ∀ x ∈ W, τ k *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤) →
      FiniteDimensional ℂ (Analysis.isotypicSubspace π K d τ)) →
    IsAdmissible π K

theorem finiteIsotypicAdmissibility : FiniteIsotypicAdmissibilityStatement := by
  intro G E _ _ _ _ _ π K hinner hcont hfinite d τ _
  let σ : Representation ℂ K (Fin d → ℂ) := Matrix.toLinAlgEquiv'.toMonoidHom.comp τ
  have hσ (k : K) (x : Fin d → ℂ) : σ k x = τ k *ᵥ x := Matrix.toLinAlgEquiv'_apply _ _
  let M := intertwinerSpan π K σ
  let : FiniteDimensional ℂ M :=
    finite_intertwinerSpan π K hinner hcont hfinite _ rfl σ
  let asIntertwiningMap (T : intertwiners π K d τ) :
      σ.IntertwiningMap (normCompactRepresentation K π) :=
    ⟨T.val, fun k => LinearMap.ext fun y => by
      change T.val (σ k y) = π (k : G) (T.val y)
      rw [hσ]
      exact T.property k y⟩
  let L : intertwiners π K d τ →ₗ[ℂ] ((Fin d → ℂ) →ₗ[ℂ] M) :=
    { toFun := fun T => T.val.codRestrict M fun x =>
        mem_intertwinerSpan π K (asIntertwiningMap T) x
      map_add' := fun T U => LinearMap.ext fun x => Subtype.ext (rfl)
      map_smul' := fun a T => LinearMap.ext fun x => Subtype.ext (rfl) }
  exact Module.Finite.of_injective L fun T U h => Subtype.ext (LinearMap.ext fun x =>
    congrArg (fun f : (Fin d → ℂ) →ₗ[ℂ] M => (f x : E)) h)

end Langlands.Archimedean
