import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic

/-!
# Irreducible admissible blocks of `GL_1(F)` are characters

For `F = ℝ` or `ℂ` and an irreducible admissible block `b` of `GL_1(F)` (module
`Archimedean.Basic`), the `K`-finite functions of `b` are the multiples of one continuous
character `χ` of `GL_1(F)` with `χ(1) = 1`. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean.GLOneBlock

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

/-- A commuting family of endomorphisms preserving a nonzero finite-dimensional subspace `W`
of a complex vector space has a common eigenvector in `W`. -/
theorem exists_common_eigenvector {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*}
    (T : ι → Module.End ℂ V) (hT : ∀ i j, Commute (T i) (T j)) (W : Submodule ℂ V)
    [FiniteDimensional ℂ W] (hW : W ≠ ⊥) (hWT : ∀ i, ∀ w ∈ W, T i w ∈ W) :
    ∃ w ∈ W, w ≠ 0 ∧ ∀ i, ∃ c : ℂ, T i w = c • w := by
  classical
  let P : ℕ → Prop := fun d => ∃ U : Submodule ℂ V, U ≤ W ∧ U ≠ ⊥ ∧
    (∀ i, ∀ u ∈ U, T i u ∈ U) ∧ Module.finrank ℂ U = d
  have hP : ∃ d, P d := ⟨_, W, le_rfl, hW, hWT, rfl⟩
  obtain ⟨U, hUW, hU0, hUT, hUd⟩ := Nat.find_spec hP
  have : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le hUW
  have hscalar : ∀ i, ∃ c : ℂ, ∀ u ∈ U, T i u = c • u := by
    intro i
    have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU0
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((T i).restrict (hUT i))
    refine ⟨c, ?_⟩
    let E : Submodule ℂ V := U ⊓ LinearMap.ker (T i - c • 1)
    have hEU : E ≤ U := inf_le_left
    have hE0 : E ≠ ⊥ := by
      obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
      rw [Submodule.ne_bot_iff]
      refine ⟨(v : V), ⟨v.2, ?_⟩, fun h => hv.2 (Subtype.ext h)⟩
      have h2 := congrArg Subtype.val hv.apply_eq_smul
      simp only [LinearMap.coe_restrict_apply, Submodule.coe_smul] at h2
      show (T i - c • 1) (v : V) = 0
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, h2, sub_self]
    have hET : ∀ j, ∀ u ∈ E, T j u ∈ E := by
      intro j u hu
      refine ⟨hUT j u hu.1, ?_⟩
      have h1 : (T i - c • 1) u = 0 := hu.2
      have hcomm : T i (T j u) = T j (T i u) := by
        rw [← Module.End.mul_apply, (hT i j).eq, Module.End.mul_apply]
      show (T i - c • 1) (T j u) = 0
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at h1 ⊢
      rw [hcomm, ← map_smul, ← map_sub, h1, map_zero]
    have hmin : Nat.find hP ≤ Module.finrank ℂ E :=
      Nat.find_min' hP ⟨E, hEU.trans hUW, hE0, hET, rfl⟩
    have hEeq : E = U := Submodule.eq_of_le_of_finrank_le hEU (by rw [hUd]; exact hmin)
    intro u hu
    have hu' : u ∈ E := hEeq ▸ hu
    have h1 : (T i - c • 1) u = 0 := hu'.2
    simpa [sub_eq_zero] using h1
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff U).mp hU0
  exact ⟨u, hUW hu, hu0, fun i => (hscalar i).imp fun c hc => hc u hu⟩

variable {F : Type} [RCLike F]

/-- `1 × 1` matrices commute. -/
theorem matrix_one_mul_comm (A B : Matrix (Fin 1) (Fin 1) F) : A * B = B * A := by
  ext i j
  simp [Matrix.mul_apply, Subsingleton.elim i 0, Subsingleton.elim j 0,
    mul_comm]

/-- `GL_1(F)` is commutative. -/
theorem gl_one_mul_comm (g h : Langlands.GeneralLinear 1 F) : g * h = h * g :=
  Units.ext (matrix_one_mul_comm _ _)

local notation "R" => Whittaker.rightTranslation ℂ (Langlands.GeneralLinear 1 F)

theorem rightTranslation_comm (g h : Langlands.GeneralLinear 1 F)
    (f : Langlands.GeneralLinear 1 F → ℂ) : R g (R h f) = R h (R g f) := by
  funext x
  change f (x * g * h) = f (x * h * g)
  rw [mul_assoc, mul_assoc, gl_one_mul_comm g h]

/-- On `GL_1(F)`, right derivatives commute with right translations. -/
theorem rightDerivative_rightTranslation {f : Langlands.GeneralLinear 1 F → ℂ}
    (hf : ContMDiff (matrixModel F 1) 𝓘(ℝ, ℂ) ∞ f) (h : Langlands.GeneralLinear 1 F)
    (X : Matrix (Fin 1) (Fin 1) F) :
    rightDerivative (matrixModel F 1) X (R h f) = R h (rightDerivative (matrixModel F 1) X f) := by
  have key := iteratedRightDerivative_rightTranslation hf h [X]
  have hconj : ((h⁻¹ : Langlands.GeneralLinear 1 F) : Matrix (Fin 1) (Fin 1) F) * X *
      (h : Matrix (Fin 1) (Fin 1) F) = X := by
    rw [Matrix.mul_assoc, matrix_one_mul_comm X, ← Matrix.mul_assoc, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.one_mul]
  simp only [List.map_cons, List.map_nil, hconj] at key
  exact key

/-- On `GL_1(F)`, right translation by any element preserves the `K`-finite functions of a
block. -/
theorem rightTranslation_mem_kFinite (b : Block F 1) (h : Langlands.GeneralLinear 1 F)
    {f : Langlands.GeneralLinear 1 F → ℂ} (hf : f ∈ b.KFinite) : R h f ∈ b.KFinite := by
  refine ⟨b.translate h f hf.1, (mem_kFiniteVectors_iff _ _ _).mpr ?_⟩
  have hfK := (mem_kFiniteVectors_iff _ _ _).mp hf.2
  let W := Submodule.span ℂ (Set.range fun k : unitaryCompact F 1 =>
    R (k : Langlands.GeneralLinear 1 F) f)
  have hfin : FiniteDimensional ℂ (W.map (R h)) := inferInstance
  refine Submodule.finiteDimensional_of_le (Submodule.span_le.mpr ?_ : _ ≤ W.map (R h))
  rintro _ ⟨k, rfl⟩
  show R (k : Langlands.GeneralLinear 1 F) (R h f) ∈ W.map (R h)
  rw [rightTranslation_comm (k : Langlands.GeneralLinear 1 F) h f]
  exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨k, rfl⟩)

/-- A nonzero `K`-finite function of a block of `GL_1(F)` whose space of `K`-finite functions is
nonzero that is an eigenvector of every right translation by `K`. -/
theorem exists_kEigenvector (b : Block F 1) (hnt : Nontrivial b.KFinite) :
    ∃ f₁ ∈ b.KFinite, f₁ ≠ 0 ∧ ∀ k : unitaryCompact F 1, ∃ c : ℂ,
      R (k : Langlands.GeneralLinear 1 F) f₁ = c • f₁ := by
  classical
  obtain ⟨f₀, hf₀⟩ := exists_ne (0 : b.KFinite)
  let W₀ : Submodule ℂ (Langlands.GeneralLinear 1 F → ℂ) :=
    Submodule.span ℂ (Set.range fun k : unitaryCompact F 1 =>
      R (k : Langlands.GeneralLinear 1 F) (f₀ : Langlands.GeneralLinear 1 F → ℂ))
  have hW₀fd : FiniteDimensional ℂ W₀ := (mem_kFiniteVectors_iff _ _ _).mp f₀.2.2
  have hW₀K : W₀ ≤ b.KFinite := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact rightTranslation_mem_kFiniteFunctions b.space (unitaryCompact F 1)
      (fun k _ f hf => b.translate k f hf) f₀.2 k.2
  have hf₀W : (f₀ : Langlands.GeneralLinear 1 F → ℂ) ∈ W₀ := by
    have h1 : R ((1 : unitaryCompact F 1) : Langlands.GeneralLinear 1 F)
        (f₀ : Langlands.GeneralLinear 1 F → ℂ) = f₀ := by
      rw [OneMemClass.coe_one, map_one, Module.End.one_apply]
    rw [← h1]
    exact Submodule.subset_span ⟨1, rfl⟩
  have hW₀0 : W₀ ≠ ⊥ := by
    intro h
    rw [h, Submodule.mem_bot] at hf₀W
    exact hf₀ (Subtype.ext hf₀W)
  have hW₀T : ∀ k : unitaryCompact F 1, ∀ w ∈ W₀,
      R (k : Langlands.GeneralLinear 1 F) w ∈ W₀ := by
    intro k w hw
    have hle : W₀.map (R (k : Langlands.GeneralLinear 1 F)) ≤ W₀ := by
      rw [Submodule.map_span_le]
      rintro _ ⟨k', rfl⟩
      show R (k : Langlands.GeneralLinear 1 F) (R (k' : Langlands.GeneralLinear 1 F) _) ∈ W₀
      rw [← Module.End.mul_apply, ← map_mul]
      exact Submodule.subset_span ⟨k * k', rfl⟩
    exact hle (Submodule.mem_map_of_mem hw)
  obtain ⟨f₁, hf₁W, hf₁0, hf₁eig⟩ := exists_common_eigenvector
    (fun k : unitaryCompact F 1 => R (k : Langlands.GeneralLinear 1 F))
    (fun i j => LinearMap.ext fun f => rightTranslation_comm (i : Langlands.GeneralLinear 1 F)
      (j : Langlands.GeneralLinear 1 F) f) W₀ hW₀0 hW₀T
  exact ⟨f₁, hW₀K hf₁W, hf₁0, hf₁eig⟩

/-- The eigenvalues of a nonzero continuous common eigenvector of the right translations by `K`
form a continuous character of `K`. -/
theorem exists_kCharacter {f₁ : Langlands.GeneralLinear 1 F → ℂ} (hf₁ : Continuous f₁)
    (hf₁0 : f₁ ≠ 0) (heig : ∀ k : unitaryCompact F 1, ∃ c : ℂ,
      R (k : Langlands.GeneralLinear 1 F) f₁ = c • f₁) :
    ∃ lam : Matrix.unitaryGroup (Fin 1) F →* ℂ, Continuous lam ∧
      ∀ u, R (Unitary.toUnits u) f₁ = lam u • f₁ := by
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, f₁ g₀ ≠ 0 := Function.ne_iff.mp hf₁0
  let l : Matrix.unitaryGroup (Fin 1) F → ℂ := fun u => f₁ (g₀ * Unitary.toUnits u) / f₁ g₀
  have hl : ∀ u, R (Unitary.toUnits u) f₁ = l u • f₁ := by
    intro u
    obtain ⟨c, hc⟩ := heig ⟨Unitary.toUnits u, u.2⟩
    have hcg := congrFun hc g₀
    change f₁ (g₀ * Unitary.toUnits u) = c * f₁ g₀ at hcg
    have hcl : l u = c := by
      simp only [l, hcg]
      field_simp
    rw [hcl]
    exact hc
  have hl_one : l 1 = 1 := by
    simp only [l, map_one, mul_one]
    exact div_self hg₀
  have hl_mul : ∀ u v, l (u * v) = l u * l v := by
    intro u v
    have h1 := congrFun (hl v) (g₀ * Unitary.toUnits u)
    change f₁ (g₀ * Unitary.toUnits u * Unitary.toUnits v) =
      l v * f₁ (g₀ * Unitary.toUnits u) at h1
    simp only [l, map_mul, ← mul_assoc, h1]
    field_simp
  refine ⟨⟨⟨l, hl_one⟩, hl_mul⟩, ?_, hl⟩
  exact (hf₁.comp (continuous_const.mul continuous_unitary_toUnits)).div_const _

/-- In a representation `ρ` of a group `K` whose space of `K`-intertwiners from a character `τ`
(a `1 × 1` matrix representation) is finite-dimensional, the `τ`-eigenvectors form a
finite-dimensional space. -/
theorem finiteDimensional_eigen_of_intertwiners {K V : Type*} [Group K] [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ K V) (τ : K →* Matrix (Fin 1) (Fin 1) ℂ)
    (h : FiniteDimensional ℂ (gkIntertwiners ρ 1 τ)) :
    FiniteDimensional ℂ (⨅ k : K, LinearMap.ker (ρ k - τ k 0 0 • 1) : Submodule ℂ V) := by
  set E : Submodule ℂ V := ⨅ k : K, LinearMap.ker (ρ k - τ k 0 0 • 1) with hE
  have hmem : ∀ v ∈ E, ∀ k, ρ k v = τ k 0 0 • v := by
    intro v hv k
    have h1 := (Submodule.mem_iInf _).mp hv k
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      sub_eq_zero] at h1
    exact h1
  let L : E →ₗ[ℂ] ((Fin 1 → ℂ) →ₗ[ℂ] V) := (LinearMap.smulRightₗ (LinearMap.proj 0)) ∘ₗ E.subtype
  have hL : ∀ v, L v ∈ gkIntertwiners ρ 1 τ := by
    intro v k x
    have hτx : (Matrix.mulVec (τ k) x) 0 = τ k 0 0 * x 0 := by
      simp [Matrix.mulVec, dotProduct]
    change (Matrix.mulVec (τ k) x) 0 • (v : V) = ρ k (x 0 • (v : V))
    rw [hτx, map_smul, hmem v v.2 k, smul_smul, mul_comm]
  let Φ : E →ₗ[ℂ] gkIntertwiners ρ 1 τ := LinearMap.codRestrict _ L hL
  have hnoeth : IsNoetherian ℂ (gkIntertwiners ρ 1 τ) := IsNoetherian.iff_fg.mpr h
  refine Module.Finite.of_injective Φ ?_
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h1 := congrArg (fun T : gkIntertwiners ρ 1 τ =>
    (T : (Fin 1 → ℂ) →ₗ[ℂ] V) (fun _ => 1)) hv
  change (1 : ℂ) • (v : V) = 0 at h1
  rw [one_smul] at h1
  exact Subtype.ext h1

/-- For an admissible block of `GL_1(F)` and a continuous character `lam` of `K`, the
`K`-finite functions on which `K` acts by `lam` form a finite-dimensional space. -/
theorem finiteDimensional_isotypic (b : Block F 1) (hb : IsAdmissibleGKModule b.gkRep)
    (lam : Matrix.unitaryGroup (Fin 1) F →* ℂ) (hlam : Continuous lam) :
    FiniteDimensional ℂ (b.KFinite ⊓ ⨅ u : Matrix.unitaryGroup (Fin 1) F,
      LinearMap.ker (R (Unitary.toUnits u) - lam u • 1) :
        Submodule ℂ (Langlands.GeneralLinear 1 F → ℂ)) := by
  let τ : Matrix.unitaryGroup (Fin 1) F →* Matrix (Fin 1) (Fin 1) ℂ :=
    (Matrix.scalar (Fin 1) : ℂ →+* Matrix (Fin 1) (Fin 1) ℂ).toMonoidHom.comp lam
  have hτ00 : ∀ u, τ u 0 0 = lam u := by
    intro u
    simp [τ, Matrix.scalar_apply]
  have hτ : Continuous τ := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simpa only [hτ00] using hlam
  have hE := finiteDimensional_eigen_of_intertwiners b.gkRep τ (hb 1 τ hτ)
  set E : Submodule ℂ b.KFinite :=
    ⨅ k : Matrix.unitaryGroup (Fin 1) F, LinearMap.ker (b.gkRep k - τ k 0 0 • 1) with hEdef
  have hmap : FiniteDimensional ℂ (E.map b.KFinite.subtype) := inferInstance
  refine Submodule.finiteDimensional_of_le (?_ : _ ≤ E.map b.KFinite.subtype)
  intro f hf
  obtain ⟨hfK, hfeig⟩ := Submodule.mem_inf.mp hf
  refine ⟨⟨f, hfK⟩, ?_, rfl⟩
  refine (Submodule.mem_iInf _).mpr fun u => ?_
  have h1 := (Submodule.mem_iInf _).mp hfeig u
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    sub_eq_zero] at h1
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    sub_eq_zero, hτ00]
  apply Subtype.ext
  change R (Unitary.toUnits u) f = lam u • f
  exact h1

/-- A nonzero finite-dimensional space of `K`-finite functions on `GL_1(F)` stable under all
right translations contains a function `χ` with `χ(1) = 1` and `R(h) χ = χ(h) χ` for all `h`. -/
theorem exists_translation_eigenfunction (b : Block F 1)
    (S : Submodule ℂ (Langlands.GeneralLinear 1 F → ℂ)) [FiniteDimensional ℂ S] (hS0 : S ≠ ⊥)
    (hSK : S ≤ b.KFinite) (hST : ∀ h : Langlands.GeneralLinear 1 F, ∀ f ∈ S, R h f ∈ S) :
    ∃ χ ∈ b.KFinite, χ 1 = 1 ∧ ∀ h, R h χ = χ h • χ := by
  obtain ⟨f₂, hf₂S, hf₂0, hf₂eig⟩ := exists_common_eigenvector
    (fun h : Langlands.GeneralLinear 1 F => R h)
    (fun i j => LinearMap.ext fun f => rightTranslation_comm i j f) S hS0 hST
  have hf₂val : ∀ h, ∃ c, f₂ h = c * f₂ 1 ∧ R h f₂ = c • f₂ := by
    intro h
    obtain ⟨c, hc⟩ := hf₂eig h
    refine ⟨c, ?_, hc⟩
    have h1 := congrFun hc 1
    change f₂ (1 * h) = c * f₂ 1 at h1
    rwa [one_mul] at h1
  have hf₂1 : f₂ 1 ≠ 0 := by
    intro h0
    apply hf₂0
    funext h
    obtain ⟨c, hc, -⟩ := hf₂val h
    rw [hc, h0, mul_zero, Pi.zero_apply]
  refine ⟨(f₂ 1)⁻¹ • f₂, b.KFinite.smul_mem _ (hSK hf₂S), ?_, fun h => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hf₂1
  · obtain ⟨c, hc1, hc⟩ := hf₂val h
    have hχh : ((f₂ 1)⁻¹ • f₂) h = c := by
      simp only [Pi.smul_apply, smul_eq_mul, hc1]
      field_simp
    rw [hχh, map_smul, hc, smul_comm]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- If a `K`-finite function `χ` of an irreducible block of `GL_1(F)` satisfies `χ(1) = 1` and
`R(h) χ = χ(h) χ` for all `h`, every `K`-finite function is a multiple of `χ`. -/
theorem eq_smul_of_irreducible (b : Block F 1) (hirr : IsIrreducibleGKModule b.gkRep b.gkLie)
    {χ : Langlands.GeneralLinear 1 F → ℂ} (hχK : χ ∈ b.KFinite) (hχ1 : χ 1 = 1)
    (hχR : ∀ h, R h χ = χ h • χ) {f : Langlands.GeneralLinear 1 F → ℂ} (hf : f ∈ b.KFinite) :
    ∃ c : ℂ, f = c • χ := by
  have hχsm : ContMDiff (matrixModel F 1) 𝓘(ℝ, ℂ) ∞ χ := b.smooth χ hχK.1
  have hD : ∀ X, rightDerivative (matrixModel F 1) X χ =
      rightDerivative (matrixModel F 1) X χ 1 • χ := by
    intro X
    funext g
    have h1 := congrFun (rightDerivative_rightTranslation hχsm g X) 1
    rw [hχR g, rightDerivative_smul hχsm (χ g) X] at h1
    change χ g * rightDerivative (matrixModel F 1) X χ 1 =
      rightDerivative (matrixModel F 1) X χ (1 * g) at h1
    rw [one_mul] at h1
    rw [← h1, Pi.smul_apply, smul_eq_mul, mul_comm]
  let χ' : b.KFinite := ⟨χ, hχK⟩
  let W : Submodule ℂ b.KFinite := Submodule.span ℂ {χ'}
  have hWK : ∀ k : Matrix.unitaryGroup (Fin 1) F, ∀ w ∈ W, b.gkRep k w ∈ W := by
    intro k w hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul]
    refine W.smul_mem a (Submodule.mem_span_singleton.mpr ⟨χ (Unitary.toUnits k), ?_⟩)
    apply Subtype.ext
    change χ (Unitary.toUnits k) • χ = R (Unitary.toUnits k) χ
    exact (hχR _).symm
  have hWL : ∀ Y : ℂ ⊗[ℝ] Matrix (Fin 1) (Fin 1) F, ∀ w ∈ W, b.gkLie Y w ∈ W := by
    intro Y w hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul]
    refine W.smul_mem a ?_
    induction Y using TensorProduct.inductionOn with
    | tmul z X =>
      have h1 : b.gkLie (z ⊗ₜ X) = z • kFiniteDerivative b.space b.smooth
          (fun k _ f hf => b.translate k f hf) b.derivative X :=
        kFiniteLie_tmul _ _ _ _ z X
      rw [h1, LinearMap.smul_apply]
      refine W.smul_mem z (Submodule.mem_span_singleton.mpr
        ⟨rightDerivative (matrixModel F 1) X χ 1, ?_⟩)
      apply Subtype.ext
      change rightDerivative (matrixModel F 1) X χ 1 • χ = rightDerivative (matrixModel F 1) X χ
      exact (hD X).symm
    | add Y₁ Y₂ h₁ h₂ =>
      rw [map_add, LinearMap.add_apply]
      exact W.add_mem h₁ h₂
  have hW0 : W ≠ ⊥ := by
    intro h
    have hχW : χ' ∈ W := Submodule.mem_span_singleton_self χ'
    rw [h, Submodule.mem_bot] at hχW
    have h1 : χ 1 = 0 := congrFun (congrArg Subtype.val hχW) 1
    rw [hχ1] at h1
    exact one_ne_zero h1
  have hWtop : W = ⊤ := (hirr.2 W hWK hWL).resolve_left hW0
  have hfW : (⟨f, hf⟩ : b.KFinite) ∈ W := hWtop ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hfW
  exact ⟨a, (congrArg Subtype.val ha).symm⟩

/-- The `K`-finite functions of an irreducible admissible block of `GL_1(F)` are the multiples
of one function `χ` with `χ(1) = 1` and `χ(g h) = χ(g) χ(h)`, a character of `GL_1(F)`. -/
theorem exists_character (b : Block F 1) (hb : b.IsIrreducibleAdmissible) :
    ∃ χ : Langlands.GeneralLinear 1 F → ℂ, χ ∈ b.KFinite ∧ χ 1 = 1 ∧
      (∀ g h, χ (g * h) = χ g * χ h) ∧ ∀ f ∈ b.KFinite, ∃ c : ℂ, f = c • χ := by
  obtain ⟨f₁, hf₁K, hf₁0, hf₁eig⟩ := exists_kEigenvector b hb.1.1
  obtain ⟨lam, hlam, hf₁lam⟩ :=
    exists_kCharacter (b.smooth f₁ hf₁K.1).continuous hf₁0 hf₁eig
  have hfd := finiteDimensional_isotypic b hb.2 lam hlam
  set S : Submodule ℂ (Langlands.GeneralLinear 1 F → ℂ) :=
    b.KFinite ⊓ ⨅ u : Matrix.unitaryGroup (Fin 1) F,
      LinearMap.ker (R (Unitary.toUnits u) - lam u • 1) with hS
  have hmemS : ∀ f, f ∈ S ↔ f ∈ b.KFinite ∧ ∀ u, R (Unitary.toUnits u) f = lam u • f := by
    intro f
    simp only [hS, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
  have hST : ∀ h : Langlands.GeneralLinear 1 F, ∀ f ∈ S, R h f ∈ S := by
    intro h f hf
    obtain ⟨hfK, hfeig⟩ := (hmemS f).1 hf
    refine (hmemS _).2 ⟨rightTranslation_mem_kFinite b h hfK, fun u => ?_⟩
    rw [rightTranslation_comm, hfeig u, map_smul]
  have hS0 : S ≠ ⊥ := by
    intro h
    have hf₁S : f₁ ∈ S := (hmemS f₁).2 ⟨hf₁K, hf₁lam⟩
    rw [h, Submodule.mem_bot] at hf₁S
    exact hf₁0 hf₁S
  obtain ⟨χ, hχK, hχ1, hχR⟩ := exists_translation_eigenfunction b S hS0 inf_le_left hST
  refine ⟨χ, hχK, hχ1, fun g h => ?_, fun f hf => eq_smul_of_irreducible b hb.1 hχK hχ1 hχR hf⟩
  have h1 := congrFun (hχR h) g
  change χ (g * h) = χ h * χ g at h1
  rw [h1, mul_comm]

end Langlands.NormalizedIntertwining.Archimedean.GLOneBlock
