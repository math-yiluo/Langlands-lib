import Langlands.Representation.NormalizedIntertwining.Archimedean.Presentations

/-!
# A block is the segment quotient of length one of itself

For any block `δ` of `GL_d(F)`, the induction `I(δ, 0)` from the one-block shape is the
`(𝔤, K)`-module of `δ` itself. Hence an irreducible admissible block `δ` satisfies
`IsSegmentQuotient δ δ 0` (segment of length one, exponent `0`). For a discrete series `δ`,
this says that `δ` is MW's `J(δ, 0, 0)` (MW 1989, §I.5, p. 612). See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis

open scoped Manifold ContDiff Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F]

/-- Equal spaces of functions have the same `(𝔤, K)`-module: the identification of their
`K`-finite functions is a map of `(𝔤, K)`-modules. -/
theorem ofEq_mem_coefficientIntertwiners {N : ℕ}
    {V W : Submodule ℂ (Langlands.GeneralLinear N F → ℂ)} (hVW : V = W)
    (hV : ∀ f ∈ V, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (hVK : ∀ k ∈ unitaryCompact F N, ∀ f ∈ V,
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k f ∈ V)
    (hVX : ∀ (X : Matrix (Fin N) (Fin N) F), ∀ f ∈ V, rightDerivative (matrixModel F N) X f ∈ V)
    (hW : ∀ f ∈ W, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (hWK : ∀ k ∈ unitaryCompact F N, ∀ f ∈ W,
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k f ∈ W)
    (hWX : ∀ (X : Matrix (Fin N) (Fin N) F), ∀ f ∈ W, rightDerivative (matrixModel F N) X f ∈ W) :
    (LinearEquiv.ofEq _ _
        (congrArg (fun U => kFiniteFunctions U (unitaryCompact F N)) hVW)).toLinearMap ∈
      HarishChandraPair.coefficientIntertwiners (kFiniteRep V hVK) (kFiniteLie V hV hVK hVX)
        (kFiniteRep W hWK) (kFiniteLie W hW hWK hWX) := by
  subst hVW
  rw [HarishChandraPair.mem_coefficientIntertwiners]
  exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

namespace OneBlock

variable {d : ℕ} (hd : 0 < d) (h : (0 + 1) * d = d)

/-- The only block of the one-block shape. -/
def i₀ : Fin (repeatedShape 0 d hd h).length := ⟨0, Nat.succ_pos 0⟩

theorem eq_i₀ (j : Fin (repeatedShape 0 d hd h).length) : j = i₀ hd h :=
  Fin.ext (Nat.lt_one_iff.mp j.2)

theorem prod_eq (φ : Fin (repeatedShape 0 d hd h).length → ℂ) : ∏ j, φ j = φ (i₀ hd h) :=
  Fintype.prod_eq_single _ fun j hj => (hj (eq_i₀ hd h j)).elim

theorem index_val (a : Fin d) : ((repeatedShape 0 d hd h).index (i₀ hd h) a : ℕ) = a := by
  simp only [BlockShape.index, BlockShape.indexEquiv, Function.Embedding.coeFn_mk,
    Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  exact finSigmaFinEquiv_one _

theorem eq_index (x : Fin d) : x = (repeatedShape 0 d hd h).index (i₀ hd h) x :=
  Fin.ext (index_val hd h x).symm

theorem leviEmbedding_eq (m : (repeatedShape 0 d hd h).Levi F) :
    (repeatedShape 0 d hd h).leviEmbedding F m = m (i₀ hd h) := by
  apply Units.ext
  ext x y
  have := (repeatedShape 0 d hd h).leviEmbedding_apply_same F m (i₀ hd h) x y
  rwa [← eq_index hd h x, ← eq_index hd h y] at this

theorem eq_one_of_mem_unipotentSubgroup (u : Langlands.GeneralLinear d F)
    (hu : u ∈ (repeatedShape 0 d hd h).unipotentSubgroup F) : u = 1 := by
  obtain ⟨-, hdiag⟩ := ((repeatedShape 0 d hd h).mem_unipotentSubgroup_iff F u).1 hu
  apply Units.ext
  ext x y
  have := hdiag (i₀ hd h) x y
  rw [← eq_index hd h x, ← eq_index hd h y] at this
  rw [this]
  split_ifs with hxy
  · have hxy' : x = y := hxy
    subst hxy'
    simp
  · have hxy' : x ≠ y := hxy
    simp [Matrix.one_apply_ne hxy']

theorem inducingCharacter_eq_one (m : (repeatedShape 0 d hd h).Levi F) :
    inducingCharacter (repeatedShape 0 d hd h)
      (fun c => ((-((0 : ℕ) : ℝ) / 2 + (0 : ℕ) - (c : ℕ) : ℝ) : ℂ)) m = 1 := by
  unfold inducingCharacter
  apply Finset.prod_eq_one
  intro i _
  have hi := eq_i₀ hd h i
  have hlt : ∀ j : Fin (repeatedShape 0 d hd h).length, ¬ i < j ∧ ¬ j < i := fun j => by
    rw [hi, eq_i₀ hd h j]
    exact ⟨lt_irrefl _, lt_irrefl _⟩
  have hb : blockHalfExponent (repeatedShape 0 d hd h).size i = 0 := by
    unfold blockHalfExponent
    rw [Finset.sum_eq_zero fun j hj => absurd (Finset.mem_filter.1 hj).2 (hlt j).1,
      Finset.sum_eq_zero fun j hj => absurd (Finset.mem_filter.1 hj).2 (hlt j).2]
    simp
  simp [hb]

/-- The induced space `I(δ, 0)` from the one-block shape is the space of `δ`. -/
theorem inducedSpace_eq (δ : Block F d) :
    inducedSpace (B := repeatedShape 0 d hd h) (fun _ => δ)
      (fun c => ((-((0 : ℕ) : ℝ) / 2 + (0 : ℕ) - (c : ℕ) : ℝ) : ℂ)) = δ.space := by
  have hcov : ∀ f ∈ δ.space, f ∈ covariantFunctions (B := repeatedShape 0 d hd h)
      (fun _ => δ) (fun c => ((-((0 : ℕ) : ℝ) / 2 + (0 : ℕ) - (c : ℕ) : ℝ) : ℂ)) := by
    intro f hf
    refine ⟨fun u hu g => by rw [eq_one_of_mem_unipotentSubgroup hd h u hu, one_mul],
      fun g => ?_⟩
    have hs : slice (repeatedShape 0 d hd h)
        (fun c => ((-((0 : ℕ) : ℝ) / 2 + (0 : ℕ) - (c : ℕ) : ℝ) : ℂ)) f g =
        fun m => ∏ i, ((fun _ => (⟨Whittaker.rightTranslation ℂ _ g f, δ.translate g f hf⟩ :
          δ.space)) i : Langlands.GeneralLinear d F → ℂ) (m i) := by
      funext m
      simp only [slice]
      rw [inducingCharacter_eq_one, leviEmbedding_eq, prod_eq hd h]
      simp [Whittaker.rightTranslation]
    rw [hs]
    exact Submodule.subset_span ⟨_, rfl⟩
  ext f
  constructor
  · rintro ⟨-, hf⟩
    have h0 := (hf []).2 1
    let Φ : ((repeatedShape 0 d hd h).Levi F → ℂ) →ₗ[ℂ] (Langlands.GeneralLinear d F → ℂ) :=
      { toFun := fun φ g => φ (fun _ => g)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hΦ : leviProduct (B := repeatedShape 0 d hd h) (fun _ => δ) ≤ δ.space.comap Φ := by
      apply Submodule.span_le.mpr
      rintro φ ⟨v, rfl⟩
      change (fun g => ∏ i, (v i).1 g) ∈ δ.space
      simp only [prod_eq hd h]
      exact (v (i₀ hd h)).2
    have hsl : ∀ m : (repeatedShape 0 d hd h).Levi F, slice (repeatedShape 0 d hd h)
        (fun c => ((-((0 : ℕ) : ℝ) / 2 + (0 : ℕ) - (c : ℕ) : ℝ) : ℂ))
        (iteratedRightDerivative F [] f) 1 m = f (m (i₀ hd h)) := by
      intro m
      simp only [slice]
      rw [inducingCharacter_eq_one, leviEmbedding_eq, inv_one, one_mul]
      exact congrArg f (mul_one _)
    have hfeq : Φ (slice (repeatedShape 0 d hd h)
        (fun c => ((-((0 : ℕ) : ℝ) / 2 + (0 : ℕ) - (c : ℕ) : ℝ) : ℂ))
        (iteratedRightDerivative F [] f) 1) = f :=
      funext fun g => hsl (fun _ => g)
    rw [← hfeq]
    exact hΦ h0
  · intro hf
    refine ⟨δ.smooth f hf, fun Xs => hcov _ ?_⟩
    induction Xs with
    | nil => exact hf
    | cons X Xs ih => exact δ.derivative X _ ih

end OneBlock

/-- An irreducible admissible block `δ` of `GL_d(F)` is the segment quotient of length one of
itself. The induction `I(δ, 0)` from the one-block shape is the `(𝔤, K)`-module of `δ` (this
identification holds for any block), and the identity map is the required surjection. For a
discrete series `δ`, this is MW's `J(δ, 0, 0)` (§I.5, p. 612). -/
theorem isSegmentQuotient_self_zero {d : ℕ} (δ : Block F d) (hδ : δ.IsIrreducibleAdmissible)
    (hd : 0 < d) (h : (0 + 1) * d = d) : IsSegmentQuotient δ δ 0 hd h (-((0 : ℕ) : ℝ) / 2) := by
  have heq := OneBlock.inducedSpace_eq hd h δ
  exact ⟨hδ, (LinearEquiv.ofEq _ _
    (congrArg (fun U => kFiniteFunctions U (unitaryCompact F d)) heq)).toLinearMap,
    ofEq_mem_coefficientIntertwiners heq (fun _ hf => hf.1)
      (fun k _ _ hf => rightTranslation_mem_inducedSpace hf k)
      (fun X _ hf => rightDerivative_mem_inducedSpace hf X) δ.smooth
      (fun k _ f hf => δ.translate k f hf) δ.derivative,
    (LinearEquiv.ofEq _ _ _).surjective⟩

end Langlands.NormalizedIntertwining.Archimedean
