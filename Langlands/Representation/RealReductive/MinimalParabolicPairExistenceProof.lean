import Langlands.Representation.RealReductive.MinimalParabolicPairExistenceStatement
import Langlands.Representation.RealReductive.IwasawaLieAlgebra
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Algebra.Module.Submodule.Union

/-! # Existence of a minimal parabolic pair

`minimalParabolicPairExistence` proves `MinimalParabolicPairExistenceStatement`: a subspace
`𝔞` of `†`-fixed elements of `𝔤` that is maximal among the commutative ones, with an
element `H₀ ∈ 𝔞` whose commutant in `𝔸` is the commutant of `𝔞`, is the split part of a
minimal parabolic pair (Wallach 1988, §2.1.6, printed pp. 44–45). -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

universe u v

open Module.End
open Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

section Regular

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {A : Type*} [AddCommGroup A] [Module ℝ A]

/-- A linear family `T` of commuting operators that are symmetric for a positive definite
symmetric bilinear form `B` has a member `T H₀` whose kernel is the common kernel of the
family. -/
theorem exists_ker_le_of_isSymm_of_commute (B : LinearMap.BilinForm ℝ E)
    (hBsymm : ∀ x y, B x y = B y x) (hBpos : ∀ x, x ≠ 0 → 0 < B x x)
    (T : A →ₗ[ℝ] Module.End ℝ E) (hT : ∀ H x y, B (T H x) y = B x (T H y))
    (hc : ∀ H H', Commute (T H) (T H')) :
    ∃ H₀ : A, ∀ v : E, T H₀ v = 0 → ∀ H : A, T H v = 0 := by
  classical
  let core : InnerProductSpace.Core ℝ E :=
    { inner := fun x y => B x y
      conj_inner_symm := fun x y => hBsymm y x
      re_inner_nonneg := fun x => by
        by_cases hx : x = 0
        · subst x
          change 0 ≤ B 0 0
          simp
        · exact (hBpos x hx).le
      add_left := fun x y z => by
        change B (x + y) z = B x z + B y z
        rw [map_add, LinearMap.add_apply]
      smul_left := fun x y r => by
        change B (r • x) y = r * B x y
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      definite := fun x hx => by
        by_contra h
        exact (hBpos x h).ne' hx }
  let := core.toNormedAddCommGroup
  let := InnerProductSpace.ofCore (show PreInnerProductSpace.Core ℝ E from inferInstance)
  have hsymm (H : A) : (T H).IsSymmetric := fun x y => hT H x y
  let V : (A → ℝ) → Submodule ℝ E := fun χ => ⨅ H, eigenspace (T H) (χ H)
  have hmemV (χ : A → ℝ) (w : E) : w ∈ V χ ↔ ∀ H, T H w = χ H • w := by
    simp only [V, Submodule.mem_iInf, mem_eigenspace_iff]
  have htop : ⨆ χ, V χ = ⊤ :=
    LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute (T := fun H => T H) hsymm
      (fun H H' _ => hc H H')
  have hind : iSupIndep V :=
    (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces (T := fun H => T H) hsymm).independent
  have hfin : {χ | V χ ≠ ⊥}.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep hind
  let ι := {χ : A → ℝ // V χ ≠ ⊥ ∧ χ ≠ 0}
  have : Finite ι :=
    Set.Finite.to_subtype (s := {χ : A → ℝ | V χ ≠ ⊥ ∧ χ ≠ 0})
      (hfin.subset fun χ hχ => hχ.1)
  have hne (χ : ι) : ∃ w ∈ V χ.1, w ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot χ.2.1
  choose w hwV hw0 using hne
  let p : ι → Submodule ℝ A := fun χ => LinearMap.ker (LinearMap.applyₗ (w χ) ∘ₗ T)
  have hp (χ : ι) : p χ ≠ ⊤ := by
    obtain ⟨H, hH⟩ := Function.ne_iff.mp χ.2.2
    intro htop'
    have hHp : H ∈ p χ := htop' ▸ Submodule.mem_top
    have h0 : T H (w χ) = 0 := hHp
    rw [(hmemV _ _).mp (hwV χ) H] at h0
    exact smul_ne_zero hH (hw0 χ) h0
  obtain ⟨H₀, hH₀⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  have hχH₀ (χ : A → ℝ) (hχ : V χ ≠ ⊥) (hχ0 : χ ≠ 0) : χ H₀ ≠ 0 := by
    intro h
    apply hH₀ ⟨χ, hχ, hχ0⟩
    change T H₀ (w ⟨χ, hχ, hχ0⟩) = 0
    have hw := (hmemV χ _).mp (hwV ⟨χ, hχ, hχ0⟩) H₀
    rw [hw, h, zero_smul]
  let K := eigenspace (T H₀) 0
  let W := ⨆ (χ : A → ℝ) (_ : χ ≠ 0), V χ
  have hV0K : V 0 ≤ K := iInf_le (fun H => eigenspace (T H) ((0 : A → ℝ) H)) H₀
  have hsup : V 0 ⊔ W = ⊤ := by
    refine top_unique (htop ▸ iSup_le fun χ => ?_)
    by_cases hχ : χ = 0
    · subst hχ
      exact le_sup_left
    · exact (le_biSup (fun χ : A → ℝ => V χ) hχ).trans le_sup_right
  have hWle : W ≤ ⨆ (μ : ℝ) (_ : μ ≠ 0), eigenspace (T H₀) μ := by
    refine iSup₂_le fun χ hχ0 => ?_
    by_cases hχ : V χ = ⊥
    · rw [hχ]
      exact bot_le
    · exact (iInf_le (fun H => eigenspace (T H) (χ H)) H₀).trans
        (le_biSup (fun μ : ℝ => eigenspace (T H₀) μ) (hχH₀ χ hχ hχ0))
  have hdisj : Disjoint K W := ((eigenspaces_iSupIndep (T H₀)) 0).mono_right hWle
  have hK : K ≤ V 0 := by
    have h := sup_inf_assoc_of_le W hV0K
    rw [hsup, top_inf_eq, hdisj.symm.eq_bot, sup_bot_eq] at h
    exact h.le
  refine ⟨H₀, fun x hx H => ?_⟩
  have hxV : x ∈ V 0 := hK (mem_eigenspace_iff.mpr (by rw [hx, zero_smul]))
  rw [(hmemV 0 x).mp hxV H, Pi.zero_apply, zero_smul]

end Regular

namespace RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- A commutative subspace `𝔞` of `†`-fixed elements of `𝔸` has an element `H₀` whose
commutant in `𝔸` is the commutant of `𝔞`. -/
theorem exists_regular_of_commute (a : Submodule ℝ 𝔸) (hdag : ∀ X ∈ a, R.dagger X = X)
    (hcomm : ∀ X ∈ a, ∀ Y ∈ a, X * Y = Y * X) :
    ∃ H₀ ∈ a, ∀ Y : 𝔸, H₀ * Y = Y * H₀ → ∀ H ∈ a, H * Y = Y * H := by
  let B := involutionTraceForm R.dagger
  let T : a →ₗ[ℝ] Module.End ℝ 𝔸 := (LinearMap.mul ℝ 𝔸 - (LinearMap.mul ℝ 𝔸).flip) ∘ₗ a.subtype
  have hT (H : a) (x : 𝔸) : T H x = (H : 𝔸) * x - x * H := rfl
  have hTs (H : a) (x y : 𝔸) : B (T H x) y = B x (T H y) := by
    have h := hdag H H.property
    simp only [hT, map_sub, LinearMap.sub_apply, B]
    rw [involutionTraceForm_mul_left R.dagger (H : 𝔸) x y,
      involutionTraceForm_mul_right R.dagger (H : 𝔸) x y, h]
  have hTc (H H' : a) : Commute (T H) (T H') := by
    have h := hcomm H H.property H' H'.property
    ext x
    simp only [Module.End.mul_apply, hT, mul_sub, sub_mul, ← mul_assoc, h]
    simp only [mul_assoc, h]
    abel
  obtain ⟨H₀, hH₀⟩ := exists_ker_le_of_isSymm_of_commute B (involutionTraceForm_comm R.dagger)
    (fun x hx => involutionTraceForm_self_pos R.dagger_isPositive hx) T hTs hTc
  refine ⟨H₀, H₀.property, fun Y hY H hH => ?_⟩
  have h := hH₀ Y (by rw [hT, hY, sub_self]) ⟨H, hH⟩
  rw [hT] at h
  exact sub_eq_zero.mp h

end RealReductiveGroup

open RealReductiveGroup in
/-- **Existence of a minimal parabolic pair** (Wallach 1988, §2.1.6, printed pp. 44–45). -/
theorem minimalParabolicPairExistence : MinimalParabolicPairExistenceStatement.{u, v} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R
  let C : Set (Submodule ℝ 𝔸) := {a | a ≤ R.lieAlgebra.toSubmodule ∧
    (∀ X ∈ a, R.dagger X = X) ∧ ∀ X ∈ a, ∀ Y ∈ a, X * Y = Y * X}
  have hC : (⊥ : Submodule ℝ 𝔸) ∈ C := by
    refine ⟨bot_le, fun X hX => ?_, fun X hX Y hY => ?_⟩
    · rw [(Submodule.mem_bot ℝ).mp hX, AlgebraInvolution.apply_zero]
    · rw [(Submodule.mem_bot ℝ).mp hX, zero_mul, mul_zero]
  obtain ⟨a, ⟨haL, hadag, hacomm⟩, hmax⟩ := wellFounded_gt.has_min C ⟨⊥, hC⟩
  have key : ∀ X ∈ R.lieAlgebra, R.dagger X = X → (∀ H ∈ a, H * X = X * H) → X ∈ a := by
    intro X hXL hXd hXc
    by_contra hXa
    let b := a ⊔ ℝ ∙ X
    have hbC : b ∈ C := by
      refine ⟨sup_le haL (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hXL)),
        fun Y hY => ?_, fun Y hY Z hZ => ?_⟩
      · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hY
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
        rw [AlgebraInvolution.apply_add, AlgebraInvolution.apply_smul, hadag y hy, hXd]
      · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hY
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
        obtain ⟨y', hy', z', hz', rfl⟩ := Submodule.mem_sup.mp hZ
        obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.mp hz'
        have h1 := hacomm y hy y' hy'
        have h2 := hXc y hy
        have h3 := hXc y' hy'
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h1, h2, h3]
        module
    have hlt : a < b := lt_of_le_of_ne le_sup_left fun h =>
      hXa (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self X))
    exact hmax b hbC hlt
  obtain ⟨H₀, hH₀a, hreg⟩ := R.exists_regular_of_commute a hadag hacomm
  refine ⟨{ splitPart := a
            splitPart_le := haL
            dagger_eq := hadag
            commute := hacomm
            mem_splitPart := fun X hXL hXd hX => key X hXL hXd fun H hH =>
              (hX H (haL hH) fun H' hH' => hacomm H' hH' H hH).symm
            regular := H₀
            regular_mem := hH₀a
            regular_spec := fun Y _ hY => hreg Y hY }, ?_⟩
  exact key

end Langlands.RealReductive
