import Langlands.Representation.RealReductive.ParabolicIwasawa
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-!
# The contracting subgroup of a parabolic pair is `N`, and `G = K M A N`

For a parabolic pair `P` of a linear real reductive group `R : RealReductiveGroup 𝔸 G`, with
regular element `H₀ = P.regular`, `q = exp H₀ = P.regularUnit` and nilradical
`𝔫 = P.nilradical = ⊕_{α > 0} 𝔤_α`, this module proves:

* `mem_nilradical_of_mem_eigenspace`, `iwasawaNilpotentSpace_le_nilradical`,
  `contractLie_le_nilradical`: each eigenvector of `ad H₀` in `𝔤` for a positive eigenvalue lies
  in `𝔫`, and so does the sum of the positive eigenspaces, the subspace of vectors of `𝔤`
  contracted to zero by conjugation by the inverse powers of `q`;
* `contractUnits_eq_map_nilradicalSubgroup`: the contracting subgroup
  `N_q = {u | q⁻ᵐ u qᵐ → 1}` of the image of `G` in `𝔸ˣ` (`P.contractUnits`, module
  `ParabolicContraction`) is the image of the nilradical subgroup `N = P.nilradicalSubgroup`;
* `exists_eq_mul_mul_leviSubgroup`: `G = K Z_G(A) N`, and `exists_eq_mul_mul_mul`:
  `G = K M A N`, every `g ∈ G` being `k m exp(H) n` with `k ∈ K`, `m ∈ M = P.zeroLeviSubgroup`,
  `H ∈ 𝔞` and `n ∈ N`.

The first item uses the joint eigenspace decomposition of the commuting operators `ad H`,
`H ∈ 𝔞`, which are symmetric for the positive trace form `involutionTraceForm R.dagger`
(`LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute`): a joint eigenvector with eigenvalue
`μ > 0` for `ad H₀` lies in a root space `𝔤_α` with `α(H₀) = μ`. The second combines it with the
bijectivity of `exp` from the Lie algebra of a contracting subgroup onto that subgroup
(`bijOn_expUnit_contractionSubgroup`) and the identification of that Lie algebra with the
positive eigenspaces of `ad H₀` (`lieSubmodule_iwasawa_contraction`). The decompositions of `G`
follow from `G = K Z_G(A) N_q` (module `ParabolicIwasawa`) and `Z_G(A) = M A` (module
`ParabolicLanglands`).

Knapp, *Representation Theory of Semisimple Groups* (1986), Ch. VII, §1, induces from the
parabolic subgroup `MAN` and uses the decomposition `G = K M A N` for the compact picture.
-/

set_option autoImplicit false

noncomputable section

open scoped Function

universe u v

namespace Langlands.RealReductive

open Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ParabolicPair

private theorem lie_lie_comm {A : Type*} [Ring A] {a b : A} (x : A) (h : a * b = b * a) :
    a * (b * x - x * b) - (b * x - x * b) * a = b * (a * x - x * a) - (a * x - x * a) * b := by
  have e : a * (b * x - x * b) - (b * x - x * b) * a - (b * (a * x - x * a) - (a * x - x * a) * b)
      = (a * b - b * a) * x + x * (b * a - a * b) := by noncomm_ring
  simp only [h, sub_self, zero_mul, mul_zero, add_zero] at e
  exact sub_eq_zero.mp e

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-! ## Positive eigenvectors of `ad H₀` lie in the nilradical -/

/-- **The positive eigenvectors of `ad H₀` lie in `𝔫`**: if `Y ∈ 𝔤` and `[H₀, Y] = μ Y` with
`μ > 0`, then `Y` is a sum of root vectors for roots `α` with `α(H₀) = μ`, hence lies in the
nilradical `𝔫`. The operators `ad H`, `H ∈ 𝔞`, commute and are symmetric for the positive trace
form, so `𝔤` is the sum of their joint eigenspaces. -/
theorem mem_nilradical_of_mem_eigenspace {μ : ℝ} (hμ : 0 < μ) {Y : R.lieAlgebra}
    (hY : Y ∈ (LieAlgebra.ad ℝ R.lieAlgebra P.regularLie).eigenspace μ) :
    (Y : 𝔸) ∈ P.nilradical := by
  let B := involutionTraceForm R.dagger
  have hpos (X : R.lieAlgebra) (hX : X ≠ 0) : 0 < B (X : 𝔸) X :=
    involutionTraceForm_self_pos R.dagger_isPositive (by
      intro h
      exact hX (Subtype.ext h))
  let core : InnerProductSpace.Core ℝ R.lieAlgebra :=
    { inner := fun X Y => B (X : 𝔸) Y
      conj_inner_symm := fun X Y => involutionTraceForm_comm R.dagger Y X
      re_inner_nonneg := fun X => by
        by_cases hX : X = 0
        · subst X
          change 0 ≤ B 0 0
          simp
        · exact (hpos X hX).le
      add_left := fun X Y Z => by
        change B ((X : 𝔸) + Y) Z = B X Z + B Y Z
        rw [map_add, LinearMap.add_apply]
      smul_left := fun X Y r => by
        change B (r • (X : 𝔸)) Y = r * B X Y
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      definite := fun X hX => by
        by_contra h
        exact (hpos X h).ne' hX }
  let := core.toNormedAddCommGroup
  let := InnerProductSpace.ofCore (show PreInnerProductSpace.Core ℝ R.lieAlgebra from inferInstance)
  let T : P.splitPart → Module.End ℝ R.lieAlgebra := fun H =>
    LieAlgebra.ad ℝ R.lieAlgebra ⟨H, P.splitPart_le H.2⟩
  have hT : ∀ H, (T H).IsSymmetric := by
    intro H X Y
    change B ((H : 𝔸) * X - X * H) Y = B X ((H : 𝔸) * Y - Y * H)
    have h := P.dagger_eq _ H.2
    simp only [map_sub, LinearMap.sub_apply, B]
    rw [involutionTraceForm_mul_left R.dagger (H : 𝔸) (X : 𝔸) (Y : 𝔸),
      involutionTraceForm_mul_right R.dagger (H : 𝔸) (X : 𝔸) (Y : 𝔸), h]
  have hc : Pairwise (Commute on T) := by
    intro H H' _
    refine LinearMap.ext fun X => Subtype.ext ?_
    change (H : 𝔸) * ((H' : 𝔸) * X - X * H') - ((H' : 𝔸) * X - X * H') * H =
      (H' : 𝔸) * ((H : 𝔸) * X - X * H) - ((H : 𝔸) * X - X * H) * H'
    exact lie_lie_comm _ (P.commute _ H.2 _ H'.2)
  have htop := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hT hc
  let J : (P.splitPart → ℝ) → Submodule ℝ R.lieAlgebra := fun χ =>
    ⨅ H, Module.End.eigenspace (T H) (χ H)
  let H₀ : P.splitPart := P.regularElement
  let E : ℝ → Submodule ℝ R.lieAlgebra := fun ν => Module.End.eigenspace (T H₀) ν
  have hJE : ∀ χ, J χ ≤ E (χ H₀) := fun χ => iInf_le (fun H => Module.End.eigenspace (T H) (χ H)) H₀
  have hYmem : Y ∈ (⨆ χ, ⨆ (_ : χ H₀ = μ), J χ) ⊔ ⨆ χ, ⨆ (_ : ¬ χ H₀ = μ), J χ := by
    rw [← iSup_split J (fun χ => χ H₀ = μ)]
    change Y ∈ ⨆ χ : P.splitPart → ℝ, ⨅ H, Module.End.eigenspace (T H) (χ H)
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hYmem
  have h1E : (⨆ χ, ⨆ (_ : χ H₀ = μ), J χ) ≤ E μ :=
    iSup₂_le fun χ hχ => hχ ▸ hJE χ
  have h2E : (⨆ χ, ⨆ (_ : ¬ χ H₀ = μ), J χ) ≤ ⨆ ν, ⨆ (_ : ν ≠ μ), E ν :=
    iSup₂_le fun χ hχ => (hJE χ).trans (le_iSup₂_of_le (χ H₀) hχ le_rfl)
  have hy₂E : y₂ ∈ E μ := by
    have h := (E μ).sub_mem hY (h1E hy₁)
    rwa [add_sub_cancel_left] at h
  have hy₂0 : y₂ = 0 :=
    (Submodule.disjoint_def.mp (iSupIndep_def.mp (Module.End.eigenspaces_iSupIndep (T H₀)) μ))
      y₂ hy₂E (h2E hy₂)
  subst hy₂0
  rw [add_zero]
  have key : (⨆ χ, ⨆ (_ : χ H₀ = μ), J χ) ≤
      P.nilradical.comap R.lieAlgebra.toSubmodule.subtype := by
    refine iSup₂_le fun χ hχ => ?_
    by_cases hJ : J χ = ⊥
    · rw [hJ]
      exact bot_le
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    have hev : ∀ w ∈ J χ, ∀ H : P.splitPart,
        (H : 𝔸) * (w : 𝔸) - (w : 𝔸) * H = χ H • (w : 𝔸) := fun w hw H =>
      congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hw H))
    have hv0' : (v : 𝔸) ≠ 0 := fun h => hv0 (Subtype.ext h)
    have hadd : ∀ H H' : P.splitPart, χ (H + H') = χ H + χ H' := by
      intro H H'
      apply smul_left_injective ℝ hv0'
      change χ (H + H') • (v : 𝔸) = (χ H + χ H') • (v : 𝔸)
      rw [← hev v hv (H + H'), add_smul, ← hev v hv H, ← hev v hv H', Submodule.coe_add]
      noncomm_ring
    have hsmul : ∀ (c : ℝ) (H : P.splitPart), χ (c • H) = c * χ H := by
      intro c H
      apply smul_left_injective ℝ hv0'
      change χ (c • H) • (v : 𝔸) = (c * χ H) • (v : 𝔸)
      rw [← hev v hv (c • H), mul_smul, ← hev v hv H, Submodule.coe_smul, smul_mul_assoc,
        mul_smul_comm, smul_sub]
    let α : Module.Dual ℝ P.splitPart :=
      { toFun := χ
        map_add' := hadd
        map_smul' := fun c H => by simpa using hsmul c H }
    have hroot : ∀ w ∈ J χ, (w : 𝔸) ∈ P.rootSpace α := by
      intro w hw
      refine Submodule.mem_inf.mpr ⟨w.2, (Submodule.mem_iInf _).mpr fun H => ?_⟩
      rw [LinearMap.mem_ker]
      simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        LinearMap.smul_apply, LinearMap.id_apply]
      rw [hev w hw H]
      exact sub_self _
    have hα : α ∈ P.positiveRoots := by
      refine ⟨⟨fun h0 => ?_, fun hb => ?_⟩, ?_⟩
      · have h := LinearMap.congr_fun h0 H₀
        change χ H₀ = 0 at h
        rw [hχ] at h
        exact hμ.ne' h
      · apply hv0'
        have h := hroot v hv
        rw [hb] at h
        exact (Submodule.mem_bot ℝ).mp h
      · change 0 < χ H₀
        rw [hχ]
        exact hμ
    intro w hw
    exact (le_iSup₂ (f := fun α (_ : α ∈ P.positiveRoots) => P.rootSpace α) α hα) (hroot w hw)
  exact key hy₁

/-- The sum of the positive eigenspaces of `ad H₀` in `𝔤` lies in `𝔫`. -/
theorem iwasawaNilpotentSpace_le_nilradical :
    (R.iwasawaNilpotentSpace P.regularLie).map R.lieAlgebra.toSubmodule.subtype ≤
      P.nilradical := by
  rw [Submodule.map_le_iff_le_comap]
  exact iSup_le fun μ Y hY => P.mem_nilradical_of_mem_eigenspace μ.2 hY

/-- The vectors of `𝔤` contracted by the inverse powers of `q = exp H₀` lie in `𝔫`. -/
theorem contractLie_le_nilradical : P.contractLie ≤ P.nilradical := by
  intro X hX
  have h : (⟨X, hX.1⟩ : R.lieAlgebra) ∈ R.iwasawaNilpotentSpace P.regularLie := by
    rw [← R.contractionSpace_comap_lieAlgebra (R.mem_pSpace.mpr P.dagger_regular)]
    exact hX.2
  exact P.iwasawaNilpotentSpace_le_nilradical ⟨_, h, rfl⟩

/-! ## `N_q` is the image of `N` -/

/-- **`N_q ⊆ N`**: every element of the contracting subgroup `N_q` is the image of an element
of the nilradical subgroup `N`. -/
theorem contractUnits_le_map_nilradicalSubgroup :
    P.contractUnits ≤ P.nilradicalSubgroup.map R.toUnits := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  intro n hn
  have hq : expUnit 𝔸 (P.regularLie : 𝔸) ∈ R.toUnits.range :=
    ⟨R.exp P.regularLie, R.toUnits_exp _⟩
  obtain ⟨x, hx, rfl⟩ := (bijOn_expUnit_contractionSubgroup R.isClosed_range hq).surjOn hn
  have hx' : x ∈ (R.iwasawaNilpotentSpace P.regularLie).map R.lieAlgebra.toSubmodule.subtype := by
    rw [← R.lieSubmodule_iwasawa_contraction (R.mem_pSpace.mpr P.dagger_regular)]
    exact hx
  obtain ⟨Y, hY, rfl⟩ := hx'
  exact ⟨R.exp Y,
    P.exp_mem_nilradicalSubgroup (P.iwasawaNilpotentSpace_le_nilradical ⟨Y, hY, rfl⟩),
    R.toUnits_exp Y⟩

/-- **`N_q = N`** in the unit group. -/
theorem contractUnits_eq_map_nilradicalSubgroup :
    P.contractUnits = P.nilradicalSubgroup.map R.toUnits := by
  refine le_antisymm P.contractUnits_le_map_nilradicalSubgroup ?_
  rintro _ ⟨n, hn, rfl⟩
  exact P.toUnits_mem_contractUnits_of_mem_nilradicalSubgroup hn

/-! ## `G = K Z_G(A) N = K M A N` -/

/-- **`G = K Z_G(A) N`**: every `g ∈ G` is `k z n` with `k ∈ K`, `z ∈ Z_G(A)` and `n ∈ N`. -/
theorem exists_eq_mul_mul_leviSubgroup (g : G) :
    ∃ k ∈ R.maximalCompact, ∃ z ∈ P.leviSubgroup, ∃ n ∈ P.nilradicalSubgroup, k * z * n = g := by
  obtain ⟨k', ⟨k, rfl⟩, s, hs, hks⟩ := P.exists_compact_mul_parabolicUnits ⟨g, rfl⟩
  obtain ⟨z', hz', n', hn', rfl⟩ := P.mem_parabolicUnits_iff.mp hs
  obtain ⟨z, rfl⟩ := (P.mem_leviUnits.mp hz').1
  obtain ⟨n, hn, rfl⟩ := P.contractUnits_le_map_nilradicalSubgroup hn'
  refine ⟨k, k.2, z, P.toUnits_mem_leviUnits_iff.mp hz', n, hn, R.isEmbedding.injective ?_⟩
  rw [map_mul, map_mul, ← hks, R.compactToUnits_apply, mul_assoc]

/-- **`G = K M A N`**: every `g ∈ G` is `k m exp(H) n` with `k ∈ K`, `m ∈ M`, `H ∈ 𝔞` and
`n ∈ N`. -/
theorem exists_eq_mul_mul_mul (g : G) :
    ∃ k ∈ R.maximalCompact, ∃ m ∈ P.zeroLeviSubgroup, ∃ H : P.splitPart,
      ∃ n ∈ P.nilradicalSubgroup, k * m * R.exp ⟨H, P.splitPart_le H.2⟩ * n = g := by
  obtain ⟨k, hk, z, hz, n, hn, rfl⟩ := P.exists_eq_mul_mul_leviSubgroup g
  refine ⟨k, hk, P.zeroLeviPart ⟨z, hz⟩, (P.zeroLeviPart ⟨z, hz⟩).2,
    P.splitCoord ⟨z, hz⟩, n, hn, ?_⟩
  rw [← coe_splitPartExp, mul_assoc k, P.zeroLeviPart_mul_splitPartExp]

end ParabolicPair

end Langlands.RealReductive
