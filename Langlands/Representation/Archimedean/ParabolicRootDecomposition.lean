import Langlands.Representation.Archimedean.HolomorphicInducedFamily
import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.ParabolicContraction
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-! # The split and positive Lie spaces of a parabolic pair -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Archimedean Langlands.LinearLieGroup Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- Inclusion of the split component into the Lie algebra of the group. -/
def splitLieInclusion : P.splitPart →ₗ[ℝ] R.lieAlgebra :=
  Submodule.inclusion P.splitPart_le

/-- The split component of a parabolic pair, realized as an abelian Lie subalgebra. -/
def splitLieSubalgebra : LieSubalgebra ℝ R.lieAlgebra where
  toSubmodule := P.splitPart.comap R.lieAlgebra.toSubmodule.subtype
  lie_mem' {X Y} hX hY := by
    change (X : 𝔸) ∈ P.splitPart at hX
    change (Y : 𝔸) ∈ P.splitPart at hY
    change (X : 𝔸) * (Y : 𝔸) - (Y : 𝔸) * (X : 𝔸) ∈ P.splitPart
    rw [P.commute _ hX _ hY, sub_self]
    exact P.splitPart.zero_mem

/-- The chosen regular element in the split Lie subalgebra. -/
def splitRegular : P.splitLieSubalgebra :=
  ⟨P.regularLie, P.regular_mem⟩

theorem isRestrictedRegular_splitRegular :
    R.IsRestrictedRegular P.splitLieSubalgebra P.splitRegular := by
  intro Y
  constructor
  · intro hY X
    apply Subtype.ext
    change (X : 𝔸) * (Y : 𝔸) - (Y : 𝔸) * (X : 𝔸) = 0
    have h : P.regular * (Y : 𝔸) - (Y : 𝔸) * P.regular = 0 :=
      congrArg (fun Z : R.lieAlgebra => (Z : 𝔸)) hY
    exact sub_eq_zero.mpr (P.regular_spec Y Y.property (sub_eq_zero.mp h) X X.property)
  · intro h
    exact h P.splitRegular

theorem isMaximalAbelianSubspace_splitLieSubalgebra (hP : IsMinimalParabolicPair P) :
    R.IsMaximalAbelianSubspace P.splitLieSubalgebra := by
  refine ⟨⟨fun X hX => R.mem_pSpace.mpr (P.dagger_eq X hX), ⟨?_⟩⟩, ?_⟩
  · intro X Y
    apply Subtype.ext
    apply Subtype.ext
    change (X : 𝔸) * (Y : 𝔸) - (Y : 𝔸) * (X : 𝔸) = 0
    exact sub_eq_zero.mpr (P.commute _ X.property _ Y.property)
  · intro b hb hab X hX
    apply hP X (R.mem_pSpace.mp (hb.1 hX))
    intro Y hY
    let Y' : R.lieAlgebra := ⟨Y, P.splitPart_le hY⟩
    have h := hb.2.trivial ⟨X, hX⟩ ⟨Y', hab hY⟩
    have he : (X : 𝔸) * Y - Y * (X : 𝔸) = 0 :=
      congrArg (fun Z : b => ((Z : R.lieAlgebra) : 𝔸)) h
    exact sub_eq_zero.mp he

private abbrev splitAdjoint (H : P.splitPart) : Module.End ℝ R.lieAlgebra :=
  LieAlgebra.ad ℝ R.lieAlgebra (P.splitLieInclusion H)

/-- The joint real eigenspaces of the split adjoint action span the Lie algebra. -/
private theorem iSup_jointEigenspace_splitAdjoint :
    (⨆ χ : P.splitPart → ℝ, ⨅ X, (P.splitAdjoint X).eigenspace (χ X)) = ⊤ := by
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
  apply LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute
  · intro H X Y
    change B ((H : 𝔸) * X - X * H) Y = B X ((H : 𝔸) * Y - Y * H)
    simp only [map_sub, LinearMap.sub_apply, B]
    rw [involutionTraceForm_mul_left, involutionTraceForm_mul_right, P.dagger_eq H H.property]
  · intro H J _
    have h : ⁅P.splitLieInclusion H, P.splitLieInclusion J⁆ = 0 := by
      apply Subtype.ext
      exact sub_eq_zero.mpr (P.commute _ H.property _ J.property)
    apply LinearMap.ext
    intro Y
    change ⁅P.splitLieInclusion H, ⁅P.splitLieInclusion J, Y⁆⁆ =
      ⁅P.splitLieInclusion J, ⁅P.splitLieInclusion H, Y⁆⁆
    rw [leibniz_lie, h, zero_lie, zero_add]

private theorem iInf_eigenspace_splitAdjoint_le_nilradical
    (χ : P.splitPart → ℝ) (hχ : 0 < χ P.regularElement) :
    (⨅ X, (P.splitAdjoint X).eigenspace (χ X)) ≤
      P.nilradical.comap R.lieAlgebra.toSubmodule.subtype := by
  intro Y hY
  change (Y : 𝔸) ∈ P.nilradical
  by_cases h0 : Y = 0
  · subst Y
    exact P.nilradical.zero_mem
  have he (X : P.splitPart) : ⁅P.splitLieInclusion X, Y⁆ = χ X • Y :=
    Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hY X)
  let α : Module.Dual ℝ P.splitPart :=
    { toFun := χ
      map_add' X Z := smul_left_injective ℝ h0 (by
        change χ (X + Z) • Y = (χ X + χ Z) • Y
        rw [← he (X + Z), add_smul, ← he X, ← he Z, map_add, add_lie])
      map_smul' t X := smul_left_injective ℝ h0 (by
        change χ (t • X) • Y = (t * χ X) • Y
        rw [← he (t • X), ← smul_smul, ← he X, map_smul, smul_lie]) }
  have hroot : (Y : 𝔸) ∈ P.rootSpace α := by
    refine ⟨Y.property, (Submodule.mem_iInf _).mpr fun X => ?_⟩
    rw [LinearMap.mem_ker]
    exact sub_eq_zero.mpr (congrArg (fun Z : R.lieAlgebra => (Z : 𝔸)) (he X))
  have hα : α ∈ P.positiveRoots := by
    refine ⟨⟨?_, ?_⟩, hχ⟩
    · intro hz
      have h := LinearMap.congr_fun hz P.regularElement
      exact hχ.ne' h
    · intro hz
      rw [hz, Submodule.mem_bot] at hroot
      exact h0 (Subtype.ext hroot)
  have hle : P.rootSpace α ≤ P.nilradical :=
    le_iSup_of_le α (le_iSup (fun _ : α ∈ P.positiveRoots => P.rootSpace α) hα)
  exact hle hroot

/-- The positive eigenspaces of the regular element recover the parabolic nilradical. -/
theorem nilradical_comap_eq_iwasawaNilpotentSpace :
    P.nilradical.comap R.lieAlgebra.toSubmodule.subtype =
      R.iwasawaNilpotentSpace P.regularLie := by
  let f := LieAlgebra.ad ℝ R.lieAlgebra P.regularLie
  let n := P.nilradical.comap R.lieAlgebra.toSubmodule.subtype
  let b := ⨆ μ ∈ {μ : ℝ | μ ≤ 0}, f.eigenspace μ
  have hn : n ≤ R.iwasawaNilpotentSpace P.regularLie := by
    rw [← R.contractionSpace_comap_lieAlgebra (R.mem_pSpace.mpr P.dagger_regular)]
    exact fun _ h => P.nilradical_le_contractionSpace h
  have hdis : Disjoint (R.iwasawaNilpotentSpace P.regularLie) b := by
    let pos : Set ℝ := {μ | 0 < μ}
    have hsets : Disjoint pos {μ : ℝ | μ ≤ 0} :=
      Set.disjoint_left.mpr (fun μ hp hnp =>
        not_lt_of_ge (show μ ≤ 0 from hnp) (show 0 < μ from hp))
    have hd := f.eigenspaces_iSupIndep.disjoint_biSup_biSup hsets
    rw [← iSup_subtype''] at hd
    exact hd
  have htop : n ⊔ b = ⊤ := by
    apply top_unique
    rw [← P.iSup_jointEigenspace_splitAdjoint]
    refine iSup_le fun χ => ?_
    by_cases hχ : 0 < χ P.regularElement
    · exact (P.iInf_eigenspace_splitAdjoint_le_nilradical χ hχ).trans le_sup_left
    · refine (iInf_le _ P.regularElement).trans (le_trans ?_ le_sup_right)
      exact le_iSup_of_le (χ P.regularElement)
        (le_iSup (fun _ : χ P.regularElement ≤ 0 => f.eigenspace (χ P.regularElement))
          (le_of_not_gt hχ))
  refine le_antisymm hn fun X hX => ?_
  obtain ⟨U, hU, V, hV, rfl⟩ := Submodule.mem_sup.mp (by
    rw [htop]
    exact Submodule.mem_top : X ∈ n ⊔ b)
  have hVn : V ∈ R.iwasawaNilpotentSpace P.regularLie := by
    simpa using (R.iwasawaNilpotentSpace P.regularLie).sub_mem hX (hn hU)
  change U + V ∈ n
  simpa [(Submodule.disjoint_def.mp hdis) V hVn hV] using hU

theorem adjoint_splitLieInclusion_of_mem_levi {g : G} (hg : g ∈ P.leviSubgroup)
    (H : P.splitPart) :
    R.adjoint g (P.splitLieInclusion H) = P.splitLieInclusion H := by
  apply Subtype.ext
  change ((R.adjoint g (P.splitLieInclusion H) : R.lieAlgebra) : 𝔸) = (H : 𝔸)
  rw [R.coe_adjoint_apply, ← R.ad_apply]
  exact (P.mem_leviSubgroup.mp hg) H H.property

private theorem ad_mem_rootSpace {g : G} (hg : g ∈ P.leviSubgroup)
    {α : Module.Dual ℝ P.splitPart} {X : 𝔸} (hX : X ∈ P.rootSpace α) :
    R.ad g X ∈ P.rootSpace α := by
  let Y : R.lieAlgebra := ⟨X, hX.1⟩
  have hval : ((R.adjoint g Y : R.lieAlgebra) : 𝔸) = R.ad g X := by
    rw [R.coe_adjoint_apply, R.ad_apply]
  refine ⟨hval ▸ (R.adjoint g Y).property, (Submodule.mem_iInf _).mpr fun H => ?_⟩
  have he := (Submodule.mem_iInf _).mp hX.2 H
  rw [LinearMap.mem_ker] at he ⊢
  have hlie : ⁅P.splitLieInclusion H, Y⁆ = α H • Y :=
    Subtype.ext (sub_eq_zero.mp he)
  have ha := congrArg (R.adjoint g) hlie
  rw [R.adjoint_lie, P.adjoint_splitLieInclusion_of_mem_levi hg, map_smul] at ha
  rw [← hval]
  exact sub_eq_zero.mpr (congrArg (fun Z : R.lieAlgebra => (Z : 𝔸)) ha)

private theorem ad_mem_iSup_rootSpace {g : G} (hg : g ∈ P.leviSubgroup)
    (s : Set (Module.Dual ℝ P.splitPart)) {X : 𝔸} (hX : X ∈ ⨆ α ∈ s, P.rootSpace α) :
    R.ad g X ∈ ⨆ α ∈ s, P.rootSpace α := by
  have hmap : (⨆ α ∈ s, P.rootSpace α).map (R.ad g) ≤ ⨆ α ∈ s, P.rootSpace α := by
    simp only [Submodule.map_iSup]
    refine iSup₂_le fun α hs => ?_
    have hle : P.rootSpace α ≤ ⨆ β ∈ s, P.rootSpace β :=
      le_iSup_of_le α (le_iSup (fun _ : α ∈ s => P.rootSpace α) hs)
    rintro _ ⟨Y, hY, rfl⟩
    exact hle (P.ad_mem_rootSpace hg hY)
  exact hmap (Submodule.mem_map_of_mem hX)

/-- The Levi centralizer preserves the parabolic nilradical under conjugation. -/
theorem adjoint_mem_nilradical {g : G} (hg : g ∈ P.leviSubgroup) {X : R.lieAlgebra}
    (hX : (X : 𝔸) ∈ P.nilradical) : ((R.adjoint g X : R.lieAlgebra) : 𝔸) ∈ P.nilradical := by
  rw [R.coe_adjoint_apply, ← R.ad_apply]
  exact P.ad_mem_iSup_rootSpace hg P.positiveRoots hX

/-- The Levi centralizer preserves the opposite nilradical under conjugation. -/
theorem adjoint_mem_oppositeNilradical {g : G} (hg : g ∈ P.leviSubgroup) {X : R.lieAlgebra}
    (hX : (X : 𝔸) ∈ P.oppositeNilradical) :
    ((R.adjoint g X : R.lieAlgebra) : 𝔸) ∈ P.oppositeNilradical := by
  rw [R.coe_adjoint_apply, ← R.ad_apply]
  exact P.ad_mem_iSup_rootSpace hg P.negativeRoots hX

end Langlands.RealReductive.ParabolicPair
