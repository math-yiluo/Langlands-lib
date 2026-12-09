import Langlands.Global.SplitCoverLeftCosetProjection
import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.Pair
import Langlands.Representation.RealReductive.SmoothInduction
import Langlands.Representation.RealReductive.SplitComponent
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# Exponential lifts through finite central covers

The exponential on the linear group lifts continuously on the full real Lie algebra.
Its restriction to each line recovers the lifted one-parameter subgroup.
-/

open Function Set Topology

namespace Langlands.RealReductive

section Covering

variable {G E : Type*} [Group G] [TopologicalSpace G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {p : E →* G}

/-- A surjective local homeomorphism of topological groups gives a covering map. -/
theorem IsFiniteCentralCover.isCoveringMap (hp : IsFiniteCentralCover p) :
    IsCoveringMap (p : E → G) := by
  have hquot : IsOpenQuotientMap (p : E → G) :=
    ⟨hp.surjective, hp.isLocalHomeomorph.continuous, hp.isLocalHomeomorph.isOpenMap⟩
  have himage : p '' (p.ker : Set E) = {1} := by
    apply subset_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact Set.mem_singleton_iff.mpr (MonoidHom.mem_ker.mp hx)
    · rw [Set.singleton_subset_iff]
      exact ⟨1, p.ker.one_mem, map_one p⟩
  have hdisc : IsDiscrete (p.ker : Set E) :=
    hp.isLocalHomeomorph.isLocalHomeomorphOn.isDiscrete_of_image (by
      rw [himage]
      exact Set.subsingleton_singleton.isDiscrete)
  exact (hquot.isQuotientMap.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hdisc).isCoveringMap

/-- A finite central cover pulls compact sets back to compact sets. -/
theorem IsFiniteCentralCover.isProperMap (hp : IsFiniteCentralCover p) :
    IsProperMap p :=
  Langlands.Global.isProperMap_groupHom_of_finiteKernel hp.isLocalHomeomorph.continuous
    hp.isLocalHomeomorph.isOpenMap hp.surjective hp.finite_ker

/-- A finite central cover of a Hausdorff group is Hausdorff. -/
theorem IsFiniteCentralCover.t2Space [T2Space G] (hp : IsFiniteCentralCover p) :
    T2Space E := by
  refine ⟨fun x y hne => ?_⟩
  by_cases hxy : p x = p y
  · exact hp.isCoveringMap.isSeparatedMap x y hxy hne
  · obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := t2_separation hxy
    exact ⟨p ⁻¹' U, p ⁻¹' V, hU.preimage hp.isLocalHomeomorph.continuous,
      hV.preimage hp.isLocalHomeomorph.continuous, hx, hy, hUV.preimage p⟩

end Covering

namespace RealReductiveGroup

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G)

/-- The lift of the exponential from the whole Lie algebra, normalized at zero. -/
theorem existsUnique_continuousCoverExp (hp : IsFiniteCentralCover p) :
    ∃! F : C(R.lieAlgebra, E), F 0 = 1 ∧ (p : E → G) ∘ F = R.exp := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  exact hp.isCoveringMap.existsUnique_continuousMap_lifts ⟨R.exp, R.continuous_exp⟩ 0 1
    (by simp [R.exp_zero])

private theorem liftedLine_eq (hp : IsFiniteCentralCover p) (X : R.lieAlgebra)
    {f g : C(ℝ, E)} (hf₀ : f 0 = 1) (hg₀ : g 0 = 1)
    (hf : ∀ t : ℝ, p (f t) = R.exp (t • X))
    (hg : ∀ t : ℝ, p (g t) = R.exp (t • X)) : f = g := by
  let base : C(ℝ, G) := ⟨fun t => R.exp (t • X),
    R.continuous_exp.comp (continuous_id.smul continuous_const)⟩
  have h := hp.isCoveringMap.existsUnique_continuousMap_lifts base 0 1
    (by change p 1 = R.exp (0 • X); simp [R.exp_zero])
  exact h.unique ⟨hf₀, funext hf⟩ ⟨hg₀, funext hg⟩

/-- The chosen one-parameter subgroup is obtained by restricting the continuous
exponential lift to the corresponding line. -/
theorem coverOneParameter_eq_lift (hp : IsFiniteCentralCover p)
    (F : C(R.lieAlgebra, E)) (hF : F 0 = 1 ∧ (p : E → G) ∘ F = R.exp)
    (X : R.lieAlgebra) (t : ℝ) :
    R.coverOneParameter p X (Multiplicative.ofAdd t) = F (t • X) := by
  let f : C(ℝ, E) := ⟨fun u => F (u • X), F.continuous.comp (continuous_id.smul continuous_const)⟩
  have hf₀ : f 0 = 1 := by change F (0 • X) = 1; simpa using hF.1
  have hf (u : ℝ) : p (f u) = R.exp (u • X) := congrFun hF.2 (u • X)
  have hf_add (s u : ℝ) : f (s + u) = f s * f u := by
    let g : C(ℝ, E) := ⟨fun v => (f s)⁻¹ * f (s + v),
      continuous_const.mul (f.continuous.comp (continuous_const.add continuous_id))⟩
    have hg₀ : g 0 = 1 := by change (f s)⁻¹ * f (s + 0) = 1; simp
    have hg (v : ℝ) : p (g v) = R.exp (v • X) := by
      change p ((f s)⁻¹ * f (s + v)) = R.exp (v • X)
      rw [map_mul, map_inv, hf s, hf (s + v), add_smul, R.exp_add_of_commute, inv_mul_cancel_left]
      exact ((Commute.refl (X : 𝔸)).smul_left s).smul_right v
    have he := congrArg (fun q : C(ℝ, E) => q u) (R.liftedLine_eq p hp X hg₀ hf₀ hg hf)
    change (f s)⁻¹ * f (s + u) = f u at he
    exact (inv_mul_eq_iff_eq_mul.mp he)
  let γ : Multiplicative ℝ →* E :=
    { toFun := fun u => f (Multiplicative.toAdd u)
      map_one' := hf₀
      map_mul' := fun a b => hf_add (Multiplicative.toAdd a) (Multiplicative.toAdd b) }
  have hγ : Continuous γ := f.continuous.comp continuous_toAdd
  have hex : ∃ γ : Multiplicative ℝ →* E, Continuous γ ∧
      ∀ u : ℝ, p (γ (Multiplicative.ofAdd u)) = R.exp (u • X) :=
    ⟨γ, hγ, hf⟩
  unfold coverOneParameter oneParameterLift
  rw [dite_eq_left hex]
  let f' : C(ℝ, E) := ⟨fun u => hex.choose (Multiplicative.ofAdd u),
    hex.choose_spec.1.comp continuous_ofAdd⟩
  have hf'₀ : f' 0 = 1 := map_one hex.choose
  exact congrArg (fun q : C(ℝ, E) => q t)
    (R.liftedLine_eq p hp X hf'₀ hf₀ hex.choose_spec.2 hf)

/-- The lifted exponential is the value of the lifted one-parameter subgroup at one. -/
noncomputable def coverExp (X : R.lieAlgebra) : E :=
  R.coverOneParameter p X (Multiplicative.ofAdd 1)

theorem coverExp_eq_lift (hp : IsFiniteCentralCover p)
    (F : C(R.lieAlgebra, E)) (hF : F 0 = 1 ∧ (p : E → G) ∘ F = R.exp)
    (X : R.lieAlgebra) : R.coverExp p X = F X := by
  simpa only [coverExp, one_smul] using R.coverOneParameter_eq_lift p hp F hF X 1

theorem continuous_coverExp (hp : IsFiniteCentralCover p) : Continuous (R.coverExp p) := by
  obtain ⟨F, hF, _⟩ := R.existsUnique_continuousCoverExp p hp
  exact F.continuous.congr (fun X => (R.coverExp_eq_lift p hp F hF X).symm)

theorem coverExp_zero (hp : IsFiniteCentralCover p) : R.coverExp p 0 = 1 := by
  obtain ⟨F, hF, _⟩ := R.existsUnique_continuousCoverExp p hp
  exact (R.coverExp_eq_lift p hp F hF 0).trans hF.1

theorem project_coverExp (hp : IsFiniteCentralCover p) (X : R.lieAlgebra) :
    p (R.coverExp p X) = R.exp X := by
  obtain ⟨F, hF, _⟩ := R.existsUnique_continuousCoverExp p hp
  rw [R.coverExp_eq_lift p hp F hF X]
  exact congrFun hF.2 X

theorem coverOneParameter_apply (hp : IsFiniteCentralCover p) (X : R.lieAlgebra) (t : ℝ) :
    R.coverOneParameter p X (Multiplicative.ofAdd t) = R.coverExp p (t • X) := by
  obtain ⟨F, hF, _⟩ := R.existsUnique_continuousCoverExp p hp
  rw [R.coverOneParameter_eq_lift p hp F hF, R.coverExp_eq_lift p hp F hF]

/-- Exponentials of commuting directions multiply in the cover. -/
theorem coverExp_add_of_commute (hp : IsFiniteCentralCover p) {X Y : R.lieAlgebra}
    (hXY : Commute (X : 𝔸) (Y : 𝔸)) :
    R.coverExp p (X + Y) = R.coverExp p X * R.coverExp p Y := by
  have hcont (Z : R.lieAlgebra) : Continuous (fun t : ℝ => R.coverExp p (t • Z)) :=
    (R.continuous_coverExp p hp).comp (continuous_id.smul continuous_const)
  let f : C(ℝ, E) := ⟨fun t => R.coverExp p (t • (X + Y)), hcont _⟩
  let g : C(ℝ, E) := ⟨fun t => R.coverExp p (t • X) * R.coverExp p (t • Y),
    (hcont X).mul (hcont Y)⟩
  have hf₀ : f 0 = 1 := by change R.coverExp p (0 • (X + Y)) = 1; simp [R.coverExp_zero p hp]
  have hg₀ : g 0 = 1 := by
    change R.coverExp p (0 • X) * R.coverExp p (0 • Y) = 1
    simp [R.coverExp_zero p hp]
  have hf (t : ℝ) : p (f t) = R.exp (t • (X + Y)) := R.project_coverExp p hp _
  have hg (t : ℝ) : p (g t) = R.exp (t • (X + Y)) := by
    change p (R.coverExp p (t • X) * R.coverExp p (t • Y)) = _
    rw [map_mul, R.project_coverExp p hp, R.project_coverExp p hp, smul_add,
      R.exp_add_of_commute ((hXY.smul_left t).smul_right t)]
  have he := congrArg (fun q : C(ℝ, E) => q 1) (R.liftedLine_eq p hp (X + Y) hf₀ hg₀ hf hg)
  change R.coverExp p ((1 : ℝ) • (X + Y)) = R.coverExp p ((1 : ℝ) • X) * R.coverExp p ((1 : ℝ) • Y) at he
  simpa only [one_smul] using he

theorem coverExp_neg (hp : IsFiniteCentralCover p) (X : R.lieAlgebra) :
    R.coverExp p (-X) = (R.coverExp p X)⁻¹ := by
  have h := map_inv (R.coverOneParameter p X) (Multiplicative.ofAdd 1)
  change R.coverOneParameter p X (Multiplicative.ofAdd (-1)) =
    (R.coverOneParameter p X (Multiplicative.ofAdd 1))⁻¹ at h
  simpa only [R.coverOneParameter_apply p hp, neg_one_smul, one_smul] using h

private theorem exp_adjoint (g : G) (X : R.lieAlgebra) :
    R.exp (R.adjoint g X) = g * R.exp X * g⁻¹ := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  apply R.toUnits_injective
  apply Units.ext
  simp only [coe_toUnits_exp, coe_adjoint_apply, map_mul, map_inv, Units.val_mul]
  exact NormedSpace.exp_units_conj (R.toUnits g) (X : 𝔸)

/-- Conjugation of the lifted exponential is the lifted adjoint action. -/
theorem coverExp_adjoint (hp : IsFiniteCentralCover p) (e : E) (X : R.lieAlgebra) :
    R.coverExp p (R.adjoint (p e) X) = e * R.coverExp p X * e⁻¹ := by
  have hcont (Z : R.lieAlgebra) : Continuous (fun t : ℝ => R.coverExp p (t • Z)) :=
    (R.continuous_coverExp p hp).comp (continuous_id.smul continuous_const)
  let Y := R.adjoint (p e) X
  let f : C(ℝ, E) := ⟨fun t => R.coverExp p (t • Y), hcont Y⟩
  let g : C(ℝ, E) := ⟨fun t => e * R.coverExp p (t • X) * e⁻¹,
    (continuous_const.mul (hcont X)).mul continuous_const⟩
  have hf₀ : f 0 = 1 := by change R.coverExp p (0 • Y) = 1; simp [R.coverExp_zero p hp]
  have hg₀ : g 0 = 1 := by
    change e * R.coverExp p (0 • X) * e⁻¹ = 1
    simp [R.coverExp_zero p hp]
  have hf (t : ℝ) : p (f t) = R.exp (t • Y) := R.project_coverExp p hp _
  have hg (t : ℝ) : p (g t) = R.exp (t • Y) := by
    change p (e * R.coverExp p (t • X) * e⁻¹) = R.exp (t • R.adjoint (p e) X)
    rw [map_mul, map_mul, map_inv, R.project_coverExp p hp, ← map_smul, R.exp_adjoint]
  have he := congrArg (fun q : C(ℝ, E) => q 1) (R.liftedLine_eq p hp Y hf₀ hg₀ hf hg)
  change R.coverExp p ((1 : ℝ) • Y) = e * R.coverExp p ((1 : ℝ) • X) * e⁻¹ at he
  simpa only [one_smul] using he

/-- The compact one-parameter subgroup agrees with the full lift under inclusion. -/
theorem coe_compactOneParameter (hp : IsFiniteCentralCover p) (X : R.realKAlgebra) (t : ℝ) :
    (R.compactOneParameter p X (Multiplicative.ofAdd t) : E) =
      R.coverOneParameter p (X : R.lieAlgebra) (Multiplicative.ofAdd t) := by
  let Z : R.lieAlgebra := X
  let γ := R.coverOneParameter p Z
  have hγ (u : ℝ) : p (γ (Multiplicative.ofAdd u)) = R.exp (u • Z) := by
    simp only [γ, R.coverOneParameter_apply p hp, R.project_coverExp p hp]
  have hcont : Continuous fun u : ℝ => γ (Multiplicative.ofAdd u) :=
    ((R.continuous_coverExp p hp).comp (continuous_id.smul continuous_const)).congr
      (fun u => (R.coverOneParameter_apply p hp Z u).symm)
  have hmem (u : Multiplicative ℝ) : γ u ∈ R.coverMaximalCompact p := by
    change p (γ (Multiplicative.ofAdd (Multiplicative.toAdd u))) ∈ R.maximalCompact
    rw [hγ]
    exact R.exp_mem_maximalCompact (R.realKAlgebra.smul_mem _ X.property)
  let γK := γ.codRestrict (R.coverMaximalCompact p) hmem
  have hγK : Continuous γK :=
    (hcont.comp continuous_toAdd).subtype_mk hmem
  have hex : ∃ η : Multiplicative ℝ →* R.coverMaximalCompact p, Continuous η ∧
      ∀ u : ℝ, (p.comp (R.coverMaximalCompact p).subtype) (η (Multiplicative.ofAdd u)) =
        R.exp (u • Z) :=
    ⟨γK, hγK, hγ⟩
  unfold compactOneParameter oneParameterLift
  rw [dite_eq_left hex]
  let f : C(ℝ, E) := ⟨fun u => (hex.choose (Multiplicative.ofAdd u) : E),
    continuous_subtype_val.comp (hex.choose_spec.1.comp continuous_ofAdd)⟩
  let g : C(ℝ, E) := ⟨fun u => γ (Multiplicative.ofAdd u), hcont⟩
  have hf₀ : f 0 = 1 := congrArg Subtype.val (map_one hex.choose)
  have hg₀ : g 0 = 1 := map_one γ
  exact congrArg (fun q : C(ℝ, E) => q t)
    (R.liftedLine_eq p hp Z hf₀ hg₀ hex.choose_spec.2 hγ)

end RealReductiveGroup

end Langlands.RealReductive
