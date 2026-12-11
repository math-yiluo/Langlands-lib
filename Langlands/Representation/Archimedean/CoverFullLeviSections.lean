import Langlands.Representation.Archimedean.CoverInductionInStagesSmoothness
import Langlands.Representation.RealReductive.InducedCharacterFullLevi
import Langlands.Representation.RealReductive.LeviWeylDiscriminant
import Langlands.Representation.RealReductive.HilbertRepresentationIsometry

/-! # Smooth sections for the full parabolic of a covering Levi -/

set_option autoImplicit false

noncomputable section

open Function Multiplicative
open Langlands.Archimedean

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- The full parabolic pair on the zero Levi has no split component. -/
def zeroLeviFullParabolic : ParabolicPair P.zeroLevi where
  splitPart := ⊥
  splitPart_le := bot_le
  dagger_eq X hX := by rw [(Submodule.mem_bot ℝ).mp hX, map_zero]
  commute X hX Y _ := by rw [(Submodule.mem_bot ℝ).mp hX, zero_mul, mul_zero]
  mem_splitPart X hX hdag hc := by
    let x : P.zeroLevi.lieAlgebra := ⟨X, hX⟩
    have hx : x ∈ P.zeroLevi.lieSplitComponent :=
      P.zeroLevi.mem_lieSplitComponent_iff_commute.mpr
        ⟨hdag, fun y => hc y y.property fun H hH => by simp [(Submodule.mem_bot ℝ).mp hH]⟩
    rw [P.zeroLevi_lieSplitComponent_eq_bot, Submodule.mem_bot] at hx
    exact (Submodule.mem_bot ℝ).mpr (congrArg Subtype.val hx)
  regular := 0
  regular_mem := Submodule.zero_mem _
  regular_spec Y _ _ H hH := by simp [(Submodule.mem_bot ℝ).mp hH]

local notation "D" => P.zeroLeviFullParabolic

/-- The zero Levi of the full pair is the whole ambient Levi group. -/
theorem zeroLeviFullParabolic_zeroLeviSubgroup : (D).zeroLeviSubgroup = ⊤ := by
  have hL : (D).leviSubgroup = ⊤ := by
    apply top_unique
    intro g _
    apply (D).mem_leviSubgroup.mpr
    intro H hH
    rw [show H = 0 from (Submodule.mem_bot ℝ).mp hH, map_zero]
  rw [(D).zeroLeviSubgroup_eq_zeroGroup_of_leviSubgroup_eq_top hL, P.zeroLevi_zeroGroup_eq_top]

private theorem zeroLeviFullParabolic_split_eq_zero (X : (D).splitPart) : X = 0 :=
  Subtype.ext ((Submodule.mem_bot ℝ).mp X.property)

private theorem zeroLeviFullParabolic_nilradical : (D).nilradical = ⊥ := by
  refine le_antisymm (iSup_le fun α => iSup_le fun ha => (ha.1.1 ?_).elim) bot_le
  ext X
  rw [P.zeroLeviFullParabolic_split_eq_zero X, map_zero, map_zero]

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G)

local notation "M" => P.coverM p
local notation "q" => subgroupCover p P.zeroLeviSubgroup

omit [TopologicalSpace E] [IsTopologicalGroup E] in
/-- The inducing group of the full pair is the whole covering Levi. -/
theorem zeroLeviFullParabolic_coverM : (D).coverM q = ⊤ := by
  rw [ParabolicPair.coverM, P.zeroLeviFullParabolic_zeroLeviSubgroup, Subgroup.comap_top]

private theorem zeroLeviFullParabolic_coverN (hp : IsFiniteCentralCover p) :
    (D).coverN q = ⊥ := by
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) bot_le
  rintro _ ⟨Y, hY, rfl⟩
  rw [P.zeroLeviFullParabolic_nilradical, Submodule.mem_bot] at hY
  have hY₀ : Y = 0 := Subtype.ext hY
  rw [hY₀]
  exact Subgroup.mem_bot.mpr
    (P.zeroLevi.coverExp_zero q (hp.subgroupCover P.zeroLeviSubgroup))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The given representation viewed on the inducing group of the full
parabolic. -/
def zeroLeviFullParabolicRep (σ : M →* (V →L[ℂ] V)) : (D).coverM q →* (V →L[ℂ] V) :=
  σ.comp ((D).coverM q).subtype

variable (σ : P.coverM p →* (V →L[ℂ] V))

/-- A normalized section for the full pair is the inverse orbit of its value
at the identity. -/
theorem zeroLeviFullParabolic_section_apply (hp : IsFiniteCentralCover p)
    (F : (D).inducedSmooth q (P.zeroLeviFullParabolicRep p (V := V) σ) 0)
    (m : M) : F.val m = σ m⁻¹ (F.val 1) := by
  let m' : (D).coverM q := ⟨m, P.zeroLeviFullParabolic_coverM p ▸ Subgroup.mem_top m⟩
  have h := F.property.2 1 m' 0 1
  simp only [mul_one, (D).coverA_zero q (hp.subgroupCover P.zeroLeviSubgroup),
    map_zero, Complex.ofReal_zero, add_zero, neg_zero, Complex.exp_zero, one_smul,
    Subgroup.coe_one] at h
  change F.val ((1 : M) * m : M) = σ m⁻¹ (F.val 1) at h
  rwa [one_mul] at h

private theorem restrictSectionToFullLevi_mem (hp : IsFiniteCentralCover p) (ν : P.ComplexDual)
    (g : E) (F : P.inducedSmooth p (E := V) σ ν) :
    (fun l : M => F.val (g * (l : E))) ∈
      (D).inducedSmooth q (P.zeroLeviFullParabolicRep p (V := V) σ) 0 := by
  constructor
  · obtain ⟨W, h₀, hc, hd⟩ := F.property.1
    refine ⟨fun w l => W (w.map P.zeroLeviLieInclusion) (g * (l : E)), ?_, ?_, ?_⟩
    · funext l
      exact congrFun h₀ (g * (l : E))
    · exact fun _ => (hc _).comp (continuous_const.mul continuous_subtype_val)
    · intro X w l
      simpa only [List.map_cons, Subgroup.coe_mul, ← mul_assoc,
        P.coe_zeroLevi_coverOneParameter p hp] using
        hd (P.zeroLeviLieInclusion X) (w.map P.zeroLeviLieInclusion) (g * (l : E))
  · intro l m X n
    have hn : n.val = 1 :=
      Subgroup.mem_bot.mp (P.zeroLeviFullParabolic_coverN p hp ▸ n.property)
    rw [P.zeroLeviFullParabolic_split_eq_zero X]
    change F.val (g * ((l * m.val * (D).coverA q 0 * n.val : M) : E)) =
      Complex.exp (-((0 : (D).ComplexDual) 0 + ((D).rho 0 : ℂ))) •
        σ m.val⁻¹ (F.val (g * (l : E)))
    have h := F.property.2 (g * (l : E)) m.val 0 1
    simpa only [hn, (D).coverA_zero q (hp.subgroupCover P.zeroLeviSubgroup),
      P.coverA_zero p hp, mul_one, map_zero, Complex.ofReal_zero, add_zero, neg_zero,
      Complex.exp_zero, one_smul, Subgroup.coe_mul, Subgroup.coe_one, ← mul_assoc] using h

/-- Restriction to a translate of the covering Levi realizes a smooth orbit
of the inducing representation as a section for its full parabolic. -/
def restrictSectionToFullLevi (hp : IsFiniteCentralCover p) (ν : P.ComplexDual) (g : E) :
    P.inducedSmooth p (E := V) σ ν →ₗ[ℂ]
      (D).inducedSmooth q (P.zeroLeviFullParabolicRep p (V := V) σ) 0 where
  toFun F := ⟨fun l => F.val (g * (l : E)), P.restrictSectionToFullLevi_mem p σ hp ν g F⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

end Langlands.RealReductive.ParabolicPair
