import Langlands.Covering.KazhdanPatterson.KPRankTwoSiegelHeight
import Langlands.Global.ArthurTruncationFinitenessProof
import Langlands.Global.ArthurNormOneTruncation

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Pointwise Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Global
  Langlands.Global.AdelicGroupPoints Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.Global.ArthurParabolicSpaces

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "H" => AdelicGroupPoints F G
local notation "Γ" => rationalSubgroup F G
local notation "Δ" => simpleRelativeRoots i ν
local notation "S" => simpleFinset ν hG hi
local notation "H₀" => height hi hK hρ
open Filter

variable (α : characterLattice T) (Y : V T)
local notation "E" => RealTorusSpace.eval T α
local notation "W" => ArthurRelative.weight hG hi ν D Δ α

/-- The height cutoff with the ray parameter in the units of `Y`. -/
def HeightCutoff (R : ℝ) : Set H := {x | ∀ δ ∈ Γ, E (H₀ (δ * x)) ≤ R * E Y}

variable (hα : simpleRelativeRoots i ν = {α}) (hY : 0 < RealTorusSpace.eval T α Y)

omit [NumberField F] [LocallyOfFiniteType G.X.hom] in
include hν hα hY in
theorem weight_pos_iff_root_pos (v : V T) : 0 < W v ↔ 0 < E v := by
  have hp (u : V T) (hu : 0 < E u) : 0 < W u := by
    apply fullWeight_pos_of_simple_pos hG hi hν D
    · simpa only [hα, Set.forall_mem_singleton] using hu
    · rw [hα]; exact Set.mem_singleton _
  refine ⟨fun h => ?_, hp v⟩
  by_contra! hle
  have hpos : 0 < E ((W v) • Y - (W Y) • v) := by
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (hp Y hY).le hle) (mul_pos h hY))
  have := hp _ hpos
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self] at this
  exact lt_irrefl _ this

local notation "Λ" => truncation hG hi D hK hρ
include hν hα hY in
private theorem truncation_eq_of_iff {x : H} {R R' : ℝ} (f : H → ℂ)
    (h : ∀ δ ∈ Γ, R * E Y < E (H₀ (δ * x)) ↔ R' * E Y < E (H₀ (δ * x))) :
    Λ (R • Y) f x = Λ (R' • Y) f x := by
  unfold truncation
  refine Finset.sum_congr rfl fun J _ => congrArg (_ * ·) ?_
  refine tsum_congr fun d => congrArg (_ * ·) ?_
  rw [ArthurRelative.tauHat_eq hG hi D _ Set.Subset.rfl,
    ArthurRelative.tauHat_eq hG hi D _ Set.Subset.rfl]
  have hiff (β) (hβ : β ∈ Δ \ (J : Set (characterLattice T))) :
      0 < ArthurRelative.weight hG hi ν D Δ β (H₀ (d.out.val * x) - R • Y) ↔
      0 < ArthurRelative.weight hG hi ν D Δ β (H₀ (d.out.val * x) - R' • Y) := by
    have he : β = α := Set.mem_singleton_iff.mp (hα ▸ hβ.1 : β ∈ ({α} : Set _))
    subst β
    rw [weight_pos_iff_root_pos hG hi hν D α Y hα hY, weight_pos_iff_root_pos hG hi hν D α Y hα hY,
      map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, sub_pos, sub_pos]
    exact h _ d.out.property
  simp only [forall_congr' (fun β => forall_congr' (hiff β))]

include hν hα hY in
/-- Beyond the uniform threshold the omitted part is one fixed truncation. -/
theorem truncation_heightCutoff {c R₀ R : ℝ} (hc : CommonCuspHeight hi hK hρ c)
    (h₀ : c ≤ R₀ * E Y) (hR : R₀ ≤ R) (f : H → ℂ)
    (hf : ∀ δ ∈ Γ, ∀ x, f (δ * x) = f x) (x : H) :
    Λ (R • Y) f x = if x ∈ HeightCutoff hi hK hρ α Y R then f x else Λ (R₀ • Y) f x := by
  split
  next hx =>
    have hpos : ∀ β ∈ Δ, 0 < eval T β Y := by simpa [hα] using hY
    obtain ⟨n, hn, he⟩ := ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)).and
      (truncationRay truncationFiniteness F G T i ν hG hi hν D K hK hρ Y hpos f hf x)).exists
    refine Eq.trans (truncation_eq_of_iff hG hi hν D hK hρ α Y hα hY f ?_) he
    intro δ hδ
    exact iff_of_false (not_lt.mpr (hx δ hδ))
      (not_lt.mpr ((hx δ hδ).trans (mul_le_mul_of_nonneg_right hn hY.le)))
  next hx =>
    change ¬∀ δ ∈ Γ, E (H₀ (δ * x)) ≤ R * E Y at hx
    push Not at hx
    obtain ⟨δ, hδ, hd⟩ := hx
    obtain ⟨r, _, hr⟩ := hc x
    have hle := mul_le_mul_of_nonneg_right hR hY.le
    refine truncation_eq_of_iff hG hi hν D hK hρ α Y hα hY f fun δ₁ hδ₁ =>
      ⟨fun h => hle.trans_lt h, fun h => ?_⟩
    have hd' := hr δ hδ (by simpa [hα] using (h₀.trans hle).trans_lt hd)
    have hg' := hr δ₁ hδ₁ (by simpa [hα] using h₀.trans_lt h)
    rwa [hg', ← hd']

end Langlands.KazhdanPatterson.RankTwoMoments
