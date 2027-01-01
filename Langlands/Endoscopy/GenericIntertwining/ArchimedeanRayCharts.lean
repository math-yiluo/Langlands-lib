import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPlaneTransfer
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitRoots

/-! # Simultaneous real bases for complex root subgroups -/
noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.LinearLieGroup Module
open WeylLift WeylLift.CompactLabel
open private exp_double from Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitRoots

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S : ParabolicPair R} {α β δ : Dual ℝ S.splitPart}

namespace RootImages

variable {F : Type*} [RCLike F] {φ : SL2.G F →* G} {A : Set G} {H : S.splitPart}
  (h : RootImages φ (S.rayExp δ) A)
  (hd : ∀ t, φ (sl2Diag (splitScale F t)) = S.splitPartExp (t • H))

include h hd in
/-- The diagonal acts by the square character on every weight on the given ray. -/
theorem ray_eval (hβ : β ∈ S.positiveRoots) (he : S.rootRay β = δ) : β H = 2 := by
  obtain ⟨Y, hY, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hβ.1.2
  let Z : S.nilradical := ⟨Y, S.rootSpace_le_nilradical hβ hY⟩
  let X := (Real.log 2 / 2) • H
  have hm : (S.nilradicalExpHomeomorph Z : G) ∈ S.rayExp δ := by
    have hi : S.rootSpace β ≤ S.raySpace δ :=
      le_iSup₂_of_le β (S.mem_rayRoots.mpr ⟨hβ.1, he⟩) le_rfl
    exact ⟨⟨Y, (S.mem_rootSpace.mp hY).1⟩, hi hY, rfl⟩
  rw [← h.upper] at hm
  obtain ⟨x, hx⟩ := hm
  have hx' : (splitScale F (Real.log 2 / 2) : F) ^ 2 * x = x + x := by
    change (↑(Real.exp (Real.log 2 / 2)) : F) ^ 2 * x = _
    rw [← RCLike.ofReal_pow, sq, ← Real.exp_add, add_halves, Real.exp_log (by norm_num),
      RCLike.ofReal_ofNat, two_mul]
  have hz : S.nilradicalLeviAd (S.splitPartExp X) Z = (2 : ℝ) • Z := by
    apply S.nilradicalExpHomeomorph.injective
    rw [S.nilradicalExpHomeomorph_nilradicalLeviAd, exp_double]
    apply Subtype.ext
    rw [S.coe_nilradicalLeviConj, Subgroup.coe_mul, ← hx, ← hd, ← map_mul,
      SL2.root_action, map_mul, mul_inv_cancel_right, hx', SL2.sl2Upper_add, map_mul]
  have ha : R.ad (S.splitPartExp X : G) Y = (2 : ℝ) • Y := by
    rw [R.ad_apply]
    exact congrArg (fun z : S.nilradical => (z : 𝔸)) hz
  rw [S.ad_splitPartExp_of_mem_rootSpace X hY] at ha
  have hb : Real.exp (β X) = 2 := smul_left_injective ℝ hn ha
  have hc := congrArg Real.log hb
  rw [Real.log_exp, show X = (Real.log 2 / 2) • H from rfl, map_smul, smul_eq_mul] at hc
  apply mul_left_cancel₀ (half_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))).ne'
  rw [hc, div_mul_cancel₀ _ (by norm_num)]

include h hd in
theorem ray_eq_root (hβ : β ∈ S.positiveRoots) (he : S.rootRay β = δ) :
    S.raySpace δ = S.rootSpace β := by
  refine le_antisymm (iSup₂_le fun α hα => ?_)
    (le_iSup₂_of_le β (S.mem_rayRoots.mpr ⟨hβ.1, he⟩) le_rfl)
  obtain ⟨hr, ht⟩ := S.mem_rayRoots.mp hα
  have hh : α ∈ S.positiveRoots := by
    refine ⟨hr, (S.rootRay_pos hr _).mp ?_⟩
    rw [ht, ← he]
    exact (S.rootRay_pos hβ.1 _).mpr hβ.2
  have hu := ht.trans he.symm
  have hv := LinearMap.congr_fun hu H
  simp only [ParabolicPair.rootRay, LinearMap.smul_apply, smul_eq_mul,
    h.ray_eval hd hh ht, h.ray_eval hd hβ he] at hv
  have hw := mul_right_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hv
  rw [ParabolicPair.rootRay, ParabolicPair.rootRay, hw] at hu
  rw [smul_right_injective _ (S.rootRay_factor_pos hβ.1).ne' hu]

end RootImages

namespace RootBases

/-- For each positive ray, a complex root chart with compact Weyl image and
positive diagonal given by some vector of the split part. -/
def ComplexRayCharts (S : ParabolicPair R) : Prop :=
  ∀ δ ∈ (labeling S).pos (baseLabel S), ∃ (φ : SL2.G ℂ →* G) (H : S.splitPart),
    RootImages φ (S.rayExp δ) (S.rayExp (-δ)) ∧ φ sl2Weyl ∈ R.maximalCompact ∧
    ∀ t, φ (sl2Diag (splitScale ℂ t)) = S.splitPartExp (t • H)

variable {φ : SL2.G ℂ →* G} {D : Set G}

private theorem upper_linear (hβ : β ∈ S.positiveRoots)
    (h : RootImages φ (R.expSet (S.rootSpace β)) D) :
    ∃ e : ℂ ≃ₗ[ℝ] S.rootSpace β, ∀ z,
      R.exp ⟨e z, (S.mem_rootSpace.mp (e z).property).1⟩ = φ (sl2Upper z) := by
  have mem (z : ℂ) : φ (sl2Upper z) ∈ R.expSet (S.rootSpace β) := by
    rw [← h.upper]
    exact Set.mem_range_self _
  let f : ℂ → S.nilradicalSubgroup := fun z => ⟨φ (sl2Upper z), by
    obtain ⟨Y, hy, he⟩ := mem z
    rw [← he]
    exact S.exp_mem_nilradicalSubgroup (S.rootSpace_le_nilradical hβ hy)⟩
  let L := Wall.radicalPlane S f (h.embedding.continuous.subtype_mk _)
    (fun x y => Subtype.ext (by change φ _ = φ _ * φ _; rw [SL2.sl2Upper_add, map_mul]))
  have hl (z : ℂ) : (S.nilradicalExpHomeomorph (L z) : G) = φ (sl2Upper z) :=
    congrArg Subtype.val (S.nilradicalExpHomeomorph.apply_symm_apply (f z))
  have iff (Y : R.lieAlgebra) (hy : (Y : 𝔸) ∈ S.rootSpace β) (z : ℂ) :
      (L z : 𝔸) = Y ↔ R.exp Y = φ (sl2Upper z) := by
    rw [← hl]
    let y : S.nilradical := ⟨Y, S.rootSpace_le_nilradical hβ hy⟩
    change (L z : 𝔸) = y.val ↔ (S.nilradicalExpHomeomorph y : G) = _
    rw [Subtype.val_inj, Subtype.val_inj, S.nilradicalExpHomeomorph.injective.eq_iff, eq_comm]
  have hm (z : ℂ) : (L z : 𝔸) ∈ S.rootSpace β := by
    obtain ⟨Y, hy, he⟩ := mem z
    rw [(iff Y hy z).mpr he]
    exact hy
  let T := (S.nilradical.subtype.comp L).codRestrict (S.rootSpace β) hm
  have hi : Function.Injective T := by
    intro x y hxy
    have he : L x = L y := Subtype.ext (congrArg (fun X : S.rootSpace β => (X : 𝔸)) hxy)
    exact h.embedding.injective ((hl x).symm.trans (by rw [he, hl]))
  have hs : Function.Surjective T := by
    intro X
    let Y : R.lieAlgebra := ⟨X, (S.mem_rootSpace.mp X.property).1⟩
    have hv : R.exp Y ∈ R.expSet (S.rootSpace β) := ⟨Y, X.property, rfl⟩
    rw [← h.upper] at hv
    obtain ⟨z, hz⟩ := hv
    exact ⟨z, Subtype.ext ((iff Y X.property z).mpr hz.symm)⟩
  exact ⟨LinearEquiv.ofBijective T ⟨hi, hs⟩, hl⟩

private theorem mem_range_basis (B : RootBases S) (X : S.rootSpace β) :
    (X : 𝔸) ∈ Set.range B.vector ↔ X ∈ Set.range (B.basis β) := by
  constructor
  · rintro ⟨⟨γ, i⟩, he⟩
    have h : γ = β := by
      by_contra hn
      have hm : B.vector ⟨γ, i⟩ ∈ S.rootSpace β := he.symm ▸ X.property
      exact B.independent.ne_zero ⟨γ, i⟩ (Submodule.disjoint_def.mp
        (S.iSupIndep_rootSpace.pairwiseDisjoint hn) _ (B.basis γ i).property hm)
    subst γ
    exact ⟨i, Subtype.ext he⟩
  · rintro ⟨i, rfl⟩
    exact ⟨⟨β, i⟩, rfl⟩

local notation "c" => Complex.orthonormalBasisOneI

private theorem plane_of_range (B : RootBases S)
    (h : RootImages φ (R.expSet (S.rootSpace β)) D)
    (e : ℂ ≃ₗ[ℝ] S.rootSpace β)
    (he : ∀ z, R.exp ⟨e z, (S.mem_rootSpace.mp (e z).property).1⟩ = φ (sl2Upper z))
    (hr : Set.range (B.basis β) = Set.range (e ∘ c)) :
    B.ComplexPlane (S.rootSpace β) (fun z => φ (sl2Upper z)) := by
  refine ⟨fun z => ?_, c, h.embedding.injective.comp (c).toBasis.injective, ?_⟩
  · rw [← h.upper]
    exact Set.mem_range_self _
  ext g
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨⟨e (c i), (S.mem_rootSpace.mp (e (c i)).property).1⟩,
      (mem_range_basis B (e (c i))).mpr ?_, (e (c i)).property, he _⟩
    rw [hr]
    exact Set.mem_range_self _
  · rintro ⟨X, hx, hy, rfl⟩
    have hm := (mem_range_basis B ⟨X, hy⟩).mp hx
    rw [hr] at hm
    obtain ⟨i, hi⟩ := hm
    refine ⟨i, (he (c i)).symm.trans ?_⟩
    exact congrArg R.exp (Subtype.ext (congrArg (fun Y : S.rootSpace β => Y.val) hi))

private theorem choose_basis (h : ComplexRayCharts S) (β : Dual ℝ S.splitPart) :
    ∃ b : Basis (Fin (finrank ℝ (S.rootSpace β))) ℝ (S.rootSpace β),
      β ∈ S.positiveRoots → ∃ φ : SL2.G ℂ →* G,
        RootImages φ (S.rayExp (S.rootRay β)) (S.rayExp (-S.rootRay β)) ∧
        φ sl2Weyl ∈ R.maximalCompact ∧
        ∀ B : RootBases S, B.basis β = b →
          B.ComplexPlane (S.raySpace (S.rootRay β)) (fun z => φ (sl2Upper z)) := by
  by_cases hp : β ∈ S.positiveRoots
  · have hδ : S.rootRay β ∈ (labeling S).pos (baseLabel S) :=
      ⟨⟨_, hp.1, rfl⟩, (S.rootRay_pos hp.1 _).mpr hp.2⟩
    obtain ⟨ψ, H, hm, hk, hd⟩ := h _ hδ
    have hv := hm.ray_eq_root hd hp rfl
    have hx : RootImages ψ (R.expSet (S.rootSpace β)) (S.rayExp (-S.rootRay β)) := by
      rw [← hv]
      exact hm
    obtain ⟨e, he⟩ := upper_linear hp hx
    let A := (c).toBasis.map e
    refine ⟨A.reindex (A.indexEquiv (Module.finBasis ℝ _)), fun _ => ⟨ψ, hm, hk, ?_⟩⟩
    intro B hB
    rw [hv]
    apply plane_of_range B hx e he
    rw [hB, Basis.range_reindex]
    rfl
  · exact ⟨Module.finBasis ℝ _, fun hb => (hp hb).elim⟩

/-- Choose bases simultaneously. The negative ones are fixed by the Cartan
involution and all positive coordinates come from the real basis `1, i`. -/
theorem ComplexRayCharts.exists_bases (h : ComplexRayCharts S) :
    ∃ B : RootBases S, B.CartanPaired ∧ B.ComplexRayBases := by
  choose b hb using choose_basis h
  let B : RootBases S := ⟨b⟩
  refine ⟨B.paired, B.cartanPaired_paired, complexRayBases_of_positive B.cartanPaired_paired ?_⟩
  intro δ hδ
  obtain ⟨β, hβ, rfl⟩ := hδ.1
  have hp : 0 < β S.regularElement := (S.rootRay_pos hβ _).mp hδ.2
  obtain ⟨ψ, hm, hk, hv⟩ := hb β ⟨hβ, hp⟩
  exact ⟨ψ, hm, hk, hv B.paired (B.paired_positive hp)⟩

end RootBases
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
