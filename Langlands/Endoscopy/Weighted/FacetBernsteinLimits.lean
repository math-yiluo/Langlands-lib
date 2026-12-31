import Langlands.BruhatTits.Unipotent.CocharacterContraction
import Langlands.BruhatTits.SpecialCompact.CongruenceBasis.LinearSetting
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.GroupScheme.Dynamic.GeneralLinearCocharacterDiagonal
import Langlands.GroupScheme.Dynamic.LimitMap
import Langlands.GroupScheme.Reductive.Basic
import Langlands.Group.GL.AlgebraicPointTopology
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup
import Langlands.AlgebraicGeometry.PointTopology.RationalPointGroups

/-! # Conjugation limits at a parabolic subgroup -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme
open Langlands.BruhatTits.DynamicUnipotentContainment
open Langlands.BruhatTits.SpecialCompact.CongruenceGL
open Langlands.GroupScheme.GeneralLinear

namespace Langlands.Endoscopy.Weighted.Facet

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

local instance : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X

local notation "valAt" F:max χ:max π:max => rationalPoints.map χ
  (MulEquiv.symm (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of F)))) π)

/-- Conjugation by contracting powers of a cocharacter carries a parabolic point
    to its dynamical limit in the centralizer. -/
theorem exists_tendsto_conj_parabolic (hG : IsConnectedReductive G)
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (π : Fˣ)
    (hπ : Tendsto (fun n : ℕ => (π : F) ^ n) atTop (𝓝 0))
    {p : rationalPoints G} (hp : p ∈ (Dynamic.parabolic χ).carrier (Over.mk (𝟙 _))) :
    ∃ m ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)),
      Tendsto (fun n : ℕ => (valAt F χ π) ^ n * p * ((valAt F χ π) ^ n)⁻¹) atTop (𝓝 m) := by
  let _ : Smooth G.X.hom := hG.smooth
  let _ : IsSeparated G.X.hom := fieldSeparated F G
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let q : (Dynamic.parabolic χ).carrier (Over.mk (𝟙 _)) := ⟨p, hp⟩
  let m : rationalPoints G := Dynamic.limit χ q
  have hm : m ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) :=
    Dynamic.limit_mem_centralizer χ q
  refine ⟨m, hm, ?_⟩
  let u : unipotentPoints χ := ⟨p * m⁻¹, Dynamic.mul_inv_limit_mem_unipotent χ q⟩
  have hu := (tendsto_cocharPoint_pow_conj χ π hπ u).comp
    (tendsto_id.prodMk (tendsto_const_nhds (x := u)))
  have hlim := hu.mul_const m
  rw [one_mul] at hlim
  refine hlim.congr fun n => ?_
  change cocharPoint χ π ^ n * (p * m⁻¹) * (cocharPoint χ π ^ n)⁻¹ * m =
    (valAt F χ π) ^ n * p * ((valAt F χ π) ^ n)⁻¹
  have hc := ((commute_cocharPoint χ hm π).pow_right n).inv_right
  rw [mul_assoc _ _ m, ← hc.eq, ← mul_assoc, ← mul_assoc, mul_assoc _ (m⁻¹),
    inv_mul_cancel, mul_one]
  simp only [cocharPoint_eq, rationalPoints.map_apply]

omit [TopologicalSpace F] [IsTopologicalRing F] in
private theorem entry_conj_negative {N : ℕ} (e : Fin N → ℤ) (t : Fˣ)
    (x : GL (Fin N) F) (i j : Fin N) (hij : e i < e j) :
    x.val i j = (t : F) ^ (e j - e i).toNat *
      (diagonalUnits F e t * x * (diagonalUnits F e t)⁻¹).val i j := by
  let y := diagonalUnits F e t * x * (diagonalUnits F e t)⁻¹
  have h : x = diagonalUnits F e t⁻¹ * y * (diagonalUnits F e t⁻¹)⁻¹ := by
    rw [map_inv, inv_inv]
    dsimp only [y]
    group
  change x.val i j = (t : F) ^ (e j - e i).toNat * y.val i j
  conv => lhs; rw [h, diagonalUnits_conj_apply, inv_inv]
  have he : (t⁻¹ ^ e i : Fˣ) * t ^ e j = t ^ (e j - e i).toNat := by
    rw [inv_zpow, mul_comm, ← zpow_sub, ← zpow_natCast,
      Int.toNat_of_nonneg (sub_nonneg.mpr hij.le)]
  rw [mul_right_comm, ← Units.val_mul, he, Units.val_pow_eq_pow_val]

private theorem continuous_point_entry {N : ℕ}
    (ρ : G ⟶ groupScheme (Fin N) (CommRingCat.of F)) (i j : Fin N) :
    Continuous (fun x : rationalPoints G => (pointMatrix ρ x).val i j) := by
  let H := groupScheme (Fin N) (CommRingCat.of F)
  let _ : IsAffine H.X.left := isAffine_groupScheme (Fin N) (CommRingCat.of F)
  let _ : TopologicalSpace (rationalPoints H) := rationalPointTopology F H.X
  have h : Continuous (pointMatrix ρ) :=
    (rationalPointsContinuousMulEquiv N F).continuous.comp
      (continuous_rationalPointMap F ρ.hom.hom)
  exact (Units.continuous_val.comp h).matrix_elem i j

variable [T2Space F]

/-- Compactness makes the inequalities excluding negative-weight entries
    uniform in both points of a pair. -/
private theorem exists_weight_vanishing {X : Type u} [TopologicalSpace X]
    {N : ℕ} (e : Fin N → ℤ) (a : Fin N → Fin N → X → F)
    (ha : ∀ i j, Continuous (a i j)) (π : Fˣ)
    (hπ : Tendsto (fun n : ℕ => (π : F) ^ n) atTop (𝓝 0))
    {B K : Set X} (hB : IsCompact B) (hK : IsCompact K)
    (h : ∀ᶠ n : ℕ in atTop, ∃ x ∈ B, ∃ y ∈ K, ∀ i j, e i < e j →
      a i j x = ((π : F) ^ n) ^ (e j - e i).toNat * a i j y) :
    ∃ x ∈ B, ∀ i j, e i < e j → a i j x = 0 := by
  by_contra! hn
  let P := fun (t : F) (z : X × X) => ∃ i j, e i < e j ∧
    a i j z.1 ≠ t ^ (e j - e i).toNat * a i j z.2
  have hP : ∀ᶠ t in 𝓝 (0 : F), ∀ z ∈ B ×ˢ K, P t z := by
    apply (hB.prod hK).eventually_forall_of_forall_eventually
    rintro ⟨x, y⟩ ⟨hx, _⟩
    obtain ⟨i, j, hij, hne⟩ := hn x hx
    have hd : (e j - e i).toNat ≠ 0 := by omega
    have hf : Continuous (fun z : F × (X × X) => a i j z.2.1) :=
      (ha i j).comp continuous_snd.fst
    have hg : Continuous (fun z : F × (X × X) => z.1 ^ (e j - e i).toNat * a i j z.2.2) :=
      (continuous_fst.pow _).mul ((ha i j).comp continuous_snd.snd)
    have hne' := (hf.continuousAt.ne_iff_eventually_ne
      (x := ((0 : F), (x, y))) hg.continuousAt).mp (by simpa [zero_pow hd] using hne)
    exact hne'.mono fun _ hu => ⟨i, j, hij, hu⟩
  obtain ⟨n, ⟨x, hx, y, hy, hxy⟩, hu⟩ := (h.and (hπ.eventually hP)).exists
  obtain ⟨i, j, hij, hne⟩ := hu (x, y) ⟨hx, hy⟩
  exact hne (hxy i j hij)

/-- If contracting powers of a cocharacter conjugate some point of `B` into `K`
    at every sufficiently large exponent, then `B` meets the dynamic parabolic. -/
theorem exists_mem_parabolic_of_compact_conj (hG : IsConnectedReductive G)
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (π : Fˣ)
    (hπ : Tendsto (fun n : ℕ => (π : F) ^ n) atTop (𝓝 0))
    {B K : Set (rationalPoints G)} (hB : IsCompact B) (hK : IsCompact K)
    (h : ∀ᶠ n : ℕ in atTop, ∃ x ∈ B,
      (valAt F χ π) ^ n * x * ((valAt F χ π) ^ n)⁻¹ ∈ K) :
    ∃ x ∈ B, x ∈ (Dynamic.parabolic χ).carrier (Over.mk (𝟙 _)) := by
  let _ : Smooth G.X.hom := hG.smooth
  obtain ⟨N, σ, hσ⟩ := affineLinearEmbeddingStatement F G hG.isAffineHom inferInstance
  obtain ⟨g, e, he⟩ := exists_innerIso_comp_eq_diagonalCocharacter F (χ ≫ σ)
  let isoG := (groupScheme (Fin N) (CommRingCat.of F)).innerIso g
  let ρ := σ ≫ isoG.hom
  have hχ : χ ≫ ρ = diagonalCocharacter (Fin N) (CommRingCat.of F) e := by
    dsimp [ρ]
    rw [← Category.assoc]
    exact he
  let _ : IsClosedImmersion σ.hom.hom.left := hσ
  let _ : IsIso isoG.hom.hom.hom.left :=
    (inferInstance : IsIso ((Over.forget _).mapIso ((Grp.forget _).mapIso isoG)).hom)
  let _ : IsClosedImmersion ρ.hom.hom.left :=
    (inferInstance : IsClosedImmersion (σ.hom.hom.left ≫ isoG.hom.hom.hom.left))
  suffices ∃ x ∈ B, ∀ i j, e i < e j → (pointMatrix ρ x).val i j = 0 by
    obtain ⟨x, hx, hx'⟩ := this
    exact ⟨x, hx, (Dynamic.mem_parabolic_iff_of_diagonal hχ x).2
      ((pointMatrix_mem_blockParabolicSubgroup_iff (ρ := ρ) x).1
        ((mem_blockParabolicSubgroup F e).2 hx'))⟩
  apply exists_weight_vanishing e (fun i j x => (pointMatrix ρ x).val i j)
    (continuous_point_entry ρ) π hπ hB hK
  filter_upwards [h] with n hn
  obtain ⟨x, hx, hy⟩ := hn
  refine ⟨x, hx, _, hy, fun i j hij => ?_⟩
  rw [map_mul, map_mul, map_inv, map_pow, pointMatrix_cocharacter ρ hχ π, ← map_pow]
  exact entry_conj_negative e (π ^ n) (pointMatrix ρ x) i j hij

end Langlands.Endoscopy.Weighted.Facet
