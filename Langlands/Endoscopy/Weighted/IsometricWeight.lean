import Langlands.Endoscopy.Weighted.TwistedUnitIntegral
import Langlands.LinearAlgebra.GMFamiliesRoots
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Twisted weights along an isometric embedding of root arrangements

Let `ι : as → a` be a linear isometry between subspaces of two Euclidean spaces, carrying root
sets `Rs` and `R`, such that the nonzero restricted roots of `R` on `a` are exactly the images
under `ι` of the nonzero restricted roots of `Rs` on `as`. Then `ι` matches the chambers, the
simple roots and the functions `θ_P`, and for heights `H`, `Hs` related by `ι` on the chambers,
the weights `twistedWeight R a H` and `twistedWeight Rs as Hs` are equal. The image of `ι` may be
a proper subspace of `a` (the directions of `a` on which every root vanishes): the weight on `a`
only sees the parameters through their restriction along `ι`.
-/

noncomputable section

open scoped RealInnerProductSpace Topology
open Filter

namespace Langlands.Endoscopy.Weighted

open GMFamily
open Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Es : Type*} [NormedAddCommGroup Es] [InnerProductSpace ℝ Es] [FiniteDimensional ℝ Es]

/-- The restricted roots of `R` on `a` and of `Rs` on `as` correspond through the isometry `ι`:
every nonzero restricted root on one side is matched by a root of the other side. -/
structure IsRestrictedRootComparison {a : Submodule ℝ E} {as : Submodule ℝ Es}
    (ι : as →ₗᵢ[ℝ] a) (Rs : Finset Es) (R : Finset E) : Prop where
  forward : ∀ α ∈ R, restrictedRoot a α ≠ 0 →
    ∃ β ∈ Rs, restrictedRoot a α = ι (restrictedRoot as β)
  backward : ∀ β ∈ Rs, restrictedRoot as β ≠ 0 →
    ∃ α ∈ R, restrictedRoot a α = ι (restrictedRoot as β)

omit [FiniteDimensional ℝ E] in
/-- Reindexing a family by an equivalence does not change its Gram volume. -/
theorem gramVolume_comp_equiv {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) (v : J → E) :
    gramVolume (v ∘ e) = gramVolume v := by
  unfold gramVolume
  have hm : (Matrix.of fun i j => ⟪(v ∘ e) i, (v ∘ e) j⟫) =
      (Matrix.of fun i j => ⟪v i, v j⟫).submatrix e e := by
    ext i j
    rfl
  rw [hm, Matrix.det_submatrix_equiv_self]

namespace IsRestrictedRootComparison

variable {a : Submodule ℝ E} {as : Submodule ℝ Es} {ι : as →ₗᵢ[ℝ] a} {Rs : Finset Es}
  {R : Finset E}

/-- If the restricted roots of `α` and `β` correspond, `α` pairs with `ι y` as `β` with `y`. -/
theorem inner_eq_of_restrictedRoot_eq {α : E} {β : Es}
    (h : restrictedRoot a α = ι (restrictedRoot as β)) (y : as) :
    ⟪α, ((ι y : a) : E)⟫ = ⟪β, (y : Es)⟫ := by
  rw [← inner_restrictedRoot_subtype, h, LinearIsometry.inner_map_map,
    inner_restrictedRoot_subtype]

theorem inner_eq_zero_of_restrictedRoot_eq_zero {α : E} (h : restrictedRoot a α = 0) {x : E}
    (hx : x ∈ a) : ⟪α, x⟫ = 0 :=
  (restrictedRoot_eq_zero_iff_forall_inner a α).1 h x hx

/-- The roots of `Rs` matched by a root of `S`. -/
def coverSet (ι : as →ₗᵢ[ℝ] a) (Rs : Finset Es) (S : Finset E) : Finset Es :=
  Rs.filter fun β => ∃ α ∈ S, restrictedRoot a α = ι (restrictedRoot as β)

/-- The roots of `R` matched by a root of `S`. -/
def baseSet (ι : as →ₗᵢ[ℝ] a) (R : Finset E) (S : Finset Es) : Finset E :=
  R.filter fun α => ∃ β ∈ S, restrictedRoot a α = ι (restrictedRoot as β)

variable (hc : IsRestrictedRootComparison ι Rs R)
include hc

/-- The roots positive at `ι y` are those matched by a root positive at `y`. -/
theorem posSet_map (y : as) : posSet R ((ι y : a) : E) = baseSet ι R (posSet Rs (y : Es)) := by
  ext α
  simp only [baseSet, Finset.mem_filter, mem_posSet]
  constructor
  · rintro ⟨hα, hpos⟩
    have hne : restrictedRoot a α ≠ 0 := fun h0 =>
      hpos.ne' (inner_eq_zero_of_restrictedRoot_eq_zero h0 (ι y).2)
    obtain ⟨β, hβ, hαβ⟩ := hc.forward α hα hne
    exact ⟨hα, β, ⟨hβ, by rwa [← inner_eq_of_restrictedRoot_eq hαβ y]⟩, hαβ⟩
  · rintro ⟨hα, β, ⟨-, hpos⟩, hαβ⟩
    exact ⟨hα, by rwa [inner_eq_of_restrictedRoot_eq hαβ y]⟩

/-- The roots positive at `y` are those matched by a root positive at `ι y`. -/
theorem posSet_cover (y : as) :
    posSet Rs (y : Es) = coverSet ι Rs (posSet R ((ι y : a) : E)) := by
  ext β
  simp only [coverSet, Finset.mem_filter, mem_posSet]
  constructor
  · rintro ⟨hβ, hpos⟩
    have hne : restrictedRoot as β ≠ 0 := fun h0 =>
      hpos.ne' (inner_eq_zero_of_restrictedRoot_eq_zero h0 y.2)
    obtain ⟨α, hα, hαβ⟩ := hc.backward β hβ hne
    exact ⟨hβ, α, ⟨hα, by rwa [inner_eq_of_restrictedRoot_eq hαβ y]⟩, hαβ⟩
  · rintro ⟨hβ, α, ⟨-, hpos⟩, hαβ⟩
    exact ⟨hβ, by rwa [← inner_eq_of_restrictedRoot_eq hαβ y]⟩

/-- `ι` maps regular points of `as` to regular points of `a`. -/
theorem isRegular_map {y : as} (hy : IsRegular Rs as (y : Es)) :
    IsRegular R a ((ι y : a) : E) := by
  refine ⟨(ι y).2, fun α hα hne => ?_⟩
  obtain ⟨β, hβ, hαβ⟩ := hc.forward α hα hne
  rw [inner_eq_of_restrictedRoot_eq hαβ y]
  refine hy.2 β hβ fun h0 => hne ?_
  rw [hαβ, h0, map_zero]

/-- Every chamber of `a` is the chamber of `ι y` for a regular point `y` of `as`: take for `y`
the image of a regular point under the adjoint of `ι`. -/
theorem exists_isRegular {h : E} (hh : IsRegular R a h) :
    ∃ y : as, IsRegular Rs as (y : Es) ∧ posSet R ((ι y : a) : E) = posSet R h := by
  let y : as := ι.toContinuousLinearMap.adjoint ⟨h, hh.1⟩
  have key : ∀ α ∈ R, ⟪α, ((ι y : a) : E)⟫ = ⟪α, h⟫ := by
    intro α hα
    by_cases h0 : restrictedRoot a α = 0
    · rw [inner_eq_zero_of_restrictedRoot_eq_zero h0 (ι y).2,
        inner_eq_zero_of_restrictedRoot_eq_zero h0 hh.1]
    · obtain ⟨β, hβ, hαβ⟩ := hc.forward α hα h0
      rw [inner_eq_of_restrictedRoot_eq hαβ y, ← inner_restrictedRoot_subtype,
        ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap, ← hαβ,
        inner_restrictedRoot_subtype]
  refine ⟨y, ⟨y.2, fun β hβ hne => ?_⟩, Finset.filter_congr fun α hα => by rw [key α hα]⟩
  obtain ⟨α, hα, hαβ⟩ := hc.backward β hβ hne
  rw [← inner_eq_of_restrictedRoot_eq hαβ y, key α hα]
  refine hh.2 α hα ?_
  rw [hαβ]
  exact fun h0 => hne ((map_eq_zero_iff ι ι.injective).1 h0)

theorem exists_of_mem_parabolics {S : Finset E} (hS : S ∈ parabolics R a) :
    ∃ y : as, IsRegular Rs as (y : Es) ∧ S = posSet R ((ι y : a) : E) := by
  obtain ⟨h, hh, rfl⟩ := mem_parabolics_iff.1 hS
  obtain ⟨y, hy, he⟩ := hc.exists_isRegular hh
  exact ⟨y, hy, he.symm⟩

/-- The restricted positive roots at `ι y` are the images of those at `y`. -/
theorem restrictedRoots_posSet (y : as) :
    restrictedRoots a (posSet R ((ι y : a) : E)) =
      (restrictedRoots as (posSet Rs (y : Es))).image ι := by
  ext v
  simp only [restrictedRoots, Finset.mem_image]
  constructor
  · rintro ⟨α, hα, rfl⟩
    rw [hc.posSet_map y] at hα
    obtain ⟨-, β, hβ, hαβ⟩ := Finset.mem_filter.1 hα
    exact ⟨_, ⟨β, hβ, rfl⟩, hαβ.symm⟩
  · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
    rw [hc.posSet_cover y] at hβ
    obtain ⟨-, α, hα, hαβ⟩ := Finset.mem_filter.1 hβ
    exact ⟨α, hα, hαβ⟩

omit hc in
/-- Simple roots are preserved by an injective linear image of the restricted roots. -/
theorem simpleRoots_eq_image {S : Finset E} {S' : Finset Es}
    (h : restrictedRoots a S = (restrictedRoots as S').image ι) :
    simpleRoots a S = (simpleRoots as S').image ι := by
  ext v
  simp only [simpleRoots, h, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨v', hv', rfl⟩, hns⟩
    refine ⟨v', ⟨hv', fun ⟨u', hu', w', hw', he⟩ => hns ?_⟩, rfl⟩
    exact ⟨ι u', ⟨u', hu', rfl⟩, ι w', ⟨w', hw', rfl⟩, by rw [he, map_add]⟩
  · rintro ⟨v', ⟨hv', hns⟩, rfl⟩
    refine ⟨⟨v', hv', rfl⟩, ?_⟩
    rintro ⟨_, ⟨u', hu', rfl⟩, _, ⟨w', hw', rfl⟩, he⟩
    exact hns ⟨u', hu', w', hw', ι.injective (by rw [he, map_add])⟩

omit hc in
/-- `θ_P(λ) = θ_{P'}(λ ∘ ι)` when the simple roots of `P` are the images of those of `P'`. -/
theorem theta_eq_of_simpleRoots {S : Finset E} {S' : Finset Es}
    (h : simpleRoots a S = (simpleRoots as S').image ι) (Λ : StrongDual ℝ a) :
    theta a S Λ = theta as S' (Λ.comp ι.toContinuousLinearMap) := by
  have hmem : ∀ v' : simpleRoots as S', ι v' ∈ simpleRoots a S := fun v' => by
    rw [h]
    exact Finset.mem_image_of_mem _ v'.2
  have hsurj : ∀ v : simpleRoots a S, ∃ v' : simpleRoots as S', ι v' = v := fun v => by
    have hv : (v : a) ∈ (simpleRoots as S').image ι := by
      rw [← h]
      exact v.2
    obtain ⟨v', hv', hv⟩ := Finset.mem_image.1 hv
    exact ⟨⟨v', hv'⟩, hv⟩
  let e : simpleRoots as S' ≃ simpleRoots a S :=
    Equiv.ofBijective (fun v' => ⟨ι v', hmem v'⟩)
      ⟨fun x y hxy => Subtype.ext (ι.injective (congrArg Subtype.val hxy)), fun v => by
        obtain ⟨v', hv⟩ := hsurj v
        exact ⟨v', Subtype.ext hv⟩⟩
  have hgram : gramVolume (fun v : simpleRoots a S => ((v : a) : E)) =
      gramVolume (fun v' : simpleRoots as S' => ((v' : as) : Es)) := by
    rw [← gramVolume_comp_equiv e]
    unfold gramVolume
    congr 2
    ext i j
    simp only [Matrix.of_apply, Function.comp_apply]
    change ⟪((ι i : a) : E), ((ι j : a) : E)⟫ = ⟪((i : as) : Es), ((j : as) : Es)⟫
    rw [← Submodule.coe_inner, LinearIsometry.inner_map_map, Submodule.coe_inner]
  unfold theta thetaOf
  rw [hgram]
  congr 1
  exact (Fintype.prod_equiv e _ _ fun v' => rfl).symm

/-- `θ` at the chamber of `ι y` is `θ` at the chamber of `y`, along `ι`. -/
theorem theta_posSet (y : as) (Λ : StrongDual ℝ a) :
    theta a (posSet R ((ι y : a) : E)) Λ =
      theta as (posSet Rs (y : Es)) (Λ.comp ι.toContinuousLinearMap) :=
  theta_eq_of_simpleRoots (simpleRoots_eq_image (hc.restrictedRoots_posSet y)) Λ

/-- The family sums agree along `ι`. -/
theorem cM_heightFamily_eq {H : Finset E → a} {Hs : Finset Es → as}
    (hH : ∀ y : as, IsRegular Rs as (y : Es) →
      H (posSet R ((ι y : a) : E)) = ι (Hs (posSet Rs (y : Es))))
    (Λ : StrongDual ℝ a) :
    cM R a (heightFamily a H) Λ =
      cM Rs as (heightFamily as Hs) (Λ.comp ι.toContinuousLinearMap) := by
  unfold cM
  refine Finset.sum_nbij' (coverSet ι Rs) (baseSet ι R) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨y, hy, rfl⟩ := hc.exists_of_mem_parabolics hS
    rw [← hc.posSet_cover y]
    exact mem_parabolics_iff.2 ⟨_, hy, rfl⟩
  · intro S' hS'
    obtain ⟨y, hy, rfl⟩ := mem_parabolics_iff.1 hS'
    rw [show y = ((⟨y, hy.1⟩ : as) : Es) from rfl, ← hc.posSet_map ⟨y, hy.1⟩]
    exact mem_parabolics_iff.2 ⟨_, hc.isRegular_map hy, rfl⟩
  · intro S hS
    obtain ⟨y, hy, rfl⟩ := hc.exists_of_mem_parabolics hS
    rw [← hc.posSet_cover y, ← hc.posSet_map y]
  · intro S' hS'
    obtain ⟨y, hy, rfl⟩ := mem_parabolics_iff.1 hS'
    rw [show y = ((⟨y, hy.1⟩ : as) : Es) from rfl, ← hc.posSet_map ⟨y, hy.1⟩,
      ← hc.posSet_cover ⟨y, hy.1⟩]
  · intro S hS
    obtain ⟨y, hy, rfl⟩ := hc.exists_of_mem_parabolics hS
    rw [← hc.posSet_cover y, hc.theta_posSet y Λ]
    simp only [heightFamily, hH y hy, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap]

/-- The parameters away from the poles correspond along `ι`. -/
theorem weightRegular_eq_preimage :
    weightRegular R a =
      (fun Λ : StrongDual ℝ a => Λ.comp ι.toContinuousLinearMap) ⁻¹' weightRegular Rs as := by
  ext Λ
  simp only [weightRegular, Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · intro h S' hS'
    obtain ⟨y, hy, rfl⟩ := mem_parabolics_iff.1 hS'
    have := hc.theta_posSet ⟨y, hy.1⟩ Λ
    simp only at this
    rw [← this]
    exact h _ (mem_parabolics_iff.2 ⟨_, hc.isRegular_map hy, rfl⟩)
  · intro h S hS
    obtain ⟨y, hy, rfl⟩ := hc.exists_of_mem_parabolics hS
    rw [hc.theta_posSet y Λ]
    exact h _ (mem_parabolics_iff.2 ⟨_, hy, rfl⟩)

omit hc in
/-- An isometry is left inverted by its adjoint. -/
theorem adjoint_apply_self (x : as) : ι.toContinuousLinearMap.adjoint (ι x) = x := by
  refine ext_inner_right ℝ fun z => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometry.inner_map_map]

/-- **Twisted weights along an isometric embedding of root arrangements.** If the restricted
roots of `R` on `a` and of `Rs` on `as` correspond through the isometry `ι`, and the heights
correspond on the chambers (`H` at the chamber of `ι y` is `ι` of `Hs` at the chamber of `y`),
then the weights agree. -/
theorem twistedWeight_eq {H : Finset E → a} {Hs : Finset Es → as}
    (hH : ∀ y : as, IsRegular Rs as (y : Es) →
      H (posSet R ((ι y : a) : E)) = ι (Hs (posSet Rs (y : Es)))) :
    twistedWeight R a H = twistedWeight Rs as Hs := by
  let ρ : StrongDual ℝ a →L[ℝ] StrongDual ℝ as :=
    (ContinuousLinearMap.compL ℝ as a ℝ).flip ι.toContinuousLinearMap
  have hρ : ∀ Λ, ρ Λ = Λ.comp ι.toContinuousLinearMap := fun Λ => by
    simp only [ρ, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
  let σ : StrongDual ℝ as →L[ℝ] StrongDual ℝ a :=
    (ContinuousLinearMap.compL ℝ a as ℝ).flip ι.toContinuousLinearMap.adjoint
  have hσ : ∀ Λs, ρ (σ Λs) = Λs := fun Λs => by
    rw [hρ]
    ext x
    simp only [σ, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply]
    rw [LinearIsometry.coe_toContinuousLinearMap, adjoint_apply_self]
  have h1 : Filter.Tendsto ρ (𝓝 0) (𝓝 0) := by
    have := ρ.continuous.tendsto 0
    rwa [map_zero] at this
  have h2 : Filter.Tendsto σ (𝓝 0) (𝓝 0) := by
    have := σ.continuous.tendsto 0
    rwa [map_zero] at this
  have hnhds : Filter.map ρ (𝓝 0) = 𝓝 0 := by
    refine le_antisymm h1 ?_
    have hid : (ρ ∘ σ : StrongDual ℝ as → StrongDual ℝ as) = id := funext hσ
    calc 𝓝 (0 : StrongDual ℝ as) = Filter.map (ρ ∘ σ) (𝓝 0) := by rw [hid, Filter.map_id]
      _ = Filter.map ρ (Filter.map σ (𝓝 0)) := Filter.map_map.symm
      _ ≤ Filter.map ρ (𝓝 0) := Filter.map_mono h2
  have hpre : weightRegular R a = ρ ⁻¹' weightRegular Rs as := by
    rw [hc.weightRegular_eq_preimage]
    ext Λ
    simp only [Set.mem_preimage, hρ]
  have hmap : Filter.map ρ (𝓝[weightRegular R a] 0) = 𝓝[weightRegular Rs as] 0 := by
    rw [hpre, nhdsWithin, Filter.map_inf_principal_preimage, hnhds, nhdsWithin]
  have hf : cM R a (heightFamily a H) = cM Rs as (heightFamily as Hs) ∘ ρ :=
    funext fun Λ => by rw [Function.comp_apply, hρ]; exact hc.cM_heightFamily_eq hH Λ
  unfold twistedWeight
  rw [hf, limUnder, limUnder, ← Filter.map_map, hmap]

end IsRestrictedRootComparison

end Langlands.Endoscopy.Weighted
