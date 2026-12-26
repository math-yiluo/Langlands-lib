import Langlands.Stabilization.Local.ProjectedLattice
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-! # A full logarithmic lattice from rational characters and cocharacters -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local

open GroupScheme Endoscopy Endoscopy.Weighted Plancherel
open Langlands.AlgebraicGeometry.PointTopology

universe u w

/-- A subgroup of a finite-dimensional real normed space is discrete when a separating family
of continuous linear forms takes values in `-c • ℤ` on it, for some `c > 0`. -/
private theorem discrete_of_coordinates {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (L : AddSubgroup V) {J : Type*} (b : J → StrongDual ℝ V)
    (sep : ∀ x y, (∀ i, b i x = b i y) → x = y)
    (c : ℝ) (hc : 0 < c) (hz : ∀ x : L, ∀ i, ∃ n : ℤ, b i x = -c * n) :
    DiscreteTopology ↥L := by
  classical
  let U (i : J) : Set V := {x | b i x ≠ 0}
  have ho (i) : IsOpen (U i) := isOpen_ne_fun (b i).continuous continuous_const
  have hu : Metric.sphere (0 : V) 1 ⊆ ⋃ i, U i := by
    intro x hx
    by_contra hn
    have he : x = 0 := sep x 0 fun i => by
      rw [map_zero]
      exact by_contra fun hi => hn (Set.mem_iUnion.mpr ⟨i, hi⟩)
    simp [he] at hx
  obtain ⟨s, hs⟩ := (isCompact_sphere (0 : V) 1).elim_finite_subcover U ho hu
  have hb : ∀ᶠ x : L in 𝓝 0, ∀ i ∈ s, |b i x| < c := by
    refine (eventually_all_finset s).mpr fun i _ => ?_
    have h := ((b i).continuous.comp (continuous_subtype_val (p := fun x => x ∈ L))).abs
    exact h.continuousAt.eventually (gt_mem_nhds (by simpa using hc))
  rw [discreteTopology_iff_isOpen_singleton_zero, isOpen_iff_mem_nhds]
  rintro _ rfl
  refine hb.mono fun x hx => Set.mem_singleton_iff.mpr ?_
  apply Subtype.ext
  change (x : V) = 0
  by_contra hne
  have hmem : ‖(x : V)‖⁻¹ • (x : V) ∈ Metric.sphere (0 : V) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)
  obtain ⟨i, hi, h⟩ := Set.mem_iUnion₂.mp (hs hmem)
  obtain ⟨n, hn⟩ := hz x i
  have hlt := hx i hi
  rw [hn, abs_mul, abs_neg, abs_of_pos hc] at hlt
  have hn' : |(n : ℝ)| < 1 := (mul_lt_mul_iff_right₀ hc).mp (by simpa using hlt)
  have hn'' : |n| < (1 : ℤ) := by exact_mod_cast hn'
  have hn0 : n = 0 := by
    obtain ⟨_,_⟩ := abs_lt.mp hn''
    omega
  change b i (‖(x : V)‖⁻¹ • (x : V)) ≠ 0 at h
  exact h (by rw [map_smul, hn, hn0, Int.cast_zero, mul_zero, smul_zero])

/-- A discrete subgroup whose real span is the whole space is the integral span of a real
basis. -/
private theorem full_of_span {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (L : AddSubgroup V) [DiscreteTopology ↥L]
    (h : Submodule.span ℝ (L : Set V) = ⊤) : Spectral.FullLattice L := by
  let N := L.toIntSubmodule
  have : DiscreteTopology N := ‹DiscreteTopology ↥L›
  have : IsZLattice ℝ N := ⟨h⟩
  let b := Module.finBasis ℤ N
  refine ⟨_, b.ofZLatticeBasis ℝ N, ?_⟩
  rw [b.ofZLatticeBasis_span ℝ]
  rfl

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local instance pointsTopology (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffine M.X.left] :
    TopologicalSpace (rationalPoints M) := rationalPointTopology F M.X

/-- The projected height is constant on cosets of the open common norm kernel, hence locally
constant. -/
private theorem constant_projected (M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {V : Type w} [AddCommGroup V] [Module ℝ V] (p : (rationalCharacters M →+ ℝ) →ₗ[ℝ] V) :
    IsLocallyConstant fun m => projectedHeight M p (Additive.ofMul m) := by
  have : IsTopologicalGroup (rationalPoints M) := rationalPoint_isTopologicalGroup F M
  rw [IsLocallyConstant.iff_eventually_eq]
  intro m
  have h : ∀ᶠ n in 𝓝 m, m⁻¹ * n ∈ rationalCommonNormKernel M :=
    (continuous_const.mul continuous_id).continuousAt.eventually
      ((isOpen_rationalCommonNormKernel M).mem_nhds (by simp))
  filter_upwards [h] with n hn
  rw [← rationalNormLogarithm_ker M, MonoidHom.mem_ker, map_mul, map_inv,
    inv_mul_eq_one] at hn
  change p (localHeight M n).toAdd = p (localHeight M m).toAdd
  simp only [localHeight, MonoidHom.coe_mk, OneHom.coe_mk, hn]

/-- The projected height image is a twist-invariant full lattice containing the scaled
cocharacter vectors, and the projected height is locally constant with finite images of
compact sets. -/
theorem projectedLattice : ProjectedLatticeStatement.{u,w} := by
  intro F _ _ _ _ G M _ _ _ A₀ A i E _ _ _ R Rr f fM θ p pair sep ev hp
  let H := projectedHeight M p
  let L := H.range
  let c := Real.log (LocalField.residueCardinality F : ℝ)
  have hc : 0 < c := Real.log_pos (by exact_mod_cast LocalField.residueCardinality_gt_one F)
  let x (ν : cocharacterLattice A) : Rr.subtorusSpace f :=
    ⟨Rr.vector (ν ≫ f), Rr.vector_mem_subtorusSpace f ν⟩
  let m (ν : cocharacterLattice A) := rationalPoints.map fM
    (CocharacterUniformizer.latticeSection F A (Multiplicative.ofAdd ν))
  have hm (ν : cocharacterLattice A) : H (Additive.ofMul (m ν)) = (-c) • x ν := by
    apply sep
    intro χ
    change pair χ (p (localHeight M (m ν)).toAdd) = _
    rw [ev, map_smul, smul_eq_mul, show pair χ (x ν) = _ from hp χ ν]
    unfold m
    rw [← localHeight_restrict, localHeight_apply, rationalNormLogarithm_eq_intValuation]
    exact congrArg (fun z : ℤ => -c * (z : ℝ))
      (CocharacterUniformizer.rationalCharacterValuation_latticeSection F A
        (restrictCharacter fM χ.val) ν)
  have hd : DiscreteTopology ↥L := by
    apply discrete_of_coordinates L pair sep c hc
    rintro ⟨_,z,rfl⟩ χ
    refine ⟨(rationalCharacterValuation M z.toMul).toAdd χ.val, ?_⟩
    change pair χ (p (localHeight M z.toMul).toAdd) = _
    rw [ev, localHeight_apply, rationalNormLogarithm_eq_intValuation]
  have hs : Submodule.span ℝ (L : Set (Rr.subtorusSpace f)) = ⊤ := by
    apply Submodule.map_injective_of_injective (Rr.subtorusSpace f).subtype_injective
    rw [Submodule.map_subtype_top]
    refine le_antisymm (by rw [Submodule.map_le_iff_le_comap,
      Submodule.comap_subtype_eq_top.mpr le_rfl]; exact le_top) ?_
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨ν, rfl⟩
    refine ⟨x ν, ?_, rfl⟩
    change x ν ∈ Submodule.span ℝ (L : Set (Rr.subtorusSpace f))
    have hmem : (-c) • x ν ∈ Submodule.span ℝ (L : Set (Rr.subtorusSpace f)) :=
      Submodule.subset_span ⟨_,hm ν⟩
    simpa only [inv_smul_smul₀ (neg_ne_zero.mpr hc.ne')] using
      (Submodule.smul_mem _ (-c)⁻¹ hmem)
  have hloc := constant_projected M p
  refine ⟨?_, hm, hd, full_of_span L hs, hloc, ?_⟩
  · intro g
    apply sep
    intro χ
    change pair χ (p (localHeight M (θ g)).toAdd) = pair χ (p (localHeight M g).toAdd)
    rw [ev, ev]
    apply Real.exp_injective
    rw [exp_localHeight, exp_localHeight, χ.property]
  · intro K hK
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    rw [← Set.range_domRestrict]
    apply IsLocallyConstant.range_finite
    rw [IsLocallyConstant.iff_eventually_eq]
    intro k
    exact (continuous_subtype_val.continuousAt (x := k)).eventually (hloc.eventually_eq k)

end Langlands.Stabilization.Local
