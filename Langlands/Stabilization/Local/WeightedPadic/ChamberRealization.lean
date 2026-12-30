import Langlands.Stabilization.Local.WeightedPadic.ChamberSystem
import Langlands.Stabilization.Local.Weighted.LeviHeightProof
import Langlands.LinearAlgebra.GMFamilyRootGeometry
import Mathlib.Algebra.Module.ZLattice.Basic

/-! # Realizing the twisted height lattice in a Levi flat -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.ChamberFrame
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral Plancherel GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe r v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  {L : SourceLevi X M} {R : Finset B} {a : Submodule ℝ B} (D : ChamberFrame L R a)

theorem height_mul (m n : rationalPoints M.G) : D.height (m * n) = D.height m + D.height n := by
  simp [height]

theorem height_inv_mul (m n : rationalPoints M.G) :
    D.height (m⁻¹ * n) = D.height n - D.height m := by
  simp [height, sub_eq_add_neg, add_comm]

theorem pair_height (χ : Weighted.FixedCharacter M.α) (m : rationalPoints M.G) :
    D.pair χ (D.height m) = ((Weighted.twistedHeight M.α).height m).val χ := by
  rw [height, D.evaluate, Weighted.twistedHeight_val]

theorem project_surjective : Function.Surjective D.project := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← D.spans]
  apply Submodule.span_le.mpr
  rintro _ ⟨m, rfl⟩
  exact ⟨_, rfl⟩

theorem project_eq (x y : rationalCharacters M.G →+ ℝ)
    (h : ∀ χ, characterRestrict M.α.hom χ = χ → x χ = y χ) : D.project x = D.project y := by
  apply D.separates
  intro χ
  rw [D.evaluate, D.evaluate, h _ χ.property]

private def logMap : Additive (rationalPoints M.G) →+ a where
  toFun m := D.height m.toMul
  map_zero' := by simp [height]
  map_add' := fun m n => D.height_mul m.toMul n.toMul

private abbrev lattice : Submodule ℤ a := D.logMap.range.toIntSubmodule

private def readHeight : D.lattice →+ Weighted.HeightImage M.α where
  toFun x := ⟨fun χ => D.pair χ x.val, by
    obtain ⟨m, hm⟩ := x.property
    refine ⟨m, ?_⟩
    funext χ
    rw [← hm]
    exact (D.evaluate χ (localHeight M.G m.toMul).toAdd).symm⟩
  map_zero' := by apply Subtype.ext; funext χ; exact map_zero (D.pair χ)
  map_add' x y := by apply Subtype.ext; funext χ; exact map_add (D.pair χ) _ _

private theorem readHeight_bijective : Function.Bijective D.readHeight := by
  constructor
  · intro x y h
    exact Subtype.ext (D.separates _ _ fun χ => congrFun (congrArg Subtype.val h) χ)
  · rintro ⟨x, m, rfl⟩
    refine ⟨⟨D.logMap m, m, rfl⟩, Subtype.ext ?_⟩
    funext χ
    exact D.evaluate χ (localHeight M.G m.toMul).toAdd

variable [FiniteDimensional ℝ B]

/-- Subtract the ambient central component from the full projection. -/
def relativeProject : (rationalCharacters M.G →+ ℝ) →ₗ[ℝ] relativeSpace R a :=
  let p := a.subtype.comp D.project
  (p - (centralSpace R).starProjection.toLinearMap.comp p).codRestrict _ fun x =>
    ⟨a.sub_mem (D.project x).property
        (centralSpace_le_of_isLeviSpace D.flat ((centralSpace R).orthogonalProjectionOnto (p x)).property),
      (centralSpace R).sub_starProjection_mem_orthogonal (p x)⟩

theorem relativeProject_surjective : Function.Surjective D.relativeProject := by
  intro x
  obtain ⟨y, hy⟩ := D.project_surjective ⟨x.val, x.property.1⟩
  refine ⟨y, Subtype.ext ?_⟩
  change (D.project y).val - (centralSpace R).starProjection (D.project y).val = x.val
  rw [hy]
  have h : (centralSpace R).orthogonalProjectionOnto x.val = 0 :=
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr x.property.2
  exact sub_eq_self.mpr (congrArg Subtype.val h)

theorem relativeProject_eq (x y : rationalCharacters M.G →+ ℝ)
    (h : ∀ χ, characterRestrict M.α.hom χ = χ → x χ = y χ) :
    D.relativeProject x = D.relativeProject y := by
  apply Subtype.ext
  change (D.project x).val - (centralSpace R).starProjection (D.project x).val =
    (D.project y).val - (centralSpace R).starProjection (D.project y).val
  rw [D.project_eq x y h]

theorem sub_relativeProject (x : rationalCharacters M.G →+ ℝ) :
    (D.project x).val - (D.relativeProject x).val ∈ centralSpace R := by
  change (D.project x).val -
    ((D.project x).val - (centralSpace R).starProjection (D.project x).val) ∈ _
  rw [sub_sub_cancel]
  exact ((centralSpace R).orthogonalProjectionOnto _).property

/-- Finitely many evaluations separate the heights, and each takes values in a cyclic group. -/
private theorem discrete : DiscreteTopology D.lattice := by
  obtain ⟨s, hs, _, he, _⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℝ (Set.range D.pair)
  let Z := AddSubgroup.zmultiples (-Real.log (LocalField.residueCardinality F : ℝ))
  have mem (x : D.lattice) (f : ↥s) : f.val x.val ∈ Z := by
    obtain ⟨χ, hχ⟩ := hs f.property
    obtain ⟨m, hm⟩ := x.property
    rw [← hχ, ← hm]
    change D.pair χ (D.project (localHeight M.G m.toMul).toAdd) ∈ _
    rw [D.evaluate, localHeight_apply, rationalNormLogarithm_eq_intValuation]
    exact ⟨(rationalCharacterValuation M.G m.toMul).toAdd χ.val, by simp only [zsmul_eq_mul, mul_comm]⟩
  let ev : D.lattice → (↥s → Z) := fun x f => ⟨_, mem x f⟩
  have hcont : Continuous ev := continuous_pi fun f =>
    (f.val.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
  refine DiscreteTopology.of_continuous_injective hcont ?_
  intro x y h
  apply Subtype.ext
  apply D.separates
  intro χ
  have hh : Set.EqOn (LinearMap.applyₗ x.val : (a →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ)
      (LinearMap.applyₗ y.val) (s : Set (a →ₗ[ℝ] ℝ)) :=
    fun f hf => congrArg Subtype.val (congrFun h ⟨f, hf⟩)
  exact LinearMap.eqOn_span hh (he.symm ▸ Submodule.subset_span (Set.mem_range_self χ) :
    D.pair χ ∈ Submodule.span ℝ (s : Set (a →ₗ[ℝ] ℝ)))

private theorem exists_realization {E : Type v} [AddCommGroup E] [Module ℝ E]
    {Λ : AddSubgroup E} (e : Weighted.HeightImage M.α ≃+ Λ) (full : FullLattice Λ) :
    ∃ p : E ≃ₗ[ℝ] a, ∀ m, p (e ((Weighted.twistedHeight M.α).height m)).val = D.height m := by
  have := D.discrete
  have : IsZLattice ℝ D.lattice := by
    constructor
    apply top_unique
    rw [← D.spans]
    exact Submodule.span_mono (by rintro _ ⟨m, rfl⟩; exact ⟨Additive.ofMul m, rfl⟩)
  obtain ⟨n, b, rfl⟩ := full
  let H := Submodule.span ℤ (Set.range b)
  let f : H ≃ₗ[ℤ] D.lattice :=
    (e.symm.trans (AddEquiv.ofBijective D.readHeight D.readHeight_bijective).symm).toIntLinearEquiv
  let d := b.restrictScalars ℤ
  let c := (d.map f).ofZLatticeBasis ℝ D.lattice
  let p := b.equiv c (Equiv.refl _)
  have hp : (p.toLinearMap.restrictScalars ℤ).comp H.subtype =
      D.lattice.subtype.comp f.toLinearMap := by
    apply d.ext
    intro i
    change p (b.restrictScalars ℤ i : E) = (f (d i)).val
    rw [Module.Basis.restrictScalars_apply]
    simp [p, c]
  refine ⟨p, fun m => ?_⟩
  let x : D.lattice := ⟨D.height m, Additive.ofMul m, rfl⟩
  have hx : f.symm x = e ((Weighted.twistedHeight M.α).height m) := by
    change e (D.readHeight x) = _
    exact congrArg e (Subtype.ext (funext fun χ => D.pair_height χ m))
  rw [← hx]
  have hp' : p (f.symm x).val = (f (f.symm x)).val := LinearMap.congr_fun hp (f.symm x)
  rw [f.apply_symm_apply] at hp'
  exact hp'

variable {E : Type v} [AddCommGroup E] [Module ℝ E]
  {Λ : AddSubgroup E} (e : Weighted.HeightImage M.α ≃+ Λ) (full : FullLattice Λ)

/-- Extend the prescribed lattice coordinates to real height coordinates. -/
def realize : E ≃ₗ[ℝ] a := (D.exists_realization e full).choose

theorem realize_height (m : rationalPoints M.G) :
    D.realize e full (e ((Weighted.twistedHeight M.α).height m)).val = D.height m :=
  (D.exists_realization e full).choose_spec m

theorem realize_relative (x : Λ) :
    (D.realize e full x.val).val ∈ relativeSpace R a ↔
      Weighted.leviHeightLinear L.L (e.symm x) = 0 := by
  obtain ⟨m, hm⟩ := (Weighted.twistedLog M.α).rangeRestrict_surjective (e.symm x)
  have hm' : (Weighted.twistedHeight M.α).height m.toMul = e.symm x :=
    (zero_add _).trans hm
  rw [← hm', ← show e ((Weighted.twistedHeight M.α).height m.toMul) = x from
    e.eq_symm_apply.mp hm', D.realize_height, Weighted.leviHeightLinear_point]
  exact D.relative m.toMul

#check realize

end Langlands.Stabilization.Local.WeightedPadic.ChamberFrame
