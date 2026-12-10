import Langlands.Representation.RealReductive.CompactCentreDiscreteSeriesExtensionStatement
import Langlands.Representation.RealReductive.FiniteCentralProductSquareIntegrableProof

/-! # Extending discrete series through a compact central product -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive.CompactCentreDerivedProduct.CartanData

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {P : CompactCentreDerivedProduct R} (C : P.CartanData 𝔱)

local notation "B" => P.derivedGroup.compactCartanSubgroup C.cartan
local notation "T" => centreIdentityComponent G

private theorem norm_centreCharacter (χ : T →* ℂˣ) (hχ : Continuous χ)
    [CompactSpace T] (t : T) : ‖(χ t : ℂ)‖ = 1 := by
  let f := (Units.coeHom ℂ).comp χ
  have hf : Continuous f := Units.continuous_val.comp hχ
  obtain ⟨M, hM⟩ := (isCompact_range hf).isBounded.exists_norm_le
  have hle (s : T) : ‖f s‖ ≤ 1 := by
    by_contra! h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M h
    exact (not_lt_of_ge (hM _ (Set.mem_range_self (s ^ n)))) (by
      rwa [map_pow, norm_pow])
  have hinv := hle t⁻¹
  change ‖(χ t⁻¹ : ℂ)‖ ≤ 1 at hinv
  rw [map_inv, Units.val_inv_eq_inv_val, norm_inv] at hinv
  exact le_antisymm (hle t) ((inv_le_one₀ (norm_pos_iff.mpr (χ t).ne_zero)).mp hinv)

private theorem scalar_action_trivial_on_kernel
    (σ : HilbertRepresentation.{v, w} (commutator G))
    (hZ : Subgroup.center (commutator G) ≤ B)
    (ξ : B →* ℂˣ) (χ : T →* ℂˣ)
    (hAgree : ∀ (d : B) (z : T), ((d : commutator G) : G) = (z : G) → ξ d = χ z)
    (hCentre : ∀ (z : Subgroup.center (commutator G)) (x : σ.Space),
      σ.action (z : commutator G) x = (ξ ⟨z, hZ z.property⟩ : ℂ) • x)
    (p : commutator G × T) (hp : p ∈ (derivedCentreMultiplication G).ker)
    (x : σ.Space) : (χ p.2 : ℂ) • σ.action p.1 x = x := by
  have hmul : (p.1 : G) * (p.2 : G) = 1 := MonoidHom.mem_ker.mp hp
  have heq : (p.1 : G) = ((p.2⁻¹ : T) : G) := eq_inv_of_mul_eq_one_left hmul
  have hc : p.1 ∈ Subgroup.center (commutator G) := by
    apply Subgroup.mem_center_iff.mpr
    intro d
    apply Subtype.ext
    change (d : G) * (p.1 : G) = (p.1 : G) * (d : G)
    rw [heq]
    exact Subgroup.mem_center_iff.mp
      (centreIdentityComponent_le_center (p.2⁻¹ : T).property) (d : G)
  let d : B := ⟨p.1, hZ hc⟩
  have hAction : σ.action p.1 x = (ξ d : ℂ) • x := hCentre ⟨p.1, hc⟩ x
  rw [hAction, hAgree d p.2⁻¹ heq, smul_smul, ← Units.val_mul,
    map_inv, mul_inv_cancel, Units.val_one, one_smul]

set_option maxHeartbeats 800000 in
/-- The descended action restricts on the same Hilbert space and is unitary. -/
private theorem exists_action_of_agreement
    (σ : HilbertRepresentation.{v, w} (commutator G)) (hσ : σ.IsIrreducible)
    (hU : σ.IsUnitary) (hZ : Subgroup.center (commutator G) ≤ B)
    (ξ : B →* ℂˣ) (χ : T →* ℂˣ) (hχ : Continuous χ)
    (hAgree : ∀ (d : B) (z : T), ((d : commutator G) : G) = (z : G) → ξ d = χ z)
    (hCentre : ∀ (z : Subgroup.center (commutator G)) (x : σ.Space),
      σ.action (z : commutator G) x = (ξ ⟨z, hZ z.property⟩ : ℂ) • x) :
    ∃ π : HilbertRepresentation.{v, w} G,
      π.IsIrreducible ∧ π.IsUnitary ∧ π.restrict (commutator G) = σ ∧
      ∀ (z : T) (x : π.Space), π.action (z : G) x = (χ z : ℂ) • x := by
  let χC : T →* ℂ := (Units.coeHom ℂ).comp χ
  have hχC : Continuous χC := Units.continuous_val.comp hχ
  have hKernel (p : commutator G × T) (hp : p ∈ (derivedCentreMultiplication G).ker)
      (x : σ.Space) : χC p.2 • σ.action p.1 x = x :=
    scalar_action_trivial_on_kernel C σ hZ ξ χ hAgree hCentre p hp x
  let : CommGroup T :=
    { Subgroup.toGroup (centreIdentityComponent G) with
      mul_comm := fun x y =>
        Subtype.ext (Subgroup.mem_center_iff.mp (centreIdentityComponent_le_center y.property) x) }
  obtain ⟨act, hact, hproduct⟩ := finiteCentralProductAction
    (D := commutator G) («T» := T) (G := G) (p := derivedCentreMultiplication G)
    P.finiteCentralCover σ χC hχC hKernel
  let π : HilbertRepresentation.{v, w} G :=
    { Space := σ.Space, action := act, continuous_action := hact }
  have hπ (d : commutator G) (z : T) (x : σ.Space) :
      π.action (derivedCentreMultiplication G (d, z)) x = (χ z : ℂ) • σ.action d x :=
    hproduct (d, z) x
  have hD (d : commutator G) (x : σ.Space) : π.action (d : G) x = σ.action d x := by
    simpa only [derivedCentreMultiplication_apply, Subgroup.coe_one, mul_one, map_one,
      Units.val_one, one_smul] using hπ d 1 x
  refine ⟨π, ⟨hσ.1, ?_⟩, ?_, ?_, ?_⟩
  · intro W hclosed hstable
    apply hσ.2 W hclosed
    intro d x hx
    simpa only [hD] using hstable (d : G) x hx
  · intro g x y
    obtain ⟨⟨d, z⟩, rfl⟩ := P.finiteCentralCover.surjective g
    let := P.torus_compact
    have hz : (starRingEnd ℂ) (χ z : ℂ) * (χ z : ℂ) = 1 := by
      rw [Complex.conj_mul', norm_centreCharacter χ hχ z]
      norm_num
    rw [hπ, hπ, inner_smul_left, inner_smul_right, ← mul_assoc, hz, one_mul, hU]
  · have hact_eq : act.comp (commutator G).subtype = σ.action := by
      ext d x
      exact hD d x
    have hEq (f : commutator G →* (σ.Space →L[ℂ] σ.Space))
        (hf : Archimedean.IsContinuousRepresentation f) (he : f = σ.action) :
        { σ with action := f, continuous_action := hf } = σ := by
      subst f
      cases σ
      rfl
    exact hEq _ (π.restrict (commutator G)).continuous_action hact_eq
  · intro z x
    simpa only [derivedCentreMultiplication_apply, Subgroup.coe_one, one_mul, map_one,
      one_apply_eq_self] using hπ 1 z x

end Langlands.RealReductive.CompactCentreDerivedProduct.CartanData

namespace Langlands.RealReductive.CompactCentreDerivedProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : CompactCentreDerivedProduct R)

local notation "T" => centreIdentityComponent G

/-- When the central torus acts by scalars, the product Haar measure gives the
same square-integrability condition on the ambient and derived coefficients. -/
private theorem isDiscreteSeries_of_restrict
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    [MeasurableSpace P.derivedGroup.zeroGroup] [BorelSpace P.derivedGroup.zeroGroup]
    [MeasurableSpace T] [BorelSpace T]
    {μ : Measure R.zeroGroup} {ν : Measure P.derivedGroup.zeroGroup} {τ : Measure T}
    [IsProbabilityMeasure τ] (hμ : (ν.prod τ).map P.zeroGroupMultiplication = μ)
    {π : HilbertRepresentation.{v, w} G} (hirr : π.IsIrreducible) (hU : π.IsUnitary)
    {χ : T →* ℂˣ} (hχ : ∀ (z : T) (x : π.Space),
      π.action (z : G) x = (χ z : ℂ) • x)
    (hD : IsDiscreteSeries P.derivedGroup (π.restrict (commutator G)) ν) :
    IsDiscreteSeries R π μ := by
  let : SecondCountableTopology
      (Matrix (Fin (Module.finrank ℝ 𝔸)) (Fin (Module.finrank ℝ 𝔸)) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin (Module.finrank ℝ 𝔸) →
      Fin (Module.finrank ℝ 𝔸) → ℂ))
  let : SecondCountableTopology G := R.isEmbedding_complexMatrixRealization.secondCountableTopology
  let : SecondCountableTopology T :=
    TopologicalSpace.Subtype.secondCountableTopology (T : Set G)
  have hunit : IsUnitaryOnZeroGroup R π := fun g => hU (g : G)
  refine ⟨hunit, ?_⟩
  intro x hx y hy
  have hfin := P.kFiniteVectors_restrict_eq hχ
  have hL := hD.2 x (hfin.symm ▸ hx) y (hfin.symm ▸ hy)
  have hfst : MeasurePreserving Prod.fst (ν.prod τ) ν := measurePreserving_fst
  have hprod := hL.norm.comp_measurePreserving hfst
  let f : R.zeroGroup → ℂ := fun g => ⟪x, π.action (g : G) y⟫_ℂ
  have hf : Continuous f := continuous_const.inner
    (π.continuous_action.comp (continuous_subtype_val.prodMk continuous_const))
  have heq : (fun a => ‖f (P.zeroGroupMultiplication a)‖) =
      (fun d : P.derivedGroup.zeroGroup => ‖⟪x, π.action ((d : commutator G) : G) y⟫_ℂ‖) ∘
        Prod.fst := by
    funext a
    change ‖⟪x, π.action (derivedCentreMultiplication G (a.1, a.2)) y⟫_ℂ‖ = _
    rw [action_product hχ]
    change ‖⟪x, (χ a.2 : ℂ) • π.action ((a.1 : commutator G) : G) y⟫_ℂ‖ =
      ‖⟪x, π.action ((a.1 : commutator G) : G) y⟫_ℂ‖
    rw [inner_smul_right, norm_mul, P.norm_character_eq_one hχ hunit hirr, one_mul]
  change MemLp f 2 μ
  apply (memLp_norm_iff hf.aestronglyMeasurable).mp
  rw [← hμ]
  apply (memLp_map_measure_iff hf.norm.aestronglyMeasurable
    P.continuous_zeroGroupMultiplication.measurable.aemeasurable).mpr
  change MemLp (fun a => ‖f (P.zeroGroupMultiplication a)‖) 2 (ν.prod τ)
  rw [heq]
  exact hprod

end Langlands.RealReductive.CompactCentreDerivedProduct

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- The specified torus character extends the derived discrete series. -/
theorem compactCentreDiscreteSeriesExtension :
    CompactCentreDiscreteSeriesExtensionStatement.{u, v, w} R := by
  intro P 𝔱 C _ _ _ _ _ _ _ _ μ ν τ hτ hμ σ hσ hDS hZ ξ χ hχ hAgree hCentre
  let := hτ
  have hU : σ.IsUnitary := fun d => hDS.1 ⟨d, P.derived_zeroGroup.symm ▸ Subgroup.mem_top d⟩
  obtain ⟨π, hπ, hπU, hEq, hScalar⟩ := C.exists_action_of_agreement σ hσ hU hZ ξ χ hχ
    hAgree hCentre
  exact ⟨π, hπ, P.isDiscreteSeries_of_restrict hμ hπ hπU hScalar (hEq.symm ▸ hDS), hEq,
    hScalar⟩

end Langlands.RealReductive
