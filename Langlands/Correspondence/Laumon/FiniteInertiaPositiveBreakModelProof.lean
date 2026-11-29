import Langlands.Correspondence.Laumon.SlopeIntegrality
import Langlands.Galois.Local.WildInertiaCommutators
import Langlands.Representation.CommutatorTwistModel
import Langlands.Analysis.UltrametricMatrixPower

/-!
# Finite-image models of the positive breaks on inertia

Proof of `Langlands.Henniart.Laumon.FiniteInertiaPositiveBreakModelStatement`. A continuous
`ℓ`-adic representation `ρ` of absolute inertia, `ℓ` different from the residue characteristic
`p`, is trivial on the elements of wild inertia whose matrices are congruent to `1`: such an
element `x` has `p`-power powers tending to `1`, while `‖ρ(x) ^ (p ^ a) - 1‖ = ‖ρ(x) - 1‖`
since `p` is a unit in `ℓ`-adic coefficients. Such matrices form a neighbourhood of `1`, which
contains an open normal subgroup `N` of finite index. Twisting by characters trivial on wild
inertia (`Langlands.CommutatorTwistModel.exists_model`) gives a representation trivial on `N`,
hence with finite image, with the same restriction dimensions on wild inertia.
-/

noncomputable section

universe u₁ u₂ u₄

open ValuativeRel Topology
open scoped Matrix.Norms.Elementwise
open Langlands.Ramification.Local (localAbsoluteUpperRamificationGroup localWildInertia)
open Langlands.Henniart.LocalNumerical (IsLadicContinuous IsLadicDefinedOverFiniteExtension)
open Langlands.LocalGalois.SepClosed (absoluteInertia)

namespace Langlands.Henniart.Laumon

namespace FiniteInertiaPositiveBreakModel

section Group

variable {G : Type*} [Group G]

/-- A homomorphism trivial on an open subgroup is continuous, for any topology on the target. -/
theorem continuous_of_forall_mem_eq_one [TopologicalSpace G] [IsTopologicalGroup G]
    {M : Type*} [Monoid M] [TopologicalSpace M] (f : G →* M) (N : Subgroup G)
    (hN : IsOpen (N : Set G)) (hf : ∀ n ∈ N, f n = 1) : Continuous f := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_)
  have h1 : (N : Set G) ∈ 𝓝 (g⁻¹ * g) := by
    rw [inv_mul_cancel]
    exact hN.mem_nhds N.one_mem
  filter_upwards
    [((continuous_const (y := g⁻¹)).mul continuous_id).continuousAt.preimage_mem_nhds h1]
    with h hh
  have hh' : g⁻¹ * h ∈ N := hh
  calc f h = f (g * (g⁻¹ * h)) := by rw [mul_inv_cancel_left]
    _ = f g := by rw [map_mul, hf _ hh', mul_one]

/-- A homomorphism trivial on a normal subgroup of finite index has finite image. -/
theorem finite_range_of_forall_mem_eq_one {M : Type*} [Monoid M] (f : G →* M) (N : Subgroup G)
    [N.Normal] [N.FiniteIndex] (hf : ∀ n ∈ N, f n = 1) : (Set.range f).Finite :=
  (CommutatorTwistModel.finite_range_comp_subtype f ⊤ N fun x hx _ => hf x hx).subset
    (by rintro _ ⟨g, rfl⟩; exact ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩)

end Group

section Coefficients

variable {G : Type*} [Group G] (ℓ : ℕ) [Fact ℓ.Prime]
  {V : Type*} [AddCommGroup V] [Module (PadicAlgCl ℓ) V] [FiniteDimensional (PadicAlgCl ℓ) V]

/-- A representation over `PadicAlgCl ℓ` with finite image is defined over a finite extension
of `ℚ_[ℓ]`: adjoin its finitely many matrix entries in a basis. -/
theorem isLadicDefinedOverFiniteExtension_of_finite_range (σ : Representation (PadicAlgCl ℓ) G V)
    (hfin : (Set.range σ).Finite) :
    IsLadicDefinedOverFiniteExtension ℓ (FiniteRepresentation.of σ) := by
  let b := Module.finBasis (PadicAlgCl ℓ) V
  let d := Module.finrank (PadicAlgCl ℓ) V
  let S : Set (PadicAlgCl ℓ) := Set.range fun x : Set.range σ × Fin d × Fin d =>
    b.repr ((x.1 : Module.End (PadicAlgCl ℓ) V) (b x.2.2)) x.2.1
  have : Finite (Set.range σ) := hfin.to_subtype
  have : Finite S := (Set.finite_range _).to_subtype
  refine ⟨IntermediateField.adjoin ℚ_[ℓ] S,
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral, b, fun g i j => ?_⟩
  exact IntermediateField.subset_adjoin _ _ ⟨(⟨σ g, g, rfl⟩, i, j), rfl⟩

variable [TopologicalSpace G]

omit [FiniteDimensional (PadicAlgCl ℓ) V] in
/-- The matrix entries of a continuous `ℓ`-adic representation are continuous. -/
theorem continuous_entry (ρ : Representation (PadicAlgCl ℓ) G V)
    (hρ : letI : TopologicalSpace (Module.End (PadicAlgCl ℓ) V) :=
      moduleTopology (PadicAlgCl ℓ) (Module.End (PadicAlgCl ℓ) V); Continuous ρ)
    {ι : Type*} (b : Module.Basis ι (PadicAlgCl ℓ) V) (i j : ι) :
    Continuous fun g => b.repr (ρ g (b j)) i := by
  let _ : TopologicalSpace (Module.End (PadicAlgCl ℓ) V) :=
    moduleTopology (PadicAlgCl ℓ) (Module.End (PadicAlgCl ℓ) V)
  have : IsModuleTopology (PadicAlgCl ℓ) (Module.End (PadicAlgCl ℓ) V) := ⟨rfl⟩
  let φ : Module.End (PadicAlgCl ℓ) V →ₗ[PadicAlgCl ℓ] PadicAlgCl ℓ :=
    (b.coord i).comp (LinearMap.applyₗ (b j))
  exact (IsModuleTopology.continuous_of_linearMap φ).comp hρ

omit [FiniteDimensional (PadicAlgCl ℓ) V] in
/-- For a continuous `ℓ`-adic representation, the elements whose matrix lies within `r` of the
identity form an open set. -/
theorem isOpen_setOf_norm_sub_one_lt (ρ : Representation (PadicAlgCl ℓ) G V)
    (hρ : letI : TopologicalSpace (Module.End (PadicAlgCl ℓ) V) :=
      moduleTopology (PadicAlgCl ℓ) (Module.End (PadicAlgCl ℓ) V); Continuous ρ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι (PadicAlgCl ℓ) V) {r : ℝ}
    (hr : 0 < r) : IsOpen {g : G | ‖LinearMap.toMatrixAlgEquiv b (ρ g) - 1‖ < r} := by
  have : {g : G | ‖LinearMap.toMatrixAlgEquiv b (ρ g) - 1‖ < r} =
      ⋂ i, ⋂ j, {g | ‖b.repr (ρ g (b j)) i - (1 : Matrix ι ι (PadicAlgCl ℓ)) i j‖ < r} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Matrix.norm_lt_iff hr, Matrix.sub_apply,
      LinearMap.toMatrixAlgEquiv_apply]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_lt (continuous_norm.comp ((continuous_entry ℓ ρ hρ b i j).sub continuous_const))
      continuous_const

end Coefficients

section Inertia

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (Ω : Type*) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  (ℓ : ℕ) [Fact ℓ.Prime]
  {V : Type*} [AddCommGroup V] [Module (PadicAlgCl ℓ) V] [FiniteDimensional (PadicAlgCl ℓ) V]

/-- For `ℓ` different from the residue characteristic `p`, the integer `p` has `ℓ`-adic norm one. -/
theorem norm_ringChar_eq_one (hℓ : ((ℓ : ℕ) : 𝓀[K]) ≠ 0) :
    ‖((ringChar 𝓀[K] : ℕ) : PadicAlgCl ℓ)‖ = 1 := by
  have hp : (ringChar 𝓀[K]).Prime := CharP.prime_ringChar 𝓀[K]
  have hndvd : ¬ ringChar 𝓀[K] ∣ ℓ := fun h => hℓ ((ringChar.spec 𝓀[K] ℓ).mpr h)
  have hcop : Nat.Coprime ℓ (ringChar 𝓀[K]) := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    exact hndvd
  have h1 : ‖((ringChar 𝓀[K] : ℕ) : ℚ_[ℓ])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr hcop
  rw [← PadicAlgCl.norm_extends ℓ] at h1
  simpa using h1

omit [FiniteDimensional (PadicAlgCl ℓ) V] in
/-- A continuous `ℓ`-adic representation of inertia, `ℓ` different from the residue
characteristic, is trivial on every element of wild inertia whose matrix is within distance
less than one of the identity. -/
theorem eq_one_of_mem_localWildInertia
    (ρ : Representation (PadicAlgCl ℓ) (absoluteInertia K Ω) V)
    (hρ : letI : TopologicalSpace (Module.End (PadicAlgCl ℓ) V) :=
      moduleTopology (PadicAlgCl ℓ) (Module.End (PadicAlgCl ℓ) V); Continuous ρ)
    (hℓ : ((ℓ : ℕ) : 𝓀[K]) ≠ 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι (PadicAlgCl ℓ) V)
    {x : absoluteInertia K Ω} (hx : (x : Ω ≃ₐ[K] Ω) ∈ localWildInertia K Ω)
    (hx1 : ‖LinearMap.toMatrixAlgEquiv b (ρ x) - 1‖ < 1) : ρ x = 1 := by
  have hM : LinearMap.toMatrixAlgEquiv b (ρ x) = 1 := by
    refine UltrametricMatrix.eq_one_of_forall_exists_norm_pow_sub_one_lt _ hx1
      (norm_ringChar_eq_one K ℓ hℓ) fun ε hε => ?_
    have hW : {g : absoluteInertia K Ω | ‖LinearMap.toMatrixAlgEquiv b (ρ g) - 1‖ < ε} ∈ 𝓝 1 :=
      (isOpen_setOf_norm_sub_one_lt ℓ ρ hρ b hε).mem_nhds (by simpa using hε)
    obtain ⟨u, hu, hsub⟩ := (mem_nhds_induced _ _ _).mp hW
    obtain ⟨a, ha⟩ := Ramification.Local.exists_pow_mem_of_mem_localWildInertia K Ω hx hu
    refine ⟨a, ?_⟩
    have : x ^ ringChar 𝓀[K] ^ a ∈
        {g : absoluteInertia K Ω | ‖LinearMap.toMatrixAlgEquiv b (ρ g) - 1‖ < ε} :=
      hsub (by simpa using ha)
    simpa [map_pow] using this
  exact (LinearMap.toMatrixAlgEquiv b).injective (hM.trans (map_one _).symm)

/-- Every neighbourhood of `1` in absolute inertia contains an open normal subgroup of finite
index: the elements fixing a finite Galois subextension. -/
theorem exists_open_normal_subset {U : Set (absoluteInertia K Ω)} (hU : U ∈ 𝓝 1) :
    ∃ N : Subgroup (absoluteInertia K Ω), N.Normal ∧ N.FiniteIndex ∧
      IsOpen (N : Set (absoluteInertia K Ω)) ∧ (N : Set (absoluteInertia K Ω)) ⊆ U := by
  obtain ⟨u, hu, hsub⟩ := (mem_nhds_induced _ _ _).mp hU
  obtain ⟨M, hM⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois u).mp hu
  have hker := IntermediateField.restrictNormalHom_ker M.toIntermediateField
  have : M.toIntermediateField.fixingSubgroup.FiniteIndex :=
    hker ▸ Subgroup.finiteIndex_ker _
  refine ⟨M.toIntermediateField.fixingSubgroup.comap (absoluteInertia K Ω).subtype,
    inferInstance, inferInstance,
    (IntermediateField.fixingSubgroup_isOpen M.toIntermediateField).preimage
      continuous_subtype_val, fun x hx => hsub (hM hx)⟩

end Inertia

end FiniteInertiaPositiveBreakModel

open FiniteInertiaPositiveBreakModel in
/-- **Finite-image models of the positive breaks** (Laumon (2.1.2.4)–(2.1.2.6)). -/
theorem finiteInertiaPositiveBreakModel :
    FiniteInertiaPositiveBreakModelStatement.{u₁, u₂, u₄} := by
  intro K _ _ _ _ Ω _ _ _ ℓ _ hℓ A hA _
  let I := absoluteInertia K Ω
  let ρ := A.representation
  let b := Module.finBasis (PadicAlgCl ℓ) A
  have hU : {g : I | ‖LinearMap.toMatrixAlgEquiv b (ρ g) - 1‖ < 1} ∈ 𝓝 (1 : I) :=
    (isOpen_setOf_norm_sub_one_lt ℓ ρ hA b one_pos).mem_nhds (by simp)
  obtain ⟨N, hNn, hNf, hNo, hNU⟩ := exists_open_normal_subset K Ω hU
  let Z := (localWildInertia K Ω).comap I.subtype
  have hZ : ∀ g h : I, g * h * g⁻¹ * h⁻¹ ∈ Z := fun g h =>
    Ramification.Local.commutator_mem_localWildInertia K Ω g.2 h.2
  have hρ : ∀ x ∈ N, x ∈ Z → ρ x = 1 := fun x hxN hxZ =>
    eq_one_of_mem_localWildInertia K Ω ℓ ρ hA hℓ b hxZ (hNU hxN)
  obtain ⟨σ, hσN, hσZ⟩ := CommutatorTwistModel.exists_model Z N hZ ρ hρ
  have hfin : (Set.range σ).Finite := finite_range_of_forall_mem_eq_one σ N hσN
  refine ⟨FiniteRepresentation.of σ, ?_, isLadicDefinedOverFiniteExtension_of_finite_range ℓ σ hfin,
    hfin, rfl, fun u hu => hσZ _ (Subgroup.comap_mono
      (Ramification.Local.localAbsoluteUpperRamificationGroup_le_localWildInertia K Ω hu))⟩
  let _ : TopologicalSpace (Module.End (PadicAlgCl ℓ) A) :=
    moduleTopology (PadicAlgCl ℓ) (Module.End (PadicAlgCl ℓ) A)
  exact continuous_of_forall_mem_eq_one σ N hNo hσN

end Langlands.Henniart.Laumon
