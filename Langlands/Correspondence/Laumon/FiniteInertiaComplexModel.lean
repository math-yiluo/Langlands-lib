import Langlands.Correspondence.HenniartLadicClasses
import Langlands.LocalFactor.Ramification.LocalWeilBreakProof
import Mathlib.Topology.Instances.Matrix

/-!
# Finite-image ℓ-adic representations of inertia and their complex finite models

A continuous ℓ-adic representation of the absolute inertia group with finite image factors
through the inertia group of a finite Galois subextension. Transporting coefficients along a
field isomorphism `PadicAlgCl ℓ ≃+* ℂ` gives a complex representation of that finite inertia
group whose upper fixed spaces have the dimensions of the ℓ-adic ones. For such a complex
representation whose upper fixed spaces vanish up to some `μ > 0` and are everything above
it, the Swan conductor is `μ` times the dimension.
-/

noncomputable section

universe uG uK uL uΩ uV

open Topology
open Langlands.Ramification Langlands.Ramification.Local
open Langlands.Henniart.LocalNumerical (IsLadicContinuous)
open Langlands.LocalGalois.SepClosed (absoluteInertia)

namespace Langlands.Henniart.Laumon

section Kernel

/-- The module topology on the endomorphisms of a finite-dimensional space over
`PadicAlgCl ℓ` is Hausdorff. -/
theorem t2Space_end_moduleTopology {ℓ : ℕ} [Fact ℓ.Prime] (V : Type uV) [AddCommGroup V]
    [Module (PadicAlgCl ℓ) V] [FiniteDimensional (PadicAlgCl ℓ) V] :
    @T2Space (Module.End (PadicAlgCl ℓ) V)
      (moduleTopology (PadicAlgCl ℓ) (Module.End (PadicAlgCl ℓ) V)) := by
  let : TopologicalSpace (Module.End (PadicAlgCl ℓ) V) :=
    moduleTopology (PadicAlgCl ℓ) (Module.End (PadicAlgCl ℓ) V)
  have : IsModuleTopology (PadicAlgCl ℓ) (Module.End (PadicAlgCl ℓ) V) := ⟨rfl⟩
  let b := Module.finBasis (PadicAlgCl ℓ) V
  let e := LinearMap.toMatrix b b
  have hc : Continuous e.toLinearMap := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  exact T2Space.of_injective_continuous e.injective hc

/-- A continuous ℓ-adic representation with finite image has an open kernel. -/
theorem isOpen_ker_of_finite_range {G : Type uG} [Group G] [TopologicalSpace G] {ℓ : ℕ}
    [Fact ℓ.Prime] (B : FiniteRepresentation.{0, uG, uV} (PadicAlgCl ℓ) G)
    (hB : IsLadicContinuous ℓ B) (hfin : (Set.range B.representation).Finite) :
    IsOpen (B.representation.ker : Set G) := by
  let : TopologicalSpace (Module.End (PadicAlgCl ℓ) B) :=
    moduleTopology (PadicAlgCl ℓ) (Module.End (PadicAlgCl ℓ) B)
  have : T2Space (Module.End (PadicAlgCl ℓ) B) := t2Space_end_moduleTopology B
  have hclosed : IsClosed (Set.range B.representation \ {1}) :=
    (hfin.subset Set.sdiff_subset).isClosed
  have hcompl : (B.representation.ker : Set G)ᶜ =
      B.representation ⁻¹' (Set.range B.representation \ {1}) := by
    ext g
    simp [MonoidHom.mem_ker]
  rw [← isClosed_compl_iff, hcompl]
  exact IsClosed.preimage hB hclosed

end Kernel

section Local

variable (K : Type uK) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  (Ω : Type uΩ) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

/-- An open subgroup of absolute inertia contains the kernel of the restriction to the
inertia group of some finite Galois subextension. -/
theorem exists_finiteGalois_restriction_ker_le (N : Subgroup (absoluteInertia K Ω))
    (hN : IsOpen (N : Set (absoluteInertia K Ω))) :
    ∃ L : FiniteGaloisIntermediateField K Ω, ∀ σ : absoluteInertia K Ω,
      SepClosed.absoluteInertiaRestriction K Ω L σ = 1 → σ ∈ N := by
  have hN1 : (N : Set (absoluteInertia K Ω)) ∈ 𝓝 (1 : absoluteInertia K Ω) :=
    hN.mem_nhds N.one_mem
  rw [nhds_subtype, Filter.mem_comap] at hN1
  obtain ⟨U, hU, hUN⟩ := hN1
  obtain ⟨E, hEfin, hEnormal, hEU⟩ := (krullTopology_mem_nhds_one_iff_of_normal K Ω U).mp hU
  let L : FiniteGaloisIntermediateField K Ω :=
    { toIntermediateField := E
      finiteDimensional := hEfin
      isGalois :=
        { to_isSeparable := Algebra.isSeparable_tower_bot_of_isSeparable K E Ω
          to_normal := hEnormal } }
  refine ⟨L, fun σ hσ => ?_⟩
  have hw1 : absoluteFiniteRestriction K Ω L σ = 1 := congrArg Subtype.val hσ
  have hfix : σ.val ∈ E.fixingSubgroup :=
    (FiniteGaloisIntermediateField.mem_fixingSubgroup_iff σ.val L).mpr hw1
  exact hUN (hEU hfix)

/-- The absolute upper ramification groups `G^r`, `r ≥ 0`, lie in absolute inertia. -/
theorem localAbsoluteUpperRamificationGroup_le_absoluteInertia {r : ℝ} (hr : 0 ≤ r) :
    localAbsoluteUpperRamificationGroup K Ω r ≤ absoluteInertia K Ω :=
  (localAbsoluteUpperRamificationGroup_antitone K Ω hr).trans
    (le_of_eq (absoluteUpperInertia K Ω))

/-- Restriction from absolute inertia carries the absolute upper group `G^r` (`r ≥ 0`) onto the
finite upper group `Gal(L/K)^r` inside the inertia group of `L/K`. -/
theorem map_absoluteUpper_subgroupOf_inertia (L : FiniteGaloisIntermediateField K Ω)
    {r : ℝ} (hr : 0 ≤ r) :
    ((localAbsoluteUpperRamificationGroup K Ω r).subgroupOf (absoluteInertia K Ω)).map
        (SepClosed.absoluteInertiaRestriction K Ω L).toMonoidHom =
      (localUpperRamificationGroup K L r).subgroupOf
        (inertia (SepClosed.finiteTopologicalData K Ω L) K) := by
  have hfin : localUpperRamificationGroup K L r ≤
      inertia (SepClosed.finiteTopologicalData K Ω L) K := by
    rw [← upperRamificationGroup_zero (SepClosed.finiteTopologicalData K Ω L) K]
    exact upperRamificationGroup_antitone (SepClosed.finiteTopologicalData K Ω L) K hr
  apply Subgroup.map_injective (inertia (SepClosed.finiteTopologicalData K Ω L) K).subtype_injective
  rw [Subgroup.map_subgroupOf_eq_of_le hfin, Subgroup.map_map]
  change ((localAbsoluteUpperRamificationGroup K Ω r).subgroupOf (absoluteInertia K Ω)).map
      ((absoluteFiniteRestriction K Ω L).toMonoidHom.comp (absoluteInertia K Ω).subtype) =
    localUpperRamificationGroup K L r
  rw [← Subgroup.map_map, Subgroup.map_subgroupOf_eq_of_le
    (localAbsoluteUpperRamificationGroup_le_absoluteInertia K Ω hr)]
  exact Wintenberger.localAbsoluteUpperFiniteImage K Ω L r (by linarith)

/-- A continuous ℓ-adic representation of absolute inertia with finite image factors through
the restriction to the inertia group of some finite Galois subextension. -/
theorem exists_finiteInertia_factorization {ℓ : ℕ} [Fact ℓ.Prime]
    (B : FiniteRepresentation.{0, uΩ, uV} (PadicAlgCl ℓ) (absoluteInertia K Ω))
    (hB : IsLadicContinuous ℓ B) (hfin : (Set.range B.representation).Finite) :
    ∃ (L : FiniteGaloisIntermediateField K Ω)
      (B' : inertia (SepClosed.finiteTopologicalData K Ω L) K →* Module.End (PadicAlgCl ℓ) B),
      B'.comp (SepClosed.absoluteInertiaRestriction K Ω L).toMonoidHom = B.representation := by
  obtain ⟨L, hL⟩ := exists_finiteGalois_restriction_ker_le K Ω B.representation.ker
    (isOpen_ker_of_finite_range B hB hfin)
  let π : absoluteInertia K Ω →* inertia (SepClosed.finiteTopologicalData K Ω L) K :=
    (SepClosed.absoluteInertiaRestriction K Ω L).toMonoidHom
  have hsurj : Function.Surjective π := by
    intro τ
    obtain ⟨σ, hσ⟩ := absoluteInertiaRestrictionSurjectivity K Ω L τ
    exact ⟨σ, hσ⟩
  have hker : π.ker ≤ B.representation.ker := fun σ hσ => hL σ hσ
  let e := QuotientGroup.quotientKerEquivOfSurjective π hsurj
  let B' := (QuotientGroup.lift π.ker B.representation hker).comp e.symm.toMonoidHom
  refine ⟨L, B', MonoidHom.ext fun σ => ?_⟩
  have h1 : e.symm (π σ) = (σ : absoluteInertia K Ω ⧸ π.ker) := e.symm_apply_eq.mpr rfl
  change QuotientGroup.lift π.ker B.representation hker (e.symm (π σ)) = B.representation σ
  rw [h1, QuotientGroup.lift_mk]

/-- For a factorization `B = B' ∘ restriction`, the fixed space of `G^r` (`r ≥ 0`) in `B` is
the fixed space of `Gal(L/K)^r` under `B'`. -/
theorem fixedVectors_absoluteUpper_eq_of_factorization {ℓ : ℕ} [Fact ℓ.Prime]
    (B : FiniteRepresentation.{0, uΩ, uV} (PadicAlgCl ℓ) (absoluteInertia K Ω))
    (L : FiniteGaloisIntermediateField K Ω)
    (B' : inertia (SepClosed.finiteTopologicalData K Ω L) K →* Module.End (PadicAlgCl ℓ) B)
    (hB' : B'.comp (SepClosed.absoluteInertiaRestriction K Ω L).toMonoidHom = B.representation)
    {r : ℝ} (hr : 0 ≤ r) :
    fixedVectors B.representation
        ((localAbsoluteUpperRamificationGroup K Ω r).comap (absoluteInertia K Ω).subtype) =
      fixedVectors B' ((localUpperRamificationGroup K L r).subgroupOf
        (inertia (SepClosed.finiteTopologicalData K Ω L) K)) := by
  rw [← map_absoluteUpper_subgroupOf_inertia K Ω L hr, ← fixedVectors_comp_eq_map, hB']
  rfl

end Local

section Coefficients

/-- Transport of coefficients along a field isomorphism `e : PadicAlgCl ℓ ≃+* ℂ`: a
representation over `PadicAlgCl ℓ` on a finite-dimensional space gives a complex
representation on the same additive group, of the same dimension and with fixed spaces of
the same dimensions. -/
theorem exists_complex_transport {G : Type uG} [Group G] {ℓ : ℕ} [Fact ℓ.Prime]
    (e : PadicAlgCl ℓ ≃+* ℂ) (X : Type uV) [AddCommGroup X] [Module (PadicAlgCl ℓ) X]
    [FiniteDimensional (PadicAlgCl ℓ) X] (B : Representation (PadicAlgCl ℓ) G X) :
    ∃ (_ : Module ℂ X) (_ : FiniteDimensional ℂ X) (ρ : Representation ℂ G X),
      Module.finrank ℂ X = Module.finrank (PadicAlgCl ℓ) X ∧
      ∀ S : Subgroup G, Module.finrank ℂ (fixedVectors ρ S) =
        Module.finrank (PadicAlgCl ℓ) (fixedVectors B S) := by
  let : Module ℂ X := Module.compHom X e.symm.toRingHom
  have hsmul (r : PadicAlgCl ℓ) (m : X) : r • m = e r • m := by
    change r • m = e.symm (e r) • m
    rw [RingEquiv.symm_apply_apply]
  let ρ : Representation ℂ G X :=
    { toFun := fun g =>
        { toFun := B g
          map_add' := (B g).map_add
          map_smul' := fun c v => (B g).map_smul (e.symm c) v }
      map_one' := by
        refine LinearMap.ext fun v => ?_
        change B 1 v = v
        rw [map_one]
        rfl
      map_mul' := fun g g' => by
        refine LinearMap.ext fun v => ?_
        change B (g * g') v = B g (B g' v)
        rw [map_mul]
        rfl }
  have hrank : Module.rank (PadicAlgCl ℓ) X = Module.rank ℂ X :=
    rank_eq_of_equiv_equiv e (AddEquiv.refl X) e.bijective (fun r m => hsmul r m)
  have hfd : FiniteDimensional ℂ X := by
    apply Module.rank_lt_aleph0_iff.mp
    rw [← hrank]
    exact Module.rank_lt_aleph0 (PadicAlgCl ℓ) X
  refine ⟨inferInstance, hfd, ρ, (congrArg Cardinal.toNat hrank).symm, fun S => ?_⟩
  let j : fixedVectors B S ≃+ fixedVectors ρ S :=
    { toFun := fun v => ⟨v.1, v.2⟩
      invFun := fun v => ⟨v.1, v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have h := rank_eq_of_equiv_equiv e j e.bijective (fun r m => Subtype.ext (hsmul r m.1))
  exact (congrArg Cardinal.toNat h).symm

end Coefficients

section Local

variable (K : Type uK) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  (Ω : Type uΩ) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

/-- A continuous ℓ-adic representation of absolute inertia with finite image has a complex
model at a finite level: a finite Galois subextension `L` and a complex representation of the
inertia group of `L/K` of the same rank, whose fixed space under `Gal(L/K)^r` has, for every
`r ≥ 0`, the dimension of the space fixed by `G^r` in the ℓ-adic representation. The
coefficients are transported along `e`. -/
theorem exists_finiteInertia_complexModel {ℓ : ℕ} [Fact ℓ.Prime] (e : PadicAlgCl ℓ ≃+* ℂ)
    (B : FiniteRepresentation.{0, uΩ, uV} (PadicAlgCl ℓ) (absoluteInertia K Ω))
    (hB : IsLadicContinuous ℓ B) (hfin : (Set.range B.representation).Finite) :
    ∃ (L : FiniteGaloisIntermediateField K Ω) (V : Type uV) (_ : AddCommGroup V)
      (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (ρ : Representation ℂ (inertia (SepClosed.finiteTopologicalData K Ω L) K) V),
      Module.finrank ℂ V = B.rank ∧
      ∀ r : ℝ, 0 ≤ r →
        Module.finrank ℂ (inertiaUpperFixedVectors (SepClosed.finiteTopologicalData K Ω L) K ρ r) =
          Module.finrank (PadicAlgCl ℓ) (fixedVectors B.representation
            ((localAbsoluteUpperRamificationGroup K Ω r).comap (absoluteInertia K Ω).subtype)) := by
  obtain ⟨L, B', hB'⟩ := exists_finiteInertia_factorization K Ω B hB hfin
  obtain ⟨instC, instFD, ρ, hrank, hfixed⟩ := exists_complex_transport e B B'
  refine ⟨L, B, inferInstance, instC, instFD, ρ, hrank, fun r hr => ?_⟩
  rw [fixedVectors_absoluteUpper_eq_of_factorization K Ω B L B' hB' hr]
  exact hfixed _

omit [IsNonarchimedeanLocalField K] in
/-- A complex representation of the inertia group of a finite extension `L₀/K` whose upper
fixed spaces vanish for `0 < u ≤ μ` and are everything for `u > μ`, where `μ > 0`, has Swan
conductor `μ · dim`, given the weighted-break formula `hT` for its Swan conductor. If the
space is nonzero, `μ` is its single upper break; if it is zero, there is no break and both
sides vanish. -/
theorem inertiaSwanConductor_eq_of_single_break {L₀ : Type uL} [Field L₀] [Algebra K L₀]
    [FiniteDimensional K L₀] (T : LocalField.TopologicalData K L₀)
    {V : Type uV} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (inertia T K) V)
    (hT : (inertiaSwanConductor T K ρ : ℝ) =
      ∑ r ∈ upperBreakSupport T K ρ, r * (upperBreakMultiplicities T K ρ r : ℝ))
    {μ : ℝ} (hμ : 0 < μ)
    (hlow : ∀ u : ℝ, 0 < u → u ≤ μ → inertiaUpperFixedVectors T K ρ u = ⊥)
    (hhigh : ∀ u : ℝ, μ < u → inertiaUpperFixedVectors T K ρ u = ⊤) :
    (inertiaSwanConductor T K ρ : ℝ) = μ * Module.finrank ℂ V := by
  rw [hT]
  by_cases hne : (upperBreakSupport T K ρ).Nonempty
  · have hmin : μ ≤ minimumUpperBreak T K ρ hne :=
      (le_minimumUpperBreak_iff_fixed_eq_bot T K ρ hne hμ).mpr (hlow μ hμ le_rfl)
    have heq : ∀ r ∈ upperBreakSupport T K ρ, r = μ := by
      intro r hr
      refine le_antisymm ?_ (hmin.trans (minimumUpperBreak_le T K ρ hne hr))
      by_contra h
      push Not at h
      have hb : μ < (μ + r) / 2 := by linarith
      have hlt := (maximumUpperBreak_lt_iff_fixed_eq_top T K ρ hne (by linarith)).mpr
        (hhigh _ hb)
      have hle := le_maximumUpperBreak T K ρ hne hr
      linarith
    have hsum : ∑ r ∈ upperBreakSupport T K ρ, r * (upperBreakMultiplicities T K ρ r : ℝ) =
        ∑ r ∈ upperBreakSupport T K ρ, μ * (upperBreakMultiplicities T K ρ r : ℝ) :=
      Finset.sum_congr rfl (fun r hr => by rw [heq r hr])
    rw [hsum, ← Finset.mul_sum, ← Nat.cast_sum, sum_upperBreakSupport T K ρ]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0 : Module.finrank ℂ V = 0 := by
      by_contra h
      have := (upperBreakSupport_nonempty_iff T K ρ).mpr (Nat.pos_of_ne_zero h)
      rw [hne] at this
      exact Finset.not_nonempty_empty this
    rw [hne, h0]
    simp

/-- The single-break formula at a finite Galois level `L` of the separable closure. -/
theorem inertiaSwanConductor_eq_of_single_break_finiteGalois
    (L : FiniteGaloisIntermediateField K Ω)
    {V : Type uV} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (inertia (SepClosed.finiteTopologicalData K Ω L) K) V) {μ : ℝ}
    (hμ : 0 < μ)
    (hlow : ∀ u : ℝ, 0 < u → u ≤ μ →
      inertiaUpperFixedVectors (SepClosed.finiteTopologicalData K Ω L) K ρ u = ⊥)
    (hhigh : ∀ u : ℝ, μ < u →
      inertiaUpperFixedVectors (SepClosed.finiteTopologicalData K Ω L) K ρ u = ⊤) :
    (inertiaSwanConductor (SepClosed.finiteTopologicalData K Ω L) K ρ : ℝ) =
      μ * Module.finrank ℂ V :=
  inertiaSwanConductor_eq_of_single_break K (SepClosed.finiteTopologicalData K Ω L) ρ
    (finiteUpperBreakWeightedSwan K Ω L V ρ) hμ hlow hhigh


end Local

end Langlands.Henniart.Laumon
