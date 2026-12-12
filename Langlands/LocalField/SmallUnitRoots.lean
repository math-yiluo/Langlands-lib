import Langlands.GaloisCohomology.Local.Arithmetic.Powers
import Langlands.LocalField.FiniteExtension
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # Small roots and small coboundaries in unit groups of local fields

For a nonzero `d`, the `d`-th power map on the unit group of a characteristic-zero
nonarchimedean local field, and more generally of a finite reduced algebra over such a field,
has finite kernel and is open. Consequently, near the identity every unit has a `d`-th root in
any prescribed neighbourhood of the identity, and the identity is the only nearby `d`-th root of
unity. In a commutative topological group with this property, every element `s` near the
identity whose norm `∏_{i<d} τ^i(s)` along a continuous endomorphism `τ` is trivial is a
coboundary `τ(c) c⁻¹` with `c` near the identity. See the paired Markdown. -/

noncomputable section

set_option autoImplicit false

open Topology Filter
open Langlands.GaloisCohomology.Local

namespace Langlands.LocalField

/-- The `d`-th power map of a commutative topological group has finite kernel and is open. -/
def PowerMapProperties (d : ℕ) (A : Type*) [CommGroup A] [TopologicalSpace A] : Prop :=
  Finite {a : A // a ^ d = 1} ∧ IsOpenMap (fun a : A => a ^ d)

namespace PowerMapProperties

/-- The power map properties transfer along topological group isomorphisms. -/
theorem of_equiv {A B : Type*} [CommGroup A] [CommGroup B] [TopologicalSpace A]
    [TopologicalSpace B] {d : ℕ} (e : A ≃ₜ* B) (hB : PowerMapProperties d B) :
    PowerMapProperties d A := by
  let := hB.1
  refine ⟨?_, ?_⟩
  · refine Finite.of_injective (fun a : {a : A // a ^ d = 1} =>
      (⟨e a.val, by rw [← map_pow, a.property, map_one]⟩ : {b : B // b ^ d = 1})) ?_
    exact fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))
  · have heq : (fun a : A => a ^ d) = e.symm ∘ (fun b : B => b ^ d) ∘ e := by
      funext a
      simp
    rw [heq]
    exact e.symm.toHomeomorph.isOpenMap.comp (hB.2.comp e.toHomeomorph.isOpenMap)

/-- The power map properties hold for finite products. -/
theorem pi {ι : Type*} [Finite ι] {A : ι → Type*} [∀ i, CommGroup (A i)]
    [∀ i, TopologicalSpace (A i)] {d : ℕ} (h : ∀ i, PowerMapProperties d (A i)) :
    PowerMapProperties d (∀ i, A i) := by
  let _ (i : ι) := (h i).1
  refine ⟨?_, ?_⟩
  · let code (a : {a : (∀ i, A i) // a ^ d = 1}) : ∀ i, {x : A i // x ^ d = 1} :=
      fun i => ⟨a.val i, congrFun a.property i⟩
    refine Finite.of_injective code fun a b hab => Subtype.ext (funext fun i => ?_)
    exact congrArg Subtype.val (congrFun hab i)
  · exact IsOpenMap.piMap (f := fun i (a : A i) => a ^ d) (fun i => (h i).2)
      (by simp [Filter.cofinite_eq_bot])

end PowerMapProperties

/-- In the units of a characteristic-zero nonarchimedean local field, the `d`-th power map
has finite kernel and is open, for `d ≠ 0`. -/
theorem powerMapProperties_units_field (K : Type*) [Field K] [CharZero K]
    [TopologicalSpace K] [ValuativeRel K] [IsNonarchimedeanLocalField K] {d : ℕ} (hd : d ≠ 0) :
    PowerMapProperties d Kˣ := by
  let : NontriviallyNormedField K := LocalGalois.localNormedField K
  have hd' : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd
  refine ⟨?_, ?_⟩
  · let : NeZero d := ⟨hd⟩
    exact Finite.of_injective (fun a : {a : Kˣ // a ^ d = 1} =>
      (⟨a.val, (mem_rootsOfUnity d a.val).mpr a.property⟩ : rootsOfUnity d K))
      (fun a b h => Subtype.ext (congrArg Subtype.val h))
  · let p : Kˣ →* Kˣ := powMonoidHom d
    let f : Kˣ →* p.range := p.codRestrict p.range fun x => ⟨x, rfl⟩
    have hopen : IsOpen (p.range : Set Kˣ) := isOpen_range_powMonoidHom hd'
    let : LocallyCompactSpace p.range := hopen.locallyCompactSpace
    let : ProperSpace K := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
    let : SigmaCompactSpace Kᵐᵒᵖ :=
      MulOpposite.opHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
    let : SigmaCompactSpace Kˣ := Units.isClosedEmbedding_embedProduct.sigmaCompactSpace
    have hsurj : Function.Surjective f :=
      fun y => y.property.imp fun _ hy => Subtype.ext hy
    have hcont : Continuous f := (continuous_pow d).subtype_mk _
    exact hopen.isOpenEmbedding_subtypeVal.isOpenMap.comp
      (f.isOpenMap_of_sigmaCompact hsurj hcont)

/-- In the units of a finite reduced algebra over a characteristic-zero nonarchimedean local
field, with its module topology, the `d`-th power map has finite kernel and is open, for
`d ≠ 0`. -/
theorem powerMapProperties_units_finiteAlgebra
    (F A : Type*) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [CommRing A] [Algebra F A] [Module.Finite F A] [IsReduced A]
    [TopologicalSpace A] [IsModuleTopology F A] {d : ℕ} (hd : d ≠ 0) :
    PowerMapProperties d Aˣ := by
  let : IsArtinianRing A := IsArtinianRing.of_finite F A
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  let K (I : MaximalSpectrum A) := A ⧸ I.asIdeal
  let _ (I : MaximalSpectrum A) : Field (K I) := Ideal.Quotient.field I.asIdeal
  let _ (I : MaximalSpectrum A) : CharZero (K I) :=
    charZero_of_injective_algebraMap (algebraMap F (K I)).injective
  let _ (I : MaximalSpectrum A) : Module.Finite F (K I) :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom F A (K I)).toLinearMap
      Ideal.Quotient.mk_surjective
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let _ (I : MaximalSpectrum A) : NontriviallyNormedField (K I) :=
    LocalField.FiniteExtension.normedField F (K I)
  let _ (I : MaximalSpectrum A) : TopologicalSpace (K I) :=
    (LocalField.FiniteExtension.normedField F (K I)).toUniformSpace.toTopologicalSpace
  let _ (I : MaximalSpectrum A) : NormedAlgebra F (K I) :=
    LocalField.FiniteExtension.normedAlgebra F (K I)
  let _ (I : MaximalSpectrum A) : IsModuleTopology F (K I) :=
    isModuleTopologyOfFiniteDimensional
  let e : A ≃ₐ[F] (∀ I, K I) := (IsArtinianRing.equivPi A).restrictScalars F
  let eTop : A ≃ₜ* (∀ I, K I) :=
    { e.toRingEquiv.toMulEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearEquiv.toLinearMap
      continuous_invFun :=
        IsModuleTopology.continuous_of_linearMap e.symm.toLinearEquiv.toLinearMap }
  apply PowerMapProperties.of_equiv
    ((Units.mapContinuousMulEquiv eTop).trans ContinuousMulEquiv.piUnits)
  apply PowerMapProperties.pi
  intro I
  let : ValuativeRel (K I) := LocalField.FiniteExtension.valuativeRel F (K I)
  let : IsNonarchimedeanLocalField (K I) := LocalField.FiniteExtension.isLocalField F (K I)
  exact powerMapProperties_units_field (K I) hd

/-- Near the identity, every element has a `d`-th root in any prescribed neighbourhood of the
identity, and the identity is the only nearby `d`-th root of unity. -/
def HasSmallRoots (d : ℕ) (A : Type*) [CommGroup A] [TopologicalSpace A] : Prop :=
  (∀ᶠ a : A in 𝓝 1, a ^ d = 1 → a = 1) ∧ ∀ U ∈ 𝓝 (1 : A), (fun a : A => a ^ d) '' U ∈ 𝓝 1

/-- Finite kernel and openness of the power map give small roots in a `T₁` group. -/
theorem PowerMapProperties.hasSmallRoots {A : Type*} [CommGroup A] [TopologicalSpace A]
    [T1Space A] {d : ℕ} (h : PowerMapProperties d A) : HasSmallRoots d A := by
  refine ⟨?_, fun U hU => ?_⟩
  · have hE : Set.Finite ({a : A | a ^ d = 1} \ {1}) :=
      (Set.finite_coe_iff.mp h.1).subset Set.sdiff_subset
    filter_upwards [hE.isClosed.isOpen_compl.mem_nhds (by simp)] with a ha had
    by_contra hne
    exact ha ⟨had, hne⟩
  · simpa only [one_pow] using h.2.nhds_le 1 (image_mem_map hU)

section Coboundary

variable {A : Type*} [CommGroup A]

/-- With `P_i = ∏_{j<i} τ^j(t)`, the product `C = ∏_{i<d} P_i` satisfies
`τ(C) = C · N(t) · t⁻ᵈ`, where `N(t) = ∏_{i<d} τ^i(t)`. -/
theorem map_prod_partialNorms (τ : A →* A) (t : A) (d : ℕ) :
    τ (∏ i ∈ Finset.range d, ∏ j ∈ Finset.range i, τ^[j] t) =
      (∏ i ∈ Finset.range d, ∏ j ∈ Finset.range i, τ^[j] t) *
        (∏ i ∈ Finset.range d, τ^[i] t) * (t ^ d)⁻¹ := by
  have hP (i : ℕ) :
      τ (∏ j ∈ Finset.range i, τ^[j] t) * t = ∏ j ∈ Finset.range (i + 1), τ^[j] t := by
    rw [map_prod, Finset.prod_range_succ', Function.iterate_zero_apply]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Function.iterate_succ_apply']
  induction d with
  | zero => simp
  | succ d ih =>
    have h := hP d
    rw [Finset.prod_range_succ] at h
    rw [Finset.prod_range_succ, map_mul, ih, eq_mul_inv_of_mul_eq h,
      Finset.prod_range_succ (fun i => τ^[i] t), pow_succ]
    simp only [mul_inv, mul_assoc, mul_comm, mul_left_comm]

/-- In a commutative topological group with small `d`-th roots, every element near the
identity whose norm along a continuous endomorphism `τ` is trivial is a coboundary
`τ(c) c⁻¹` with `c` in any prescribed neighbourhood of the identity. -/
theorem HasSmallRoots.eventually_exists_coboundary [TopologicalSpace A] [IsTopologicalGroup A]
    {d : ℕ} (h : HasSmallRoots d A) (τ : A →* A) (hτ : Continuous τ) {U : Set A}
    (hU : U ∈ 𝓝 1) :
    ∀ᶠ s : A in 𝓝 1, ∏ i ∈ Finset.range d, τ^[i] s = 1 → ∃ c ∈ U, τ c * c⁻¹ = s := by
  let N (t : A) : A := ∏ i ∈ Finset.range d, τ^[i] t
  let C (t : A) : A := (∏ i ∈ Finset.range d, ∏ j ∈ Finset.range i, τ^[j] t)⁻¹
  have hiter (i : ℕ) : Continuous (τ^[i]) := hτ.iterate i
  have hN : Continuous N := continuous_finsetProd _ fun i _ => hiter i
  have hC : Continuous C :=
    (continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => hiter j).inv
  have hN1 : N 1 = 1 := by simp [N, iterate_map_one]
  have hC1 : C 1 = 1 := by simp [C, iterate_map_one]
  have hW : N ⁻¹' {a | a ^ d = 1 → a = 1} ∩ C ⁻¹' U ∈ 𝓝 (1 : A) :=
    inter_mem (hN.continuousAt.preimage_mem_nhds (by rw [hN1]; exact h.1))
      (hC.continuousAt.preimage_mem_nhds (by rw [hC1]; exact hU))
  filter_upwards [h.2 _ hW] with s hs hNs
  obtain ⟨t, ⟨htN, htC⟩, rfl⟩ := hs
  have hpow : N (t ^ d) = N t ^ d := by
    simp only [N, iterate_map_pow, Finset.prod_pow]
  have hNt : N t = 1 := htN (by rw [← hpow]; exact hNs)
  refine ⟨C t, htC, ?_⟩
  have hmap := map_prod_partialNorms τ t d
  change (∏ i ∈ Finset.range d, τ^[i] t) = 1 at hNt
  rw [hNt, mul_one] at hmap
  rw [mul_inv_eq_iff_eq_mul]
  simp only [C, map_inv, hmap, mul_inv_rev, inv_inv]

end Coboundary

end Langlands.LocalField
