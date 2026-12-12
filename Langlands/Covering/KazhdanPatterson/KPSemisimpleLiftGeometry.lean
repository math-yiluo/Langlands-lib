import Langlands.Covering.KazhdanPatterson.CrossBlockCommutator
import Langlands.Covering.KazhdanPatterson.LocalSplitTopology
import Langlands.Covering.KazhdanPatterson.MetaplecticStarMap
import Langlands.HarmonicAnalysis.UnitConjugation.InvariantExponentialDomain
import Langlands.HarmonicAnalysis.UnitConjugation.PairingHaar

/-! # Power lifts and centralizers in a locally split central extension -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Function Set Filter _root_.Topology
open NormalizedTwoCocycle.Extension (projection projection_surjective sectionMap inl inl_injective)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

variable {G A : Type*} [Group G] [CommGroup A] (σ : CentralTwoCocycle G A)

@[simp]
theorem projection_kpNthPowerLift (n : ℕ) (g : G) :
    projection σ (kpNthPowerLift σ n g) = g ^ n := by
  rw [kpNthPowerLift, map_pow]
  rfl

/-- Conjugation of the power of any lift uses only the conjugation of the base point. -/
theorem kpNthPowerLift_conj {n : ℕ} (hA : ∀ a : A, a ^ n = 1)
    (y : σ.Extension) (g : G) :
    kpNthPowerLift σ n (projection σ y * g * (projection σ y)⁻¹) =
      y * kpNthPowerLift σ n g * y⁻¹ := by
  let x := sectionMap σ g
  have hx : projection σ x = g := rfl
  rw [← hx, ← map_inv, ← map_mul, ← map_mul, ← pow_eq_kpNthPowerLift σ hA,
    ← pow_eq_kpNthPowerLift σ hA x]
  exact (map_pow (MulAut.conj y) x n).symm

section Topology

variable [TopologicalSpace G] [IsTopologicalGroup G] (D : LocalSplitData (projection σ))

/-- Independence of the choice of lift and the quotient-map property make the power lift
continuous in the topology of a local splitting. -/
theorem continuous_kpNthPowerLift {n : ℕ} (hA : ∀ a : A, a ^ n = 1) :
    @Continuous G σ.Extension _ D.topology (kpNthPowerLift σ n) := by
  let := D.topology
  have := D.isTopologicalGroup
  have hq := D.isOpenMap_projection.isQuotientMap D.continuous_projection (projection_surjective σ)
  apply hq.continuous_iff.mpr
  have hf : kpNthPowerLift σ n ∘ projection σ = fun x : σ.Extension => x ^ n :=
    funext fun x => (pow_eq_kpNthPowerLift σ hA x).symm
  rw [hf]
  exact continuous_id.pow n

end Topology

section Exponential

open HarmonicAnalysis.UnitConjugation

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [hChar : CharZero F]

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : CompleteSpace F := LocalGalois.localNormedField_complete F
private local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F

variable {R : Type*} [NormedRing R] [hAlg : NormedAlgebra F R]
  [CompleteSpace R] [hFin : FiniteDimensional F R]
  (τ : CentralTwoCocycle Rˣ A) (D : LocalSplitData (projection τ))

/-- Exponential coordinates on the cover, equivariant under all conjugations on their
invariant open domain. -/
structure CoverExponentialChart where
  domain : Set R
  isOpen_domain : IsOpen domain
  zero_mem : (0 : R) ∈ domain
  conj_mem_iff (u : Rˣ) (x : R) : conjugationHomeomorph u x ∈ domain ↔ x ∈ domain
  lift : domain → τ.Extension
  isOpenEmbedding_lift : @IsOpenEmbedding domain τ.Extension _ D.topology lift
  projects (x : domain) : (projection τ (lift x) : R) = NormedSpace.exp x.val
  lift_zero : lift ⟨0, zero_mem⟩ = 1
  lift_conj (y : τ.Extension) (x : domain) :
    lift ⟨conjugationHomeomorph (projection τ y) x.val,
      (conj_mem_iff (projection τ y) x.val).mpr x.property⟩ = y * lift x * y⁻¹

private def conjugationAlgEquiv (u : Rˣ) : R ≃ₐ[F] R :=
  { conjugationLinearEquiv F u with
    map_mul' := fun _ _ => by simp [mul_assoc]
    commutes' := fun a => by
      change (u : R) * algebraMap F R a * ((u⁻¹ : Rˣ) : R) = algebraMap F R a
      rw [← Algebra.commutes a (u : R), mul_assoc, Units.mul_inv, mul_one] }

omit [CompleteSpace R] in
include hAlg hFin in
private theorem exp_conj (u : Rˣ) (x : R) :
    NormedSpace.exp (conjugationHomeomorph u x) =
      conjugationHomeomorph u (NormedSpace.exp x) := by
  have h := congrArg (· + (1 : R)) (map_exp_sub_one (conjugationAlgEquiv (F := F) u) x)
  change NormedSpace.exp (conjugationAlgEquiv (F := F) u x) =
    conjugationAlgEquiv (F := F) u (NormedSpace.exp x)
  simpa only [map_sub, map_one, sub_add_cancel] using h.symm

omit [CompleteSpace R] hFin hChar in
private theorem conj_smul (u : Rˣ) (a : F) (x : R) :
    conjugationHomeomorph u (a • x) = a • conjugationHomeomorph u x :=
  (conjugationLinearEquiv F u).map_smul a x

/-- The \(n\)-th power of a lift of \(\exp(X/n)\) gives equivariant exponential
coordinates on a neighbourhood of zero. -/
theorem exists_coverExponentialChart {n : ℕ} (hn : (n : F) ≠ 0)
    (hA : ∀ a : A, a ^ n = 1) : Nonempty (CoverExponentialChart τ D) := by
  let := D.topology
  have := D.isTopologicalGroup
  obtain ⟨C, hC, hC0, hCconj, hCexp⟩ := invariantExponentialDomain F R
  have hExp : IsOpenEmbedding (fun x : C => NormedSpace.exp (x : R)) := by
    convert (Homeomorph.addRight (1 : R)).isOpenEmbedding.comp hCexp using 1
    ext x
    exact (sub_add_cancel _ _).symm
  let B : Set R := Subtype.val ''
    ((fun x : C => NormedSpace.exp (x : R)) ⁻¹' range (Units.val : Rˣ → R)) ∩
    Metric.eball 0 (NormedSpace.expSeries F R).radius
  have hB : IsOpen B := (hC.2.isOpenMap_subtype_val _ (Units.isOpenEmbedding_val.isOpen_range.preimage
    hExp.continuous)).inter Metric.isOpen_eball
  have hB0 : (0 : R) ∈ B := by
    refine ⟨⟨⟨0, hC0⟩, ⟨1, (NormedSpace.exp_zero (𝔸 := R)).symm⟩, rfl⟩, ?_⟩
    exact Metric.mem_eball_self (exponentialPositiveRadius F R)
  let S := conjugationSaturation B
  have hSo : IsOpen S := isOpen_iUnion fun u => (conjugationHomeomorph u).isOpenMap _ hB
  have hSC : S ⊆ C := by
    intro x hx
    obtain ⟨u, z, hz, rfl⟩ := mem_conjugationSaturation_iff.mp hx
    obtain ⟨c, _, rfl⟩ := hz.1
    exact (hCconj u c.val).mpr c.property
  have hSconj (u : Rˣ) (x : R) : conjugationHomeomorph u x ∈ S ↔ x ∈ S := by
    have hmem (v : Rˣ) {y : R} (hy : y ∈ S) : conjugationHomeomorph v y ∈ S := by
      obtain ⟨a, z, hz, rfl⟩ := mem_conjugationSaturation_iff.mp hy
      exact mem_conjugationSaturation_iff.mpr ⟨v * a, z, hz, conjugationHomeomorph_mul v a z⟩
    refine ⟨fun h => ?_, hmem u⟩
    have h' := hmem u⁻¹ h
    rwa [← conjugationHomeomorph_mul, inv_mul_cancel, conjugationHomeomorph_one] at h'
  have hRoot (x : R) (hx : x ∈ S) : IsUnit (NormedSpace.exp x) := by
    obtain ⟨u, z, hz, rfl⟩ := mem_conjugationSaturation_iff.mp hx
    obtain ⟨c, ⟨v, hv⟩, rfl⟩ := hz.1
    refine ⟨u * v * u⁻¹, ?_⟩
    change (v : R) = NormedSpace.exp c.val at hv
    change (u : R) * (v : R) * ((u⁻¹ : Rˣ) : R) =
      NormedSpace.exp (conjugationHomeomorph u c.val)
    rw [exp_conj (F := F), ← hv, conjugationHomeomorph_apply]
  have hPower (x : R) (hx : x ∈ S) :
      NormedSpace.exp (n • x) = NormedSpace.exp x ^ n := by
    obtain ⟨u, z, hz, rfl⟩ := mem_conjugationSaturation_iff.mp hx
    change NormedSpace.exp (n • conjugationHomeomorph u z) =
      NormedSpace.exp (conjugationHomeomorph u z) ^ n
    rw [← show conjugationHomeomorph u (n • z) = n • conjugationHomeomorph u z from
      map_nsmul (conjugationLinearEquiv F u) _ _,
      exp_conj (F := F), exp_conj (F := F), exp_nat_smul_of_mem_eball hz.2]
    exact map_pow (conjugationAlgEquiv (F := F) u) _ n
  let scale := fun x : R => (n : F)⁻¹ • x
  let W := C ∩ scale ⁻¹' S
  have hWo : IsOpen W := hC.2.inter (hSo.preimage (continuous_id.const_smul _))
  have hW0 : (0 : R) ∈ W := ⟨hC0, by
    simpa only [scale, mem_preimage, smul_zero] using subset_conjugationSaturation B hB0⟩
  have hWconj (u : Rˣ) (x : R) : conjugationHomeomorph u x ∈ W ↔ x ∈ W := by
    change (_ ∈ C ∧ (n : F)⁻¹ • conjugationHomeomorph u x ∈ S) ↔ _
    rw [hCconj, ← conj_smul, hSconj]
    rfl
  let root (x : W) : Rˣ := (hRoot (scale x.val) x.property.2).unit
  have hroot (x : W) : (root x : R) = NormedSpace.exp (scale x.val) := IsUnit.unit_spec _
  let lift (x : W) := kpNthPowerLift τ n (root x)
  have hproj (x : W) : (projection τ (lift x) : R) = NormedSpace.exp x.val := by
    rw [show projection τ (lift x) = root x ^ n from projection_kpNthPowerLift τ n _,
      Units.val_pow_eq_pow_val, hroot, ← hPower _ x.property.2,
      ← Nat.cast_smul_eq_nsmul F, smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hcont : Continuous lift := by
    apply (continuous_kpNthPowerLift τ D hA).comp
    apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
    simp only [Function.comp_def, hroot]
    let c : W → C := fun x => ⟨scale x.val, hSC x.property.2⟩
    exact hExp.continuous.comp (((continuous_id.const_smul _).comp
      continuous_subtype_val).subtype_mk (fun x => (c x).property))
  have hprojEmb : IsOpenEmbedding (projection τ ∘ lift) := by
    apply Units.isOpenEmbedding_val.isLocalHomeomorph.isOpenEmbedding_of_comp _
      (D.continuous_projection.comp hcont)
    have hEq : (Units.val : Rˣ → R) ∘ (projection τ ∘ lift) =
        (fun x : C => NormedSpace.exp (x : R)) ∘ inclusion (show W ⊆ C from inter_subset_left) :=
      funext hproj
    rw [hEq]
    exact hExp.comp (IsOpenEmbedding.inclusion _ (hWo.preimage continuous_subtype_val))
  refine ⟨⟨W, hWo, hW0, hWconj, lift, ?_, hproj, ?_, ?_⟩⟩
  · exact D.isLocalHomeomorph_projection.isOpenEmbedding_of_comp hprojEmb hcont
  · have h : root ⟨0, hW0⟩ = 1 := by
      apply Units.ext
      rw [hroot, show scale (0 : R) = 0 by simp [scale], NormedSpace.exp_zero]
      rfl
    change kpNthPowerLift τ n (root ⟨0, hW0⟩) = 1
    rw [h, ← map_one (projection τ), ← pow_eq_kpNthPowerLift τ hA, one_pow]
  · intro y x
    let u := projection τ y
    let z : W := ⟨conjugationHomeomorph u x.val, (hWconj u x.val).mpr x.property⟩
    have heq : root z = u * root x * u⁻¹ := by
      apply Units.ext
      rw [hroot, Units.val_mul, Units.val_mul, hroot]
      change NormedSpace.exp ((n : F)⁻¹ • conjugationHomeomorph u x.val) =
        (u : R) * NormedSpace.exp (scale x.val) * ((u⁻¹ : Rˣ) : R)
      rw [← conj_smul, exp_conj (F := F), conjugationHomeomorph_apply]
    change kpNthPowerLift τ n (root z) = _
    rw [heq]
    exact kpNthPowerLift_conj τ hA y (root x)

end Exponential

local notation "C" y => Subgroup.centralizer ({projection σ y} : Set G)

/-- A lift commutes with `y` precisely when its image lies in the kernel of the
commutator character on the centralizer of the image of `y`. -/
theorem centralizerCommutatorCharacter_eq_one_iff (y x : σ.Extension)
    (hx : projection σ x ∈ C y) :
    σ.centralizerCommutatorCharacter (projection σ y) ⟨projection σ x, hx⟩ = 1 ↔
      Commute y x := by
  have hc : Commute (projection σ y) (projection σ x) :=
    (Subgroup.mem_centralizer_singleton_iff.mp hx).symm
  change _ = 1 ↔ y * x = x * y
  rw [← (inl_injective σ).eq_iff, map_one, ← commutatorElement_eq_one_iff_mul_comm]
  rw [σ.commutator_of_commute y x hc]
  rfl

/-- The kernel of the commutator character is exactly the image of the lifted centralizer. -/
theorem centralizerCommutatorCharacter_ker_eq_map_centralizer (y : σ.Extension) :
    (σ.centralizerCommutatorCharacter (projection σ y)).ker =
      ((Subgroup.centralizer ({y} : Set σ.Extension)).map (projection σ)).subgroupOf (C y) := by
  ext u
  have hbase (x : σ.Extension) (hx : projection σ x = u.val) :
      σ.centralizerCommutatorCharacter (projection σ y) u = 1 ↔ Commute y x := by
    have hxC : projection σ x ∈ C y := hx ▸ u.property
    rw [← show (⟨projection σ x, hxC⟩ : C y) = u from Subtype.ext hx]
    exact centralizerCommutatorCharacter_eq_one_iff σ y x hxC
  constructor
  · intro hu
    obtain ⟨x, hx⟩ := projection_surjective σ u.val
    exact ⟨x, Subgroup.mem_centralizer_singleton_iff.mpr
      ((hbase x hx).mp (MonoidHom.mem_ker.mp hu)).symm, hx⟩
  · rintro ⟨x, hx, hxu⟩
    exact MonoidHom.mem_ker.mpr
      ((hbase x hxu).mpr (Subgroup.mem_centralizer_singleton_iff.mp hx).symm)

/-- The lifted centralizer projects onto an open subgroup of the base centralizer. -/
theorem isOpen_centralizerCommutatorCharacter_ker [TopologicalSpace G] [IsTopologicalGroup G]
    (D : LocalSplitData (projection σ)) (y : σ.Extension) :
    IsOpen ((σ.centralizerCommutatorCharacter (projection σ y)).ker : Set (C y)) := by
  let := D.topology
  have := D.isTopologicalGroup
  let U : Set σ.Extension := range D.lift
  let B : Set σ.Extension := U ∩ (fun x => y * x * y⁻¹) ⁻¹' U
  have hU : IsOpen U := D.isOpenEmbedding_lift.isOpen_range
  have hB : IsOpen B := hU.inter (hU.preimage ((continuous_const.mul continuous_id).mul
    continuous_const))
  have h1U : (1 : σ.Extension) ∈ U := ⟨1, map_one D.lift⟩
  have h1B : (1 : σ.Extension) ∈ B := ⟨h1U, by simpa using h1U⟩
  have hW : IsOpen ((Subtype.val : (C y) → G) ⁻¹' (projection σ '' B)) :=
    (D.isOpenMap_projection _ hB).preimage continuous_subtype_val
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  refine mem_of_superset (hW.mem_nhds ⟨1, h1B, map_one (projection σ)⟩) ?_
  rintro u ⟨x, ⟨⟨v, rfl⟩, ⟨w, hw⟩⟩, hxu⟩
  have hc : projection σ y * projection σ (D.lift v) =
      projection σ (D.lift v) * projection σ y := by
    rw [hxu]
    exact (Subgroup.mem_centralizer_singleton_iff.mp u.property).symm
  have hproj : projection σ (D.lift w) = projection σ (D.lift v) := by
    rw [hw, map_mul, map_mul, map_inv, hc, mul_inv_cancel_right]
  have hwv : w = v := Subtype.ext (by simpa only [D.projects] using hproj)
  have hconj : y * D.lift v * y⁻¹ = D.lift v := by
    simpa only [hwv] using hw.symm
  rw [centralizerCommutatorCharacter_ker_eq_map_centralizer]
  refine ⟨D.lift v, Subgroup.mem_centralizer_singleton_iff.mpr ?_, hxu⟩
  have h := congrArg (· * y) hconj
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using h.symm

end Langlands.KazhdanPatterson
