import Langlands.BruhatTits.Cartan.RamifiedQuadraticTransversalStatement
import Langlands.LocalField.FiniteExtensionModuleTopology
import Langlands.LocalField.FiniteGaloisExtensionValuation
import Langlands.Representation.Plancherel.TorusNormKernelCompactnessProof
import Langlands.Representation.Plancherel.RenardDominantValuation
import Langlands.Representation.Plancherel.FullLatticeRepresentativeProof

/-! # The two residue classes of a quadratic centralizer -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Geometry.Building Langlands.LocalField
open Langlands.AlgebraicGeometry.PointTopology Langlands.Plancherel
open Langlands.Plancherel.RenardCartan
open scoped CategoryTheory.MonObj Pointwise

namespace Langlands.BruhatTits.Cartan

namespace QuadraticCentralizer

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {E : Type v} [Field E] [Algebra F E]

section Compactness

variable [FiniteDimensional F E] [IsAffineHom G.X.hom]

/-- The order of the norm has compact kernel for the spectral topology, including
in the inseparable case. -/
theorem isCompact_ker_normOrderUnits (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (E : Type v) [Field E] [Algebra F E] [FiniteDimensional F E] :
    letI := FiniteExtension.normedField F E
    IsCompact ((normOrderUnits F E).ker : Set Eˣ) := by
  let := LocalGalois.localNormedField F
  let := FiniteExtension.normedField F E
  let : IsModuleTopology F E := ⟨FiniteExtension.spectralTopology_eq_moduleTopology F E⟩
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have hker : ((normOrderUnits F E).ker : Set Eˣ) =
      {a : Eˣ | ‖Algebra.norm F (a : E)‖ = 1} := by
    ext a
    change Units.map (Algebra.norm F) a ∈ (fieldOrderUnits F).ker ↔ _
    rw [fieldOrderUnits_ker, Valuation.mem_unitGroup_iff F (ValuativeRel.valuation F)]
    exact (TorusNormKernel.localNorm_eq_one_iff F _).symm
  rw [hker]
  exact TorusNormKernel.isCompact_units_algebraNorm_eq_one

/-- The integer order of the norm determines every rational character valuation. -/
theorem valuation_eq_of_normOrder_eq
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
    (C : CentralizerDatum i) (e : Eˣ ≃* rationalPoints C.Z)
    (he : ContinuousCentralizerParametrization C e) {a b : Eˣ}
    (hab : normOrderUnits F E a = normOrderUnits F E b) :
    rationalCharacterValuation C.Z (e a) = rationalCharacterValuation C.Z (e b) := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : IsClosedImmersion C.j.hom.hom.left := C.isClosedSubgroup
  let : IsAffine C.Z.X.left := isAffine_of_isAffineHom C.j.hom.hom.left
  let : TopologicalSpace (rationalPoints C.Z) := rationalPointTopology F C.Z.X
  let := FiniteExtension.normedField F E
  let K := (normOrderUnits F E).ker.map e.toMonoidHom
  have hK : IsCompact (K : Set (rationalPoints C.Z)) :=
    (isCompact_ker_normOrderUnits F E).image (show Continuous e from he)
  have hmem : e (a / b) ∈ K :=
    ⟨a / b, MonoidHom.mem_ker.mpr (by rw [map_div, div_eq_one, hab]), rfl⟩
  have h := compactSubgroup_le_rationalCommonNormKernel C.Z K hK hmem
  rwa [← rationalCharacterValuation_ker, MonoidHom.mem_ker, map_div, map_div,
    div_eq_one] at h

end Compactness

local notation "S" => Gm (Spec (CommRingCat.of F))
local notation "π₀" => SplitTorusValuation.uniformizerUnit F

variable {i : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G} (C : CentralizerDatum i)

/-- The scalar inclusion on rational points in the chosen coordinates. -/
def scalar : Fˣ →* rationalPoints C.Z :=
  (rationalPoints.map C.s).comp
    (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of F)))).symm.toMonoidHom

theorem uniformizerSection_power (n : ℤ) :
    rationalPoints.map C.s (uniformizerSection S (Multiplicative.ofAdd (Gm.powerHom _ n))) =
      scalar C (π₀ ^ n) := by
  unfold scalar
  rw [MonoidHom.comp_apply, map_zpow]
  exact congrArg (rationalPoints.map C.s)
    (Gm.comp_zsmul_id ((Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of F)))).symm π₀) n)

theorem mem_C0_iff (z : rationalPoints C.Z) :
    z ∈ C0 S C.s ↔ ∃ n : ℤ, scalar C (π₀ ^ n) = z := by
  rw [mem_C0]
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨n, rfl⟩ := Gm.powerHom_surjective F c
    exact ⟨n, (uniformizerSection_power C n).symm⟩
  · rintro ⟨n, rfl⟩
    exact ⟨Gm.powerHom _ n, uniformizerSection_power C n⟩

variable (e : Eˣ ≃* rationalPoints C.Z)

/-- Transport the order of the field norm along the given parametrization. -/
def order : rationalPoints C.Z →* Multiplicative ℤ :=
  (normOrderUnits F E).comp e.symm.toMonoidHom

@[simp] theorem order_apply (a : Eˣ) : order C e (e a) = normOrderUnits F E a := by
  change normOrderUnits F E (e.symm (e a)) = _
  rw [e.symm_apply_apply]

variable [Algebra.IsQuadraticExtension F E] (hs : RespectsSplitScalars C.s e)

include hs in
theorem order_scalar (t : Fˣ) :
    (order C e (scalar C t)).toAdd = 2 * (fieldOrderUnits F t).toAdd := by
  have h : scalar C t = e (Units.map (algebraMap F E).toMonoidHom t) := (hs t).symm
  have hnorm : Units.map (Algebra.norm F) (Units.map (algebraMap F E).toMonoidHom t) =
      t ^ 2 := by
    apply Units.ext
    change Algebra.norm F (algebraMap F E (t : F)) = (t : F) ^ 2
    rw [Algebra.norm_algebraMap, Algebra.IsQuadraticExtension.finrank_eq_two]
  rw [h, order_apply, normOrderUnits, MonoidHom.comp_apply, hnorm, sq, map_mul,
    toAdd_mul, two_mul]

include hs in
theorem order_scalar_uniformizer (n : ℤ) :
    (order C e (scalar C (π₀ ^ n))).toAdd = 2 * n := by
  rw [order_scalar C e hs, map_zpow, toAdd_zpow,
    SplitTorusValuation.fieldOrderUnits_uniformizerUnit, smul_eq_mul, mul_one]

variable [IsAffineHom G.X.hom] (he : ContinuousCentralizerParametrization C e)

include he in
theorem valuation_eq_of_order_eq {z y : rationalPoints C.Z}
    (hz : (order C e z).toAdd = (order C e y).toAdd) :
    rationalCharacterValuation C.Z z = rationalCharacterValuation C.Z y := by
  obtain ⟨a, rfl⟩ := e.surjective z
  obtain ⟨b, rfl⟩ := e.surjective y
  rw [order_apply, order_apply] at hz
  exact valuation_eq_of_normOrder_eq C e he (Multiplicative.toAdd.injective hz)

local notation "α₂" => Gm.powerHom (Spec (CommRingCat.of F)) 2

private theorem pairing_two (F : Type u) [Field F] :
    latticePairing (Gm (Spec (CommRingCat.of F)))
      (Gm.powerHom (Spec (CommRingCat.of F)) 2) (𝟙 _) = 2 := by
  rw [latticePairing_apply, Category.id_comp, Gm.powerHom_apply, gmEndEquiv_zsmul_id]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem positive_eq
    (hr : relativeRoots i = {α₂, Gm.powerHom (Spec (CommRingCat.of F)) (-2)}) :
    positiveRelativeRoots i (𝟙 S) = {α₂} := by
  ext α
  change (α ∈ relativeRoots i ∧ 0 < latticePairing S α (𝟙 S)) ↔ α ∈ ({α₂} : Set _)
  rw [hr, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ha | rfl, h⟩
    · exact ha
    · rw [latticePairing_apply, Category.id_comp, Gm.powerHom_apply, gmEndEquiv_zsmul_id] at h
      omega
  · rintro rfl
    exact ⟨Or.inl rfl, by rw [pairing_two]; decide⟩

include hs he

/-- Evaluation of the square character on the real centralizer valuation
recovers the integer norm order. -/
theorem eval_two (z : rationalPoints C.Z) :
    RealTorusSpace.eval S α₂ (centralizerValuation C.s C.bijective z).toAdd =
      ((order C e z).toAdd : ℝ) := by
  let n := (order C e z).toAdd
  have hz : (order C e (z * z)).toAdd = (order C e (scalar C π₀ ^ n)).toAdd := by
    rw [← map_zpow, order_scalar_uniformizer C e hs, map_mul, toAdd_mul, two_mul]
  have hval := centralizerValuation_eq_of_characterValuation_eq C.s C.bijective
    (valuation_eq_of_order_eq C e he hz)
  have hu : (centralizerValuation C.s C.bijective (scalar C π₀)).toAdd =
      TensorProduct.tmul ℤ (1 : ℝ) (𝟙 S) := by
    have h := uniformizerSection_power C 1
    rw [Gm.powerHom_apply, one_smul, zpow_one] at h
    rw [← h, centralizerValuation_uniformizerSection]
  have h := congrArg (fun v => RealTorusSpace.eval S α₂ (Multiplicative.toAdd v)) hval
  rw [map_mul, toAdd_mul, map_add, map_zpow, toAdd_zpow, map_zsmul, hu,
    RealTorusSpace.eval_tmul, pairing_two, zsmul_eq_mul] at h
  change _ = (n : ℝ)
  norm_num only [one_mul, Int.cast_ofNat] at h
  linarith only [h]

/-- The integer coordinate and the actual character valuation have identical fibers. -/
theorem valuation_eq_iff (z y : rationalPoints C.Z) :
    rationalCharacterValuation C.Z z = rationalCharacterValuation C.Z y ↔
      (order C e z).toAdd = (order C e y).toAdd := by
  refine ⟨fun h => ?_, valuation_eq_of_order_eq C e he⟩
  have h' := centralizerValuation_eq_of_characterValuation_eq C.s C.bijective h
  have hr : ((order C e z).toAdd : ℝ) = ((order C e y).toAdd : ℝ) := by
    rw [← eval_two C e hs he, ← eval_two C e hs he, h']
  exact_mod_cast hr

/-- The split valuation image pulls back to the even coordinates. -/
theorem latticeResidue_eq_one_iff (z : rationalPoints C.Z) :
    latticeResidue C.s z = 1 ↔ ∃ n : ℤ, (order C e z).toAdd = 2 * n := by
  refine (QuotientGroup.eq_one_iff (N := splitValuationImage C.s)
    ((rationalCharacterValuation C.Z).rangeRestrict z)).trans ?_
  constructor
  · rintro ⟨t, ht⟩
    let a : Fˣ := Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of F))) t
    have ha : scalar C a = rationalPoints.map C.s t := by
      exact congrArg (rationalPoints.map C.s)
        ((Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of F)))).symm_apply_apply t)
    have hv : rationalCharacterValuation C.Z (scalar C a) = rationalCharacterValuation C.Z z := by
      rw [ha]
      exact congrArg Subtype.val ht
    exact ⟨(fieldOrderUnits F a).toAdd,
      ((valuation_eq_iff C e hs he _ _).mp hv).symm.trans (order_scalar C e hs a)⟩
  · rintro ⟨n, hn⟩
    refine ⟨(Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of F)))).symm (π₀ ^ n),
      Subtype.ext ?_⟩
    exact (valuation_eq_iff C e hs he (scalar C (π₀ ^ n)) z).mpr
      ((order_scalar_uniformizer C e hs n).trans hn.symm)

/-- The two points represent exactly the two parity classes. -/
theorem finiteTransversal (f : rationalPoints C.Z) (hf : (order C e f).toAdd = 1) :
    IsFiniteLatticeTransversal C.s {1, f} := by
  have hne : latticeResidue C.s f ≠ 1 := by
    rw [Ne, latticeResidue_eq_one_iff C e hs he, hf]
    omega
  refine ⟨(Set.finite_singleton f).insert 1, ?_, ?_⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    change latticeResidue C.s a = latticeResidue C.s b at hab
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact (hne (hab.symm.trans (map_one _))).elim
    · exact (hne (hab.trans (map_one _))).elim
    · rfl
  · intro q
    obtain ⟨z, rfl⟩ := latticeResidue_surjective C.s q
    by_cases h : ∃ n : ℤ, (order C e z).toAdd = 2 * n
    · refine ⟨⟨1, Set.mem_insert _ _⟩, ?_⟩
      exact (map_one _).trans ((latticeResidue_eq_one_iff C e hs he z).mpr h).symm
    · have h' : latticeResidue C.s (z / f) = 1 := by
        rw [latticeResidue_eq_one_iff C e hs he, map_div, toAdd_div, hf]
        have hn : (order C e z).toAdd ≠ 2 * ((order C e z).toAdd / 2) := fun ht => h ⟨_, ht⟩
        exact ⟨(order C e z).toAdd / 2, by omega⟩
      rw [map_div, div_eq_one] at h'
      exact ⟨⟨f, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩, h'.symm⟩

variable (hr : relativeRoots i = {Gm.powerHom (Spec (CommRingCat.of F)) 2,
  Gm.powerHom (Spec (CommRingCat.of F)) (-2)})
include hr

local notation "D" => dominantCentralizer i (𝟙 S) C.s C.bijective

/-- With the identity cocharacter, dominance is nonnegativity of the norm order. -/
theorem mem_dominant_iff (z : rationalPoints C.Z) :
    z ∈ D ↔ 0 ≤ (order C e z).toAdd := by
  change (∀ α ∈ positiveRelativeRoots i (𝟙 S),
    0 ≤ RealTorusSpace.eval S α (centralizerValuation C.s C.bijective z).toAdd) ↔ _
  rw [positive_eq hr, Set.forall_mem_singleton, eval_two C e hs he]
  norm_cast

/-- The subgroup cut by the chamber is the cyclic monoid of scalar uniformizer powers. -/
theorem inter_dominant_eq_range :
    (C0 S C.s : Set (rationalPoints C.Z)) ∩ D =
      Set.range (fun n : ℕ => e (Units.map (algebraMap F E).toMonoidHom (π₀ ^ n))) := by
  ext z
  rw [Set.mem_inter_iff, SetLike.mem_coe, mem_C0_iff, mem_dominant_iff C e hs he hr]
  constructor
  · rintro ⟨⟨n, rfl⟩, hn⟩
    rw [order_scalar_uniformizer C e hs] at hn
    refine ⟨n.toNat, ?_⟩
    dsimp only
    rw [hs _, ← zpow_natCast, Int.toNat_of_nonneg (show 0 ≤ n by omega)]
    rfl
  · rintro ⟨n, rfl⟩
    dsimp only
    rw [hs _, ← zpow_natCast]
    refine ⟨⟨n, rfl⟩, ?_⟩
    change 0 ≤ (order C e (scalar C (π₀ ^ (n : ℤ)))).toAdd
    rw [order_scalar_uniformizer C e hs]
    omega

/-- Multiplication by a representative of order zero or one preserves and reflects
dominance on the even lattice. -/
theorem chamberCompatible (f : rationalPoints C.Z) (hf : (order C e f).toAdd = 1) :
    IsChamberCompatibleTransversal C.s (positiveRelativeRoots i (𝟙 S)) D {1, f} := by
  have hrep (a : rationalPoints C.Z) (ha : a ∈ ({1, f} : Set _)) :
      (order C e a).toAdd = 0 ∨ (order C e a).toAdd = 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact Or.inl (by rw [map_one]; rfl)
    · exact Or.inr hf
  have hcut (c : rationalPoints C.Z) (hc : c ∈ C0 S C.s)
      (a : rationalPoints C.Z) (ha : a ∈ ({1, f} : Set _)) : c * a ∈ D ↔ c ∈ D := by
    obtain ⟨n, rfl⟩ := (mem_C0_iff C c).mp hc
    rw [mem_dominant_iff C e hs he hr, mem_dominant_iff C e hs he hr,
      map_mul, toAdd_mul, order_scalar_uniformizer C e hs]
    have := hrep a ha
    omega
  refine ⟨finiteTransversal C e hs he f hf, ?_, ?_⟩
  · intro a ha
    rw [mem_dominant_iff C e hs he hr]
    have := hrep a ha
    omega
  · rw [C0Plus_eq_inter_dominant C.s C.bijective i (𝟙 S)]
    ext z
    rw [mem_tildeC0Plus, mem_tildeC0, Set.mem_mul]
    constructor
    · rintro ⟨⟨c, hc, a, ha, rfl⟩, hz⟩
      exact ⟨c, ⟨hc, (hcut c hc a ha).mp hz⟩, a, ha, rfl⟩
    · rintro ⟨c, ⟨hc, hd⟩, a, ha, rfl⟩
      exact ⟨⟨c, hc, a, ha, rfl⟩, (hcut c hc a ha).mpr hd⟩

end QuadraticCentralizer

/-- A norm of order one gives the second Cartan representative in rank one. -/
theorem ramifiedQuadraticTransversal : RamifiedQuadraticTransversalStatement.{u,v} := by
  intro F _ _ _ _ G _ _ i _ hr C E _ _ _ e he hs w hw
  have hw' : (QuadraticCentralizer.order C e (e w)).toAdd = 1 := by
    rw [QuadraticCentralizer.order_apply]
    have h := fieldOrderUnits_ord F (Units.map (Algebra.norm F) w)
    rw [Units.coe_map, hw] at h
    exact WithTop.coe_injective h.symm
  exact ⟨QuadraticCentralizer.chamberCompatible C e hs he hr (e w) hw',
    QuadraticCentralizer.inter_dominant_eq_range C e hs he hr⟩

end Langlands.BruhatTits.Cartan
