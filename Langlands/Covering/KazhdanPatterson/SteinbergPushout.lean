import Langlands.Covering.KazhdanPatterson.CorootConjugation
import Langlands.Covering.KazhdanPatterson.TypeASteinberg

/-! # The central pushout in standard type A coordinates -/

namespace Langlands.CentralTwoCocycle

open NormalizedTwoCocycle.Extension (inl projection)
attribute [local instance] trivialCoefficientAction

variable {G A : Type*} [Group G] [CommGroup A] (σ : CentralTwoCocycle G A)

/-- The coefficient coordinate on the kernel of the projection. -/
def kernelCoefficient : (projection σ).ker →* A where
  toFun z := z.val.left
  map_one' := rfl
  map_mul' z t := by
    have hz : z.val.right = 1 := MonoidHom.mem_ker.mp z.property
    have ht : t.val.right = 1 := MonoidHom.mem_ker.mp t.property
    change z.val.left * t.val.left * σ (z.val.right, t.val.right) = _
    rw [hz, ht, NormalizedTwoCocycle.one_left, mul_one]

@[simp]
theorem inl_kernelCoefficient (z : (projection σ).ker) : inl σ (σ.kernelCoefficient z) = z := by
  apply NormalizedTwoCocycle.Extension.ext
  · rfl
  · exact (MonoidHom.mem_ker.mp z.property).symm

/-- The projection kernel of a central cocycle extension lies in its center. -/
theorem ker_projection_le_center : (projection σ).ker ≤ Subgroup.center σ.Extension := by
  intro z hz
  let zK : (projection σ).ker := ⟨z, hz⟩
  change zK.val ∈ Subgroup.center σ.Extension
  rw [← inl_kernelCoefficient σ zK]
  exact σ.inl_mem_center _

/-- An exponent of the coefficient group kills the projection kernel. -/
theorem ker_projection_pow (n : ℕ) (hA : ∀ a : A, a ^ n = 1)
    (z : σ.Extension) (hz : z ∈ (projection σ).ker) : z ^ n = 1 := by
  let zK : (projection σ).ker := ⟨z, hz⟩
  change zK.val ^ n = 1
  rw [← inl_kernelCoefficient σ zK, ← map_pow, hA, map_one]

end Langlands.CentralTwoCocycle

namespace Langlands.KazhdanPatterson

open Covering.BrylinskiDeligne
open GroupExtensionPushout (Section)
open Matrix (SpecialLinearGroup)
open NormalizedTwoCocycle.Extension (inl projection projection_surjective sectionMap)
open GeneralLinear.Iwasawa (diagonalUnits)

attribute [local instance] trivialCoefficientAction

universe u v

variable {r : ℕ} {F A : Type u} [Field F] [CommGroup A]

/-- The torus defect regarded as an element of the kernel of the Steinberg projection. -/
def typeASteinbergDefect (α : TypeARoot (r + 1)) (x y : Fˣ) : (typeASteinbergProjection r F).ker :=
  ⟨SteinbergGroup.torusDefect (typeASteinbergData r) α x y,
    typeASteinbergProjection_torusDefect α x y⟩

section LiftComparison

variable {W : Type v} [Group W] {p : W →* SpecialLinearGroup (Fin (r + 1)) F}
  (e : ℕ) (hp : Function.Surjective p) (he : (e : F) ≠ 0)
  (hc : p.ker ≤ Subgroup.center W) (hk : ∀ z ∈ p.ker, z ^ e = 1)
  (f : TypeASteinbergGroup r F →* W) (hf : p.comp f = typeASteinbergProjection r F)

local notation "M" => powerMonomialLiftData e hp he

include hc hk he hf in
private theorem typeASteinberg_map_root_eq_powerLift (α : TypeARoot (r + 1)) (t : F) :
    f (SteinbergGroup.rootGenerator (typeASteinbergData r) α t) =
      transvectionPowerLift e hp α.property t := by
  let s := f.comp (typeASteinbergRootHom (F := F) α)
  have hs (a : F) : p (s (Multiplicative.ofAdd a)) = typeARootPoint α a := by
    let g := SteinbergGroup.rootGenerator (typeASteinbergData r) α a
    change (p.comp f) g = _
    rw [hf, typeASteinbergProjection_rootGenerator]
  exact (transvectionPowerLift_eq_of_hom e hp hc hk he α.property s hs t).symm

include hc hk he hf in
/-- The image of any Steinberg Weyl word is the canonical Weyl power lift. -/
theorem typeASteinberg_map_weyl_eq_powerLift (α : TypeARoot (r + 1)) (x : Fˣ) :
    f (SteinbergGroup.weylWord (typeASteinbergData r) α x) =
      rootWeylPowerLift e hp α.val.1 α.val.2 α.property x := by
  simp only [SteinbergPresentationData.weylWord, map_mul,
    typeASteinberg_map_root_eq_powerLift e hp he hc hk f hf, rootWeylPowerLift,
    mul_assoc, Units.val_inv_eq_inv_val]
  rfl

include hc hk hf in
private theorem typeASteinberg_map_torus_eq_powerLift (i : Fin r) (x : Fˣ) :
    f (SteinbergGroup.torusWord (typeASteinbergData r) (TypeARoot.simple i) x) =
      (M).simpleCoroot i x := by
  let α := TypeARoot.simple i
  let w := rootWeylPowerLift e hp α.val.1 α.val.2 α.property
  have hneg {j k : Fin (r + 1)} (hjk : j ≠ k) (a : F) :
      transvectionPowerLift e hp hjk (-a) = (transvectionPowerLift e hp hjk a)⁻¹ :=
    (transvectionPowerHom e hp hc hk he hjk).map_inv (Multiplicative.ofAdd a)
  have hw : w (-1) = (w 1)⁻¹ := by
    simp only [w, rootWeylPowerLift, Units.val_one, Units.val_neg, inv_one, inv_neg, neg_neg,
      hneg, mul_inv_rev, mul_assoc, inv_inv]
  simp only [SteinbergPresentationData.torusWord, map_mul,
    typeASteinberg_map_weyl_eq_powerLift e hp he hc hk f hf]
  change w x * w (-1) = w x * (w 1)⁻¹
  rw [hw]

include hc hk hf in
/-- The image of the Steinberg torus defect is the canonical simple-coroot defect in
any finite-exponent central extension receiving the Steinberg projection. -/
theorem typeASteinberg_map_defect_eq_powerLift (i : Fin r) (x y : Fˣ) :
    f (typeASteinbergDefect (TypeARoot.simple i) x y).val = ((M).simpleCorootDefect i x y).val := by
  change f (SteinbergGroup.torusDefect (typeASteinbergData r) (TypeARoot.simple i) x y) = _
  simp only [SteinbergPresentationData.torusDefectWord, map_mul, map_inv,
    typeASteinberg_map_torus_eq_powerLift e hp he hc hk f hf, MonomialLiftData.simpleCorootDefect]

end LiftComparison

/-- The cocycle coordinates of the pushout of the central Steinberg extension. -/
noncomputable def steinbergPushoutCocycle
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ρ : (typeASteinbergProjection r F).ker →* A) :
    CentralTwoCocycle (SpecialLinearGroup (Fin (r + 1)) F) A :=
  (Section.ofSurjective (q := typeASteinbergProjection r F)
    (typeASteinbergProjection_surjective r F)).centralCocycle ρ hc

/-- The Kazhdan–Patterson cocycle with the normalized Bruhat section of the pushout. -/
noncomputable def steinbergKPCocycle
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ρ : (typeASteinbergProjection r F).ker →* A) (n : ℕ) (hn : (n : F) ≠ 0)
    (hA : ∀ a : A, a ^ n = 1) (H : Fˣ →* Fˣ →* A) (c : ℤ) :
    CentralTwoCocycle (GeneralLinear r F) A :=
  let σ := steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ
  powerBruhatKPCocycle n (projection_surjective σ) hn (σ.ker_projection_le_center)
    (σ.ker_projection_pow n hA) σ.kernelCoefficient H c

/-- The cochain from the normalized Bruhat section to the original pushout
coordinates, with the determinant twist applied on both sides. -/
noncomputable def steinbergKPCocycleMapData
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ρ : (typeASteinbergProjection r F).ker →* A) (n : ℕ) (hn : (n : F) ≠ 0)
    (hA : ∀ a : A, a ^ n = 1) (H : Fˣ →* Fˣ →* A) (c : ℤ) :
    NormalizedTwoCocycle.MapData (steinbergKPCocycle (r := r) (F := F) (A := A) hc ρ n hn hA H c)
      (kpPullbackCocycle (steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ) H c)
      (MonoidHom.id A) (MonoidHom.id (GeneralLinear r F)) := by
  let σ := steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ
  let L := powerBruhatLiftData n (projection_surjective σ) hn σ.ker_projection_le_center
    (σ.ker_projection_pow n hA)
  let t : Section (projection σ) := ⟨sectionMap σ, fun _ => rfl, rfl⟩
  have ht (g h : SpecialLinearGroup (Fin (r + 1)) F) :
      t.centralCocycle σ.kernelCoefficient σ.ker_projection_le_center (g, h) = σ (g, h) := by
    change (sectionMap σ g * sectionMap σ h * (sectionMap σ (g * h))⁻¹).left = σ (g, h)
    rw [NormalizedTwoCocycle.Extension.sectionMap_mul, mul_inv_cancel_right]
    rfl
  let m := twistedSectionMapData L.sectionMap t σ.kernelCoefficient σ.ker_projection_le_center H (c + 1)
  refine ⟨m.cochain, m.equivariant, fun g h => ?_⟩
  have hm := m.compatible g h
  simp only [twistedSectionCocycle, twistedPullbackCocycle, CentralTwoCocycle.pointwiseMul_apply,
    CentralTwoCocycle.pullback_apply, MonoidHom.id_apply, ht] at hm
  exact hm

/-- The normalized Bruhat section gives an equivalent determinant-twisted extension
over the identity maps on the coefficients and the linear group. -/
noncomputable def steinbergKPCocycle_equiv
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ρ : (typeASteinbergProjection r F).ker →* A) (n : ℕ) (hn : (n : F) ≠ 0)
    (hA : ∀ a : A, a ^ n = 1) (H : Fˣ →* Fˣ →* A) (c : ℤ) :
    (steinbergKPCocycle (r := r) (F := F) (A := A) hc ρ n hn hA H c).Extension ≃*
      (kpPullbackCocycle (steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ) H c).Extension :=
  (steinbergKPCocycleMapData (r := r) (F := F) (A := A) hc ρ n hn hA H c).toMulEquiv
    Function.bijective_id Function.bijective_id

/-- The diagonal formula follows from the inverse Hilbert symbol on the Steinberg defects. -/
theorem steinbergKPCocycle_diagonal
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ρ : (typeASteinbergProjection r F).ker →* A) (n : ℕ) (hn : (n : F) ≠ 0)
    (hA : ∀ a : A, a ^ n = 1) (H : Fˣ →* Fˣ →* A) (c : ℤ)
    (hs : ∀ i x y, ρ (typeASteinbergDefect (TypeARoot.simple i) x y) = H⁻¹ x y)
    (skew : ∀ x y, H⁻¹ x y * H⁻¹ y x = 1) (t u : Fin r → Fˣ) :
    steinbergKPCocycle (r := r) (F := F) (A := A) hc ρ n hn hA H c
      (diagonalUnits t, diagonalUnits u) = torusPairing H c t u := by
  let s := Section.ofSurjective (q := typeASteinbergProjection r F)
    (typeASteinbergProjection_surjective r F)
  let σ := s.centralCocycle ρ hc
  let f : TypeASteinbergGroup r F →* σ.Extension := s.centralPushoutHom ρ hc
  have hf : (projection σ).comp f = typeASteinbergProjection r F := rfl
  change powerBruhatKPCocycle n (projection_surjective σ) hn σ.ker_projection_le_center
    (σ.ker_projection_pow n hA) σ.kernelCoefficient H c (diagonalUnits t, diagonalUnits u) = _
  apply powerBruhatKPCocycle_diagonal _ _ _ _ _ _ _ _ _ skew
  intro i x y
  let k := typeASteinbergDefect (TypeARoot.simple i) x y
  apply NormalizedTwoCocycle.Extension.inl_injective σ
  rw [σ.inl_kernelCoefficient, ← hs i x y, ← s.centralPushoutHom_kernel ρ hc]
  exact (typeASteinberg_map_defect_eq_powerLift n (projection_surjective σ) hn
    σ.ker_projection_le_center (σ.ker_projection_pow n hA) f hf i x y).symm

end Langlands.KazhdanPatterson
