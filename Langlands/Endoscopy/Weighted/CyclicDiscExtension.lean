import Langlands.Endoscopy.Weighted.CyclicDiscLoops
import Langlands.Ngo.Nonstandard.MarkedDiscExtension
import Langlands.Ngo.FamilyDisc
import Langlands.GroupScheme.Loop.Grassmannian

/-! # Geometric formal discs in cyclic coefficient coordinates -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.Ngo Langlands.Ngo.Hitchin Langlands.Ngo.FamilyDisc
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace Langlands.Endoscopy.Weighted.CyclicDisc
open Langlands.Galois.FiniteField

variable (k K Ω : Type u) [Field k] [Finite k] [Field K] [Finite K] [Algebra k K]
  [Field Ω] [Algebra k Ω] [Algebra K Ω] [IsScalarTower k K Ω]
  [Algebra.IsAlgebraic k Ω] [IsAlgClosed Ω]
  {n : ℕ} (h : Module.finrank k K = n + 1) (i : Fin (n+1))

local notation "A₀" => CommAlgCat.of k Ω
local notation "B₀" => CommAlgCat.of K Ω
local notation "β₀" => AlgEquiv.symm (arithmetic k Ω ^ i.val)
local notation "f₀" => projection k K Ω h i
local notation "φ₀" => embeddings k K Ω h i

/-- Correcting the Frobenius on the second tensor factor gives the corresponding
embedding on the first. -/
theorem untwist_tmul (x : K) (y : Ω) :
    β₀ (branch k K Ω h i (x ⊗ₜ[k] y)) = φ₀ x * y := by
  change (arithmetic k Ω ^ i.val).symm ((arithmetic k Ω ^ i.val) (y * φ₀ x)) = _
  rw [AlgEquiv.symm_apply_apply, mul_comm]

theorem untwist_left (x : K) : β₀ (algebraMap K Ω x) = φ₀ x := by
  simpa only [branch_tmul, map_one, mul_one] using untwist_tmul k K Ω h i x 1

/-- Inverse coordinate Frobenius on a power series disc. -/
def untwistDisc : (Loop.discSpec (k := CommRingCat.of k) A₀).left ≅ (Loop.discSpec (k := CommRingCat.of K) B₀).left where
  hom := (Loop.discSpecMap (k := CommRingCat.of k) (CommAlgCat.isoMk β₀).hom).left
  inv := (Loop.discSpecMap (k := CommRingCat.of k) (CommAlgCat.isoMk β₀).inv).left
  hom_inv_id := by rw [← Loop.discSpecMap_comp, Iso.inv_hom_id, Loop.discSpecMap_id]
  inv_hom_id := by
    rw [← Loop.discSpecMap_comp, Iso.hom_inv_id, Loop.discSpecMap_id]
    rfl

/-- Inverse coordinate Frobenius on the corresponding Laurent series puncture. -/
def untwistPuncture : (Loop.puncturedSpec (k := CommRingCat.of k) A₀).left ≅ (Loop.puncturedSpec (k := CommRingCat.of K) B₀).left where
  hom := (Loop.puncturedSpecMap (k := CommRingCat.of k) (CommAlgCat.isoMk β₀).hom).left
  inv := (Loop.puncturedSpecMap (k := CommRingCat.of k) (CommAlgCat.isoMk β₀).inv).left
  hom_inv_id := by rw [← Loop.puncturedSpecMap_comp, Iso.inv_hom_id, Loop.puncturedSpecMap_id]
  inv_hom_id := by
    rw [← Loop.puncturedSpecMap_comp, Iso.hom_inv_id, Loop.puncturedSpecMap_id]
    rfl

omit [Finite K] [Algebra k K] [IsScalarTower k K Ω] [IsAlgClosed Ω] in
theorem untwist_inclusion :
    (Loop.puncture (k := CommRingCat.of k) A₀).left ≫ (untwistDisc k K Ω i).hom =
      (untwistPuncture k K Ω i).hom ≫ (Loop.puncture (k := CommRingCat.of K) B₀).left :=
  Loop.puncture_naturality (k := CommRingCat.of k) (CommAlgCat.isoMk β₀).hom

omit [Algebra.IsAlgebraic k Ω] in
theorem embedding_over : Spec.map (CommRingCat.ofHom (φ₀).toRingHom) ≫ fieldMap (k := k) K =
    fieldMap (k := k) Ω := by
  unfold fieldMap
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (φ₀).commutes))

variable {X : Over (Spec (.of k))} (d : FormalDisc X (fieldMap (k := k) K))

/-- Extend a coordinate disc along the embedding indexed by a cyclic branch. -/
def extended : FormalDisc X (fieldMap (k := k) Ω) :=
  Nonstandard.MarkedDisc.extend d (φ₀).toRingHom (embedding_over k K Ω h i)

omit [Algebra.IsAlgebraic k Ω] in
theorem extended_point : (extended k K Ω h i d).point =
    Spec.map (CommRingCat.ofHom (φ₀).toRingHom) ≫ d.point :=
  Nonstandard.MarkedDisc.point_extend _ _ _

theorem extended_map : (extended k K Ω h i d).map =
    (untwistDisc k K Ω i).hom ≫ (Loop.discSpecMap (k := CommRingCat.of K) f₀).left ≫ toFamily A₀ d := by
  apply pullback.hom_ext
  · change _ ≫ Hitchin.projection X (Over.mk (fieldMap Ω)) =
      (_ ≫ _ ≫ _) ≫ Hitchin.projection X (test A₀)
    rw [FormalDisc.over, Category.assoc, Category.assoc, toFamily_fst]
    change Spec.map _ = Spec.map (CommRingCat.ofHom (PowerSeries.map (β₀).toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (PowerSeries.map (branch k K Ω h i).toRingHom)) ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    change PowerSeries.C y = PowerSeries.map (β₀).toRingHom
      (PowerSeries.map (branch k K Ω h i).toRingHom (PowerSeries.C (1 ⊗ₜ[k] y)))
    rw [PowerSeries.map_C, PowerSeries.map_C]
    exact congrArg PowerSeries.C (by simpa using (untwist_tmul k K Ω h i 1 y).symm)
  · change (extended k K Ω h i d).toCurve = (_ ≫ _ ≫ _) ≫ (family X (test A₀)).hom
    rw [extended, Nonstandard.MarkedDisc.toCurve_extend, Category.assoc, Category.assoc,
      toFamily_snd, ← Category.assoc (Loop.discSpecMap (k := CommRingCat.of K) f₀).left, Over.w,
      ← Category.assoc (untwistDisc k K Ω i).hom]
    apply congrArg (· ≫ d.toCurve)
    change Spec.map _ = Spec.map (CommRingCat.ofHom (PowerSeries.map (β₀).toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap K Ω)))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← PowerSeries.map_comp]
    have he : (β₀).toRingHom.comp (algebraMap K Ω) = (φ₀).toRingHom :=
      RingHom.ext (untwist_left k K Ω h i)
    rw [he]

end Langlands.Endoscopy.Weighted.CyclicDisc
