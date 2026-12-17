import Langlands.Ngo.Counting.TorsorRealization
import Langlands.GroupScheme.BaseChangeReflection
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Finite.GaloisField

/-! # A common finite field of definition for a twisted point -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.PresheafTorsor
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Counting.Realization

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open GaloisPoint Langlands.ProfiniteCohomology

variable {k : Type u} [Field k] {G : CommGroupScheme (Spec (CommRingCat.of k))}
  {X : Over (Spec (CommRingCat.of k))}

local notation "Ω" => AlgebraicClosure k
local notation "Δ" => Gal(AlgebraicClosure k/k)

variable (E : IntermediateField k (AlgebraicClosure k))

theorem epi_geom : Epi (ringTestMap k (A := E) (B := Ω) E.val) := by
  obtain ⟨hs, hf, -⟩ := fieldExtension_fpqc E Ω
  have : Epi (ringTestMap k E.val).left := Flat.epi_of_flat_of_surjective
    (Spec.map (CommRingCat.ofHom (algebraMap E Ω)))
  exact Over.epi_of_epi_left _

theorem cover_field [FiniteDimensional k E] :
    Flat (ringTest k E).hom ∧ LocallyOfFinitePresentation (ringTest k E).hom ∧
      Surjective (ringTest k E).hom := by
  obtain ⟨hs, hf, -⟩ := fieldExtension_fpqc k E
  exact ⟨hf, (LocallyOfFinitePresentation.SpecMap_iff _).mpr
    (RingHom.finitePresentation_algebraMap.mpr (Algebra.FinitePresentation.of_finiteType.mp
      (inferInstance : Algebra.FiniteType k E))), hs⟩

theorem restrict_square [Normal k E] (g : Δ) : ringTestMap k E.val ≫
    ringTestMap k (AlgEquiv.restrictNormalHom E g).toAlgHom =
    ringTestMap k g.toAlgHom ≫ ringTestMap k E.val := by
  rw [← ringTestMap_comp, ← ringTestMap_comp]
  exact congrArg (ringTestMap k) (AlgHom.ext (g.restrictNormal_commutes E))

variable [Finite k]

/-- The field embedding from the residue field of a fixed geometric point
lands in the fixed field. This also works for a non-affine target. -/
theorem point_fixed (x : ringTest k Ω ⟶ X)
    (hx : ∀ g : Δ, g ∈ E.fixingSubgroup → ringTestMap k g.toAlgHom ≫ x = x) :
    ∃ y : ringTest k E ⟶ X, ringTestMap k E.val ≫ y = x := by
  obtain ⟨⟨p, φ⟩, hp⟩ := (Scheme.SpecToEquivOfField Ω X.left).symm.surjective x.left
  change Spec.map φ ≫ X.left.fromSpecResidueField p = x.left at hp
  have hmem (r : X.left.residueField p) : φ r ∈ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
    intro g hg
    let σ := CommRingCat.ofHom g.toRingHom
    have he : Spec.map σ ≫ x.left = x.left := congrArg CommaMorphism.left (hx g hg)
    have he' : (Scheme.SpecToEquivOfField Ω X.left).symm ⟨p, φ ≫ σ⟩ =
        (Scheme.SpecToEquivOfField Ω X.left).symm ⟨p, φ⟩ := by
      simp only [Scheme.SpecToEquivOfField_symm_apply, Spec.map_comp, Category.assoc, hp, he]
    have hi : φ ≫ σ = φ := eq_of_heq
      (Sigma.mk.inj_iff.mp ((Scheme.SpecToEquivOfField Ω X.left).symm.injective he')).2
    exact congrArg (fun f => f.hom r) hi
  let j := CommRingCat.ofHom (φ.hom.codRestrict E.toSubring hmem)
  let y := Spec.map j ≫ X.left.fromSpecResidueField p
  have hy : (ringTestMap k E.val).left ≫ y = x.left := by
    unfold y
    rw [ringTestMap_left, ← Category.assoc, ← Spec.map_comp]
    exact hp
  have he : Epi (ringTestMap k E.val).left := by
    obtain ⟨hs, hf, -⟩ := fieldExtension_fpqc E Ω
    exact Flat.epi_of_flat_of_surjective (Spec.map (CommRingCat.ofHom (algebraMap E Ω)))
  refine ⟨Over.homMk y ?_, Over.OverMorphism.ext hy⟩
  apply (cancel_epi (ringTestMap k E.val).left).mp
  rw [← Category.assoc, hy, Over.w, Over.w]

variable [IsSmoothRep (pointModule k G)]

omit [Finite k] in
theorem value_mul (z : pointCocycles k G) (g h : Δ) :
    cocycleValue k G z (g * h) = cocycleValue k G z g * g • cocycleValue k G z h := by
  have he := cocycle_mul_of_d_eq_zero (d_cocycleFun (pointModule k G) z) g h
  rw [add_comm] at he
  exact congrArg Additive.toMul he

variable [a : SchemeAction G.toGrp X]

/-- A normal subgroup on which the cocycle is trivial fixes both the point
and all the cocycle values. -/
theorem finite_data (m : RingPoint k X Ω) (z : pointCocycles k G)
    (hm : letI := geometricAction k G a
          ∀ g, cocycleValue k G z g • RingPoint.coefficientEquiv X g m = m) :
    ∃ (E : IntermediateField k Ω) (_ : FiniteDimensional k E) (_ : IsGalois k E)
      (p : ringTest k E ⟶ X) (c : Gal(E/k) → (ringTest k E ⟶ G.X)),
      ringTestMap k E.val ≫ p = m ∧
      ∀ g : Δ, ringTestMap k E.val ≫ c (AlgEquiv.restrictNormalHom E g) = cocycleValue k G z g := by
  let v := cocycleValue k G z
  have h1 : v 1 = 1 := by
    have h : v 1 = v 1 * v 1 := by simpa only [one_mul, one_smul] using value_mul z 1 1
    exact (mul_left_cancel ((mul_one (v 1)).trans h)).symm
  have hlc : IsLocallyConstant v :=
    ((isLocallyConstant_cocycleFun (pointModule k G) z).comp_continuous
      (continuous_pi fun _ => continuous_id)).comp Additive.toMul
  have hnear := (IsLocallyConstant.iff_eventually_eq v).mp hlc 1
  obtain ⟨L, hL, hn, hfix⟩ := (krullTopology_mem_nhds_one_iff_of_normal k Ω
    {g | v g = v 1}).mp hnear
  let ρ : Δ →* Gal(L/k) := AlgEquiv.restrictNormalHom L
  have triv (g : Δ) (hg : ρ g = 1) : v g = 1 := by
    have h : g ∈ L.fixingSubgroup := by rw [← L.restrictNormalHom_ker]; exact hg
    exact (hfix h : v g = v 1).trans h1
  have hmul (g t : Δ) : v (g*t) = v g * g • v t := value_mul z g t
  have same (g t : Δ) (he : ρ g = ρ t) : v g = v t := by
    have ht := triv (t⁻¹ * g) (by rw [map_mul, map_inv, he, inv_mul_cancel])
    simpa only [mul_inv_cancel_left, ht, smul_one, mul_one] using hmul t (t⁻¹ * g)
  have fix (g : Δ) : ∃ q : ringTest k L ⟶ G.X, ringTestMap k L.val ≫ q = v g := by
    apply point_fixed L
    intro t ht
    rw [← L.restrictNormalHom_ker] at ht
    have ht' : ρ t = 1 := ht
    have he := same (t * g) g (by rw [map_mul, ht', one_mul])
    rw [hmul, triv t ht', one_mul] at he
    exact he
  obtain ⟨p, hp⟩ := point_fixed L m (by
    intro t ht
    rw [← L.restrictNormalHom_ker] at ht
    have he := hm t
    let _ := geometricAction k G a
    change v t • RingPoint.coefficientEquiv X t m = m at he
    rw [triv t ht, one_smul] at he
    exact he)
  have surj : Function.Surjective ρ := AlgEquiv.restrictNormalHom_surjective Ω
  choose l hl using surj
  choose q hq using fix
  refine ⟨L, hL, isGalois_iff.mpr ⟨inferInstance, hn⟩, p, fun σ => q (l σ), hp, ?_⟩
  intro g
  exact (hq (l (ρ g))).trans (same _ _ (hl (ρ g)))

end Langlands.Ngo.Counting.Realization
