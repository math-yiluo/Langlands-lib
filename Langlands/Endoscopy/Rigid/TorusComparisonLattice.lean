import Langlands.Endoscopy.Rigid.TorusObjectMultiple

/-! # Norm and torsion calculations for comparison on cocharacters -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open scoped nonZeroDivisors

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {T S : CommGroupScheme (Spec (CommRingCat.of F))}
  (N : OpenNormalSubgroup (K ≃ₐ[F] K))

local notation "degN" => Subgroup.index (N : Subgroup (K ≃ₐ[F] K))
local notation "Q" => Level.Quot (Level.ofSubgroup N)

/-- The integral numerator of the difference with the averaged norm. -/
def normDifference (y : Ylat F K T) : Ylat F K T := (degN : ℤ) • y - cocharacterNorm N y

private theorem level_card : Fintype.card Q = degN := by
  rw [Subgroup.index_eq_card]
  exact (Nat.card_eq_fintype_card (α := Q)).symm

theorem normDifference_map (p : T ⟶ S) (y : Ylat F K T) :
    latticeMap p (normDifference N y) = normDifference N (latticeMap p y) := by
  simp only [normDifference, map_sub, map_zsmul, cocharacterNorm, map_sum, torusAction_latticeMap]

/-- The class of any integral lift of the averaged difference is torsion. -/
theorem normDifference_torsion (q : T ⟶ S) (y : Ylat F K T) (v : Ylat F K S)
    (hv : (degN : ℤ) • v = latticeMap q (normDifference N y)) :
    ∃ t : YbarPlusTor (K := K) q, YbarPlus.mk q v = t.val := by
  refine ⟨⟨YbarPlus.mk q v, ?_⟩, rfl⟩
  apply (Submodule.mem_torsion_iff _).mpr
  refine ⟨⟨(degN : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr
    (by exact_mod_cast index_ne_zero_of_openNormal N)⟩, ?_⟩
  change (degN : ℤ) • (Submodule.Quotient.mk v : YbarPlus (K := K) q) = 0
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hv]
  have he : latticeMap q (normDifference N y) =
      -∑ i : Q, (torusAction F K S (Quotient.out i) (latticeMap q y) - latticeMap q y) := by
    rw [normDifference_map]
    simp only [normDifference, cocharacterNorm, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, level_card, natCast_zsmul, neg_sub]
  rw [he]
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro i _
  exact Submodule.subset_span ⟨Quotient.out i, y, rfl⟩

private def normLin : Ylat F K T →ₗ[ℤ] Ylat F K T :=
  ∑ i : Q, torusAction F K T (Quotient.out i)

private theorem normLin_apply (x : Ylat F K T) : normLin N x = cocharacterNorm N x := by
  simp only [normLin, LinearMap.sum_apply, cocharacterNorm]

theorem normDifference_regular_norm
    (b : Module.Basis Q ℤ (Ylat F K T))
  (hb : ∀ (σ : K ≃ₐ[F] K) (a : Q), torusAction F K T σ (b a) = b (σ • a))
    : cocharacterNorm N (normDifference N (b 1)) = 0 := by
  have he (i : Q) : normLin N (b i) = ∑ a, b a := by
    rw [normLin_apply, cocharacterNorm_regular N b hb]
  rw [← normLin_apply, normDifference, map_sub, map_zsmul, he, cocharacterNorm_regular N b hb,
    map_sum]
  simp only [he, Finset.sum_const, Finset.card_univ, level_card, natCast_zsmul, sub_self]

private theorem normLin_augmentation
    (b : Module.Basis Q ℤ (Ylat F K T))
  (hb : ∀ (σ : K ≃ₐ[F] K) (a : Q), torusAction F K T σ (b a) = b (σ • a))
    :
    augmentationImage (K := K) (𝟙 T) ≤ LinearMap.ker (normLin (T := T) N) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨σ, y, rfl⟩
  have he : (normLin N).comp (torusAction F K T σ) = normLin N := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, hb, normLin_apply, normLin_apply,
      cocharacterNorm_regular N b hb, cocharacterNorm_regular N b hb]
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
  exact sub_eq_zero.mpr (LinearMap.congr_fun he _)

private theorem regular_torsion_eq_zero
    (b : Module.Basis Q ℤ (Ylat F K T))
  (hb : ∀ (σ : K ≃ₐ[F] K) (a : Q), torusAction F K T σ (b a) = b (σ • a))
    (hT : IsTorus T.toGrp)
    (t : YbarPlusTor (K := K) (𝟙 T)) : t = 0 := by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (augmentationImage (K := K) (𝟙 T)) t.val
  obtain ⟨n, hn⟩ := (Submodule.mem_torsion_iff _).mp t.property
  change n.val • t.val = 0 at hn
  rw [← hx, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hn
  have hm : n.val • x ∈ LinearMap.ker (normLin (T := T) N) := normLin_augmentation N b hb hn
  have he : normLin N (n.val • x) = 0 := LinearMap.mem_ker.mp hm
  rw [map_zsmul, normLin_apply] at he
  have hz : cocharacterNorm N x = 0 := by
    apply ylat_smul_injective hT (mem_nonZeroDivisors_iff_ne_zero.mp n.property)
    change n.val • cocharacterNorm N x = n.val • (0 : Ylat F K T)
    rw [he, smul_zero]
  apply Subtype.ext
  change t.val = 0
  rw [← hx, Submodule.Quotient.mk_eq_zero]
  exact mem_augmentationImage_of_regular N b hb x hz

/-- With the trivial subgroup, any rigid class on a regular torus is trivial,
by the equivalence for the object given by multiplication by one. -/
theorem regular_torus_subsingleton
    (b : Module.Basis Q ℤ (Ylat F K T))
  (hb : ∀ (σ : K ≃ₐ[F] K) (a : Q), torusAction F K T σ (b a) = b (σ • a))
    [CharZero F] (W : UExtension F K) (ι : TorusFamily W)
    (hT : IsTorus T.toGrp) : Subsingleton (SchemeRigidH1 W (torsionι T.toGrp (1 : ℤ))) := by
  let X := torusTorsionObject T 1
  have hx : X.IsValid K := torusTorsionObject_valid hT (by decide)
  have ht : Subsingleton (YbarPlusTor (K := K) X.q) := by
    have hq : X.q = 𝟙 T := by simp [X, torusTorsionObject]
    change Subsingleton (YbarPlusTor (K := K) (X.q : T ⟶ T))
    rw [hq]
    exact ⟨fun x y => (regular_torsion_eq_zero N b hb hT x).trans
      (regular_torsion_eq_zero N b hb hT y).symm⟩
  exact (ι X hx).surjective.subsingleton

end Langlands.Endoscopy.Rigid
