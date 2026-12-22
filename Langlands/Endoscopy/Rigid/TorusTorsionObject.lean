import Langlands.Endoscopy.Rigid.IsocrystalTorus
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence
import Langlands.GroupScheme.Torus.RelativeFieldComparison
import Langlands.GroupScheme.Torus.RelativeTorusMultiplicativeType
import Langlands.GroupScheme.Torus.RelativeMultiplicativeTypeTorsion
import Langlands.GroupScheme.Torus.KernelCocharacters
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof
import Langlands.GroupScheme.CentralIsogeny.KernelTorsion
import Langlands.GroupScheme.CommutativeSubquotients

/-! # The object of a torus with its full torsion of a fixed order -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open AlgebraicFundamentalGroup TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj TensorProduct

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T S : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The quotient by the entire `n`-torsion, presented by multiplication by `n`. -/
def torusTorsionObject (T : CommGroupScheme (Spec (CommRingCat.of F))) (n : ℕ) : TorusObject F where
  Z := torsion T.toGrp n
  S := T
  Sbar := T
  z := torsionι T.toGrp n
  q := (n : ℤ) • 𝟙 T

theorem latticeMap_mul (n : ℕ) (x : Ylat F K T) :
    latticeMap ((n : ℤ) • 𝟙 T) x = (n : ℤ) • x := by
  change x ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map ((n : ℤ) • 𝟙 T) = _
  rw [TorusSurjectionIsogenySection.baseChange_map_zsmul_id, Preadditive.comp_zsmul,
    Category.comp_id]

theorem torusTorsion_ker (n : ℕ) (x : affinePoints T.toGrp (CommAlgCat.of F K)) :
    x ∈ pointSubgroup K (torsionι T.toGrp n) ↔ x ^ n = 1 := by
  change x ∈ (SubgroupFunctor.range (kernelι (multiplication T.toGrp n))).carrier _ ↔ _
  rw [mem_range_kernelι_iff, points_multiplication, zpow_natCast]

private theorem units_root [IsAlgClosed K] {n : ℕ} (hn : 0 < n) (x : Kˣ) :
    ∃ y : Kˣ, y ^ n = x := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : K) hn
  have h : y ≠ 0 := by
    intro he
    apply x.ne_zero
    rw [← hy, he, zero_pow hn.ne']
  exact ⟨Units.mk0 y h, Units.ext (by simpa using hy)⟩

private theorem tensor_divisible [IsAlgClosed K] {n : ℕ} (hn : 0 < n)
    (t : Additive Kˣ ⊗[ULift.{u} ℤ] Ylat F K T) : ∃ s, n • s = t := by
  induction t using TensorProduct.inductionOn with
  | tmul x m =>
    obtain ⟨y, hy⟩ := units_root hn x.toMul
    refine ⟨Additive.ofMul y ⊗ₜ[ULift.{u} ℤ] m, ?_⟩
    rw [TensorProduct.smul_tmul', ← ofMul_pow, hy, ofMul_toMul]
  | add x y hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', smul_add _ _ _⟩

/-- Over a separable closure in characteristic zero, multiplication is onto on points. -/
theorem torusTorsionObject_valid [CharZero F] [IsSepClosure F K] (hT : IsTorus T.toGrp)
    {n : ℕ} (hn : 0 < n) : (torusTorsionObject T n).IsValid K := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  refine ⟨hT, hT, torsionι_mono T.toGrp n,
    (hT.isRelativeTorus.isMultiplicativeType.torsion_geometry n hn).1, ?_, ?_⟩
  · intro x
    let e := coefficientPointEquiv F K T (isSplitTorus_baseChange_of_isSepClosure (E := K) T hT)
    obtain ⟨s, hs⟩ := tensor_divisible hn (e.symm (Additive.ofMul x))
    refine ⟨(e s).toMul, ?_⟩
    change (e s).toMul ≫ (multiplication T.toGrp (n : ℤ)).hom.hom = x
    rw [points_multiplication, zpow_natCast, ← toMul_nsmul, ← map_nsmul, hs,
      e.apply_symm_apply, toMul_ofMul]
  · intro x
    change affinePoints T.toGrp (CommAlgCat.of F K) at x
    change x ≫ (multiplication T.toGrp n).hom.hom = 1 ↔ _
    rw [points_multiplication, zpow_natCast]
    exact (torusTorsion_ker n x).symm

theorem TorusObject.IsValid.exponent {X : TorusObject F} (hX : X.IsValid K) :
    ∃ n : ℕ, 0 < n ∧ ∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ X.Z.X), x ^ n = 1 := by
  let := hX.mono
  let := hX.finite
  let := isCommMonObj_of_mono X.z
  exact exists_pow_eq_one_of_isFinite X.Z

/-- A morphism taking a subgroup into the `n`-torsion factors on this subgroup. -/
theorem torusTorsionObject_factor {Z : GroupScheme (Spec (CommRingCat.of F))} (z : Z ⟶ S.toGrp)
    [Mono z.hom.hom] (p : S ⟶ T) (n : ℕ)
    (hp : ∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ Z.X),
      (x ≫ z.hom.hom ≫ (CommGroupScheme.groupHom p).hom.hom) ^ n = 1) :
    ∃ g : Z ⟶ (torusTorsionObject T n).Z,
      z ≫ CommGroupScheme.groupHom p = g ≫ (torusTorsionObject T n).z := by
  let C : CommGroupScheme (Spec (CommRingCat.of F)) :=
    { toGrp := Z, comm := isCommMonObj_of_mono z }
  let f : C ⟶ T := Additive.ofMul (z ≫ CommGroupScheme.groupHom p)
  let q := (n : ℤ) • 𝟙 T
  have hf : f ≫ q = 0 := by
    apply CommGroupScheme.hom_ext_points
    intro U x
    rw [comp_groupHom_comp, comp_groupHom_zero]
    change (x ≫ z.hom.hom ≫ (CommGroupScheme.groupHom p).hom.hom) ≫
      (multiplication T.toGrp n).hom.hom = 1
    rw [points_multiplication, zpow_natCast]
    exact hp _ _
  exact ⟨CommGroupScheme.groupHom (CommGroupScheme.kernelLift q f hf),
    congrArg Additive.toMul (CommGroupScheme.kernelLift_ι q f hf).symm⟩

end Langlands.Endoscopy.Rigid
