import Langlands.GroupScheme.Rational.AnisotropicSplitTorusHom
import Langlands.GroupScheme.Rational.PolynomialNormImage
import Langlands.GroupScheme.Rational.RealCompactPoints
import Langlands.GroupScheme.Torus.DiagonalizablePower
import Langlands.GroupScheme.Torus.KernelCocharacters

/-! # Centrality of split subtori from a compact real kernel -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

local notation "B" => Spec (CommRingCat.of ℝ)
local notation "groupHom" => CommGroupScheme.groupHom

private theorem flat_and_surjective_square {S : CommGroupScheme B}
    (hS : IsSplitTorus S.toGrp) :
    Flat (powerHom S.toGrp 2).hom.hom.left ∧
      Surjective (powerHom S.toGrp 2).hom.hom.left := by
  obtain ⟨I, hI, ⟨e⟩⟩ := hS
  classical
  let : Fintype I := Fintype.ofFinite I
  let R := CommRingCat.of ℝ
  let L := (Diagonalizable.groupScheme R (I → ℤ)).toGrp
  let d : S.toGrp ≅ L := e ≪≫ (Diagonalizable.splitIso R (AddEquiv.refl (I → ℤ))).symm
  let g : (I → ℤ) →+ (I → ℤ) := 2 • AddMonoidHom.id _
  have hg : Function.Injective g := by
    intro a b hab
    funext j
    have hj : 2 * a j = 2 * b j := by
      simpa [g, two_nsmul, two_mul] using congrFun hab j
    omega
  have hd := Diagonalizable.flat_and_surjective_restrictMap R g hg
  change Flat (Diagonalizable.restrictMap R (2 • AddMonoidHom.id (I → ℤ))).hom.hom.left ∧
      Surjective (Diagonalizable.restrictMap R (2 • AddMonoidHom.id (I → ℤ))).hom.hom.left at hd
  rw [Diagonalizable.restrictMap_nsmul_id] at hd
  have he : powerHom S.toGrp 2 = d.hom ≫ powerHom L 2 ≫ d.inv := by
    rw [← Category.assoc, ← powerHom_naturality S.toGrp d.hom 2, Category.assoc, d.hom_inv_id,
      Category.comp_id]
  let : Flat (powerHom L 2).hom.hom.left := hd.1
  let : Surjective (powerHom L 2).hom.hom.left := hd.2
  let : IsIso d.hom.hom.hom.left := (Grp.forget _ ⋙ Over.forget _).map_isIso d.hom
  let : IsIso d.inv.hom.hom.left := (Grp.forget _ ⋙ Over.forget _).map_isIso d.inv
  rw [he]
  simp only [Grp.comp_hom_hom, Over.comp_left]
  exact ⟨inferInstance, inferInstance⟩

private theorem groupHom_double {S T : CommGroupScheme B} (a : S ⟶ T) :
    groupHom ((2 : ℤ) • a) = powerHom S.toGrp 2 ≫ groupHom a := by
  apply hom_ext_points
  intro U x
  rw [comp_groupHom_zsmul, Grp.comp_hom_hom, ← Category.assoc, powerHom_points,
    MonObj.pow_comp]
  exact zpow_natCast _ 2

/-- For a commutative real subgroup with compact multiplier kernel, every map
from a split torus has central image if the multiplier has a central square lift. -/
def CompactKernelCentralityStatement : Prop :=
  ∀ (T M : CommGroupScheme (Spec (CommRingCat.of ℝ)))
    (G : GroupScheme (Spec (CommRingCat.of ℝ)))
    (i : T.toGrp ⟶ G) (m : G ⟶ M.toGrp) (s : M ⟶ T),
    IsCentral (CommGroupScheme.groupHom s ≫ i) →
    s ≫ (Additive.ofMul (i ≫ m) : T ⟶ M) = (2 : ℤ) • 𝟙 M →
    ∀ [IsAffine (kernel (i ≫ m)).X.left],
      HasCompactRealPoints (kernel (i ≫ m)) →
      ∀ (S : CommGroupScheme (Spec (CommRingCat.of ℝ))) (a : S ⟶ T),
        IsSplitTorus S.toGrp → IsCentral (CommGroupScheme.groupHom a ≫ i)

/-- Subtracting the scalar lift of the multiplier from the doubled map gives
a homomorphism to the compact kernel. Anisotropy makes that homomorphism vanish. -/
theorem compactKernelCentrality : CompactKernelCentralityStatement := by
  intro T M G i m s hcentral hs hAffine hcompact S a hS
  let c : T ⟶ M := Additive.ofMul (i ≫ m)
  let q : S ⟶ T := (2 : ℤ) • a - a ≫ c ≫ s
  have hq : q ≫ c = 0 := by
    simp only [q, Preadditive.sub_comp, Preadditive.zsmul_comp, Category.assoc]
    change (2 : ℤ) • (a ≫ c) - a ≫ c ≫ s ≫ c = 0
    rw [show s ≫ c = (2 : ℤ) • 𝟙 M from hs, Preadditive.comp_zsmul,
      Category.comp_id, Preadditive.comp_zsmul, sub_self]
  let f := CommGroupScheme.kernelLift c q hq
  let : IsAffineHom (kernel (i ≫ m)).X.hom := isAffineHom_of_isAffine _
  have ha := isAnisotropic_of_hasCompactRealPoints (kernel (i ≫ m)) hcompact
  have hf : f = 0 := Additive.toMul.injective
    (ha.hom_eq_zero_of_isSplitTorus hS (groupHom f))
  have hz : q = 0 := by
    rw [← CommGroupScheme.kernelLift_ι c q hq]
    change f ≫ CommGroupScheme.kernelι c = 0
    rw [hf, Limits.zero_comp]
  have he := congrArg (fun u : S ⟶ T => groupHom u)
    (sub_eq_zero.mp (show (2 : ℤ) • a - a ≫ c ≫ s = 0 from hz))
  rw [groupHom_double] at he
  have he' : (powerHom S.toGrp 2 ≫ groupHom a) ≫ i =
      (groupHom a ≫ groupHom c) ≫ groupHom s ≫ i := by
    rw [he]
    change (groupHom a ≫ groupHom c ≫ groupHom s) ≫ i = _
    simp only [Category.assoc]
  obtain ⟨hflat, hsurj⟩ := flat_and_surjective_square hS
  let : Flat (powerHom S.toGrp 2).hom.hom.left := hflat
  let : Surjective (powerHom S.toGrp 2).hom.hom.left := hsurj
  apply IsCentral.of_flat_surjective_precomp (powerHom S.toGrp 2)
  rw [← Category.assoc, he']
  exact hcentral.comp (groupHom a ≫ groupHom c)

end Langlands.GroupScheme
