import Langlands.Global.IdeleSquaresPrincipalProduct
import Langlands.Shimura.Unitary.ClozelIntermediateAdelicSubgroup

/-!
# Closedness of Clozel's intermediate adelic subgroup

The multiplier describes the intermediate subgroup as the inverse image
of the product of the rational multipliers and the idele squares.
The rational multipliers contain all principal squares, so that product
is closed by the norm-one idele class compactness argument.
-/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.ClassFieldTheory.Global

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

set_option quotPrecheck false

local notation "R" => CommRingCat.of ℚ
local notation "G" => D.rationalGroupScheme
local notation "U" => D.rationalUnitaryGroupScheme
local notation "S₀" => (Gm (Spec R)).toGrp
local notation "S" => AlgebraInvolution.SchemeModel.scalarTorus D.rationalBasis D.rationalInvolution
local notation "scalar" => AdelicGroupPoints.map ℚ S₀ G S
local notation "unitary" => AdelicGroupPoints.map ℚ U G D.rationalUnitaryInclusion
local notation "μ" => character ℚ G D.rationalMultiplier
local notation "Bₐ" => CommAlgCat.of ℚ (Adeles ℚ)

private theorem multiplier_scalar_affine (B : CommAlgCat ℚ)
    (a : GroupScheme.affinePoints S₀ B) :
    characterUnits ℚ G D.rationalMultiplier B (GroupScheme.affinePointsTarget S₀ S B a) =
      (Gm.affineUnitsEquiv R B a) ^ 2 := by
  let T := (algSpec R).obj (op B)
  let e := Units.map (Scheme.ΓSpecIso (CommRingCat.of B)).commRingCatIsoToRingEquiv.toMonoidHom
  change e (Gm.pointsEquiv _ T ((a ≫ (S).hom.hom) ≫ D.rationalMultiplier.hom.hom)) =
    (e (Gm.pointsEquiv _ T a)) ^ 2
  rw [show D.rationalMultiplier = AlgebraInvolution.SchemeModel.multiplier D.rationalBasis
    D.rationalInvolution from rfl, AlgebraInvolution.SchemeModel.multiplier_points]
  change e ((D.rationalInvolution.baseChange ((algΓ R).obj T).unop).multiplier
    (AlgebraInvolution.SchemeModel.pointsEquiv D.rationalBasis D.rationalInvolution T
      (a ≫ (S).hom.hom))) = _
  rw [AlgebraInvolution.SchemeModel.scalarTorus_points]
  exact map_pow e _ _

private theorem multiplier_scalar_adelic (a : AdelicGroupPoints ℚ S₀) :
    μ (scalar a) = (Gm.affineUnitsEquiv R Bₐ a) ^ 2 :=
  D.multiplier_scalar_affine Bₐ a

private theorem multiplier_one_iff_unitary_image (x : AdelicGroupPoints ℚ G) :
    μ x = 1 ↔ ∃ u : AdelicGroupPoints ℚ U, unitary u = x := by
  let T := (algSpec R).obj (op Bₐ)
  let e := GroupScheme.kernelPointsEquiv D.rationalMultiplier T
  let v := Gm.affineUnitsEquiv R Bₐ
  constructor
  · intro hx
    change v (x ≫ D.rationalMultiplier.hom.hom) = 1 at hx
    have h := v.injective (hx.trans (map_one v).symm)
    exact ⟨e.symm ⟨x, h⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, h⟩)⟩
  · rintro ⟨u, rfl⟩
    have h := (e u).property
    change ((u ≫ D.rationalUnitaryInclusion.hom.hom) ≫ D.rationalMultiplier.hom.hom) = 1 at h
    change v ((u ≫ D.rationalUnitaryInclusion.hom.hom) ≫ D.rationalMultiplier.hom.hom) = 1
    rw [h, map_one]

/-- In the adelic similitude group the subgroup (5.15) of Clozel is closed. -/
theorem isClosed_clozelIntermediateAdelicSubgroup :
    IsClosed (D.clozelIntermediateAdelicSubgroup : Set (AdelicGroupPoints ℚ G)) := by
  let qmap := ((μ).toMonoidHom.comp (rational ℚ G))
  let P := qmap.range
  let Q := (powMonoidHom (α := Ideles ℚ) 2).range
  have hprincipal : P ≤ principalIdeles ℚ := by
    rintro _ ⟨q, rfl⟩
    exact ⟨characterUnits ℚ G D.rationalMultiplier (CommAlgCat.of ℚ ℚ) q,
      (character_rational ℚ G D.rationalMultiplier q).symm⟩
  have hsquares (a : ℚˣ) : diagonalUnits ℚ a ^ 2 ∈ P := by
    let B := CommAlgCat.of ℚ ℚ
    let e := Gm.affineUnitsEquiv R B
    let s := e.symm a
    refine ⟨GroupScheme.affinePointsTarget S₀ S B s, ?_⟩
    change μ (rational ℚ G (GroupScheme.affinePointsTarget S₀ S B s)) = _
    rw [character_rational ℚ G D.rationalMultiplier, D.multiplier_scalar_affine]
    rw [show Gm.affineUnitsEquiv R B s = a from e.apply_symm_apply a, map_pow]
  have hpre :
      (D.clozelIntermediateAdelicSubgroup : Set (AdelicGroupPoints ℚ G)) =
        μ ⁻¹' (P ⊔ Q : Subgroup (Ideles ℚ)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨s, q, u, rfl⟩ := (D.mem_clozelIntermediateAdelicSubgroup x).mp hx
      change μ (scalar s * rational ℚ G q * unitary u) ∈ P ⊔ Q
      have hu := (D.multiplier_one_iff_unitary_image (unitary u)).mpr ⟨u, rfl⟩
      rw [map_mul, map_mul, hu, mul_one, mul_comm, D.multiplier_scalar_adelic]
      exact Subgroup.mul_mem_sup (show μ (rational ℚ G q) ∈ P from ⟨q, rfl⟩)
        (show (Gm.affineUnitsEquiv R Bₐ s) ^ 2 ∈ Q from
          ⟨Gm.affineUnitsEquiv R Bₐ s, rfl⟩)
    · intro hx
      change μ x ∈ P ⊔ Q at hx
      obtain ⟨p, ⟨q, hq⟩, b, ⟨a, ha⟩, hab⟩ := Subgroup.mem_sup_of_normal_right.mp hx
      have hq' : μ (rational ℚ G q) = p := hq
      have ha' : a ^ (2 : ℕ) = b := ha
      let e := Gm.affineUnitsEquiv R Bₐ
      let s := e.symm a
      have hs : μ (scalar s) = b := (D.multiplier_scalar_adelic s).trans
        ((congrArg (fun z : Ideles ℚ => z ^ (2 : ℕ)) (e.apply_symm_apply a)).trans ha')
      let g := scalar s * rational ℚ G q
      have hg : μ g = μ x := by
        change μ (scalar s * rational ℚ G q) = μ x
        rw [map_mul, hs, hq', mul_comm, hab]
      have ho : μ (g⁻¹ * x) = 1 := by rw [map_mul, map_inv, hg, inv_mul_cancel]
      obtain ⟨u, hu⟩ := (D.multiplier_one_iff_unitary_image (g⁻¹ * x)).mp ho
      exact (D.mem_clozelIntermediateAdelicSubgroup x).mpr
        ⟨s, q, u, by change g * unitary u = _; rw [hu, mul_inv_cancel_left]⟩
  rw [hpre]
  exact (NormOneIdeleClass.isClosed_sup_squares P hprincipal hsquares).preimage (μ).continuous

end Langlands.Shimura.CentralSimpleUnitaryData
