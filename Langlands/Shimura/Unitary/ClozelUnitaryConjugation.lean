import Langlands.Shimura.Unitary.ClozelCanonicalQuotientCompatibility

/-! # Conjugation on the unitary quotient of the Harris division groups -/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Topology Set
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

set_option quotPrecheck false
set_option maxHeartbeats 600000

local notation "R" => CommRingCat.of ℚ
local notation "G" => D.rationalGroupScheme
local notation "U" => D.rationalUnitaryGroupScheme
local notation "T" => Gm (Spec R)
local notation "Gₐ" => AdelicGroupPoints ℚ G
local notation "Uₐ" => AdelicGroupPoints ℚ U
local notation "Bₐ" => CommAlgCat.of ℚ (Adeles ℚ)
local notation "Bq" => CommAlgCat.of ℚ ℚ
local notation "incl" => D.rationalUnitaryInclusion
local notation "unitary" => AdelicGroupPoints.map ℚ U G incl
local notation "S" => AlgebraInvolution.SchemeModel.scalarTorus D.rationalBasis D.rationalInvolution
local notation "scalar" => AdelicGroupPoints.map ℚ (T).toGrp G S
local notation "Γ" => canonicalRationalSubgroup ℚ G
local notation "Δ" => canonicalRationalSubgroup ℚ U
local notation "Γq" => AdelicGroupPoints.rationalSubgroup ℚ G

private abbrev unitaryPoints (B : CommAlgCat ℚ) :
    GroupScheme.affinePoints U B →* GroupScheme.affinePoints G B :=
  GroupScheme.affinePointsTarget U incl B

private abbrev multiplierPoints (B : CommAlgCat ℚ) :
    GroupScheme.affinePoints G B →* GroupScheme.affinePoints (T).toGrp B :=
  GroupScheme.affinePointsTarget G D.rationalMultiplier B

private theorem multiplierPoints_ker_conj (B : CommAlgCat ℚ)
    (g x : GroupScheme.affinePoints G B) :
    MulAut.conj g x ∈ (D.multiplierPoints B).ker ↔ x ∈ (D.multiplierPoints B).ker := by
  have he : D.multiplierPoints B (MulAut.conj g x) = D.multiplierPoints B x := by
    apply (Gm.affineUnitsEquiv R B).injective
    simp only [MulAut.conj_apply, map_mul, map_inv]
    rw [mul_comm ((Gm.affineUnitsEquiv R B) (D.multiplierPoints B g)), mul_inv_cancel_right]
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, he]

private theorem multiplierPoints_ker_map_conj (B : CommAlgCat ℚ)
    (g : GroupScheme.affinePoints G B) :
    (D.multiplierPoints B).ker.map (MulAut.conj g).toMonoidHom = (D.multiplierPoints B).ker := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (D.multiplierPoints_ker_conj B g y).mpr hy
  · intro hx
    refine ⟨(MulAut.conj g).symm x, (D.multiplierPoints_ker_conj B g _).mp ?_,
      (MulAut.conj g).apply_symm_apply x⟩
    rwa [(MulAut.conj g).apply_symm_apply]

/-- Every similitude point acts on the unitary points by conjugation. -/
def clozelUnitaryConjugationPoints (B : CommAlgCat ℚ) (g : GroupScheme.affinePoints G B) :
    GroupScheme.affinePoints U B ≃* GroupScheme.affinePoints U B :=
  let e := GroupScheme.kernelPointsEquiv D.rationalMultiplier ((algSpec R).obj (op B))
  let f := (MulAut.conj g).subgroupMap (D.multiplierPoints B).ker
  e.trans (f.trans ((MulEquiv.subgroupCongr (D.multiplierPoints_ker_map_conj B g)).trans e.symm))

theorem clozelUnitaryConjugationPoints_apply (B : CommAlgCat ℚ) (g : GroupScheme.affinePoints G B)
    (u : GroupScheme.affinePoints U B) :
    D.unitaryPoints B (D.clozelUnitaryConjugationPoints B g u) = g * D.unitaryPoints B u * g⁻¹ := by
  let e := GroupScheme.kernelPointsEquiv D.rationalMultiplier ((algSpec R).obj (op B))
  exact congrArg Subtype.val (e.apply_symm_apply _)

private theorem clozelUnitaryConjugationPoints_symm (B : CommAlgCat ℚ)
    (g : GroupScheme.affinePoints G B) :
    (D.clozelUnitaryConjugationPoints B g).symm = D.clozelUnitaryConjugationPoints B g⁻¹ := by
  apply MulEquiv.ext
  intro u
  apply (GroupScheme.kernelPointsEquiv D.rationalMultiplier ((algSpec R).obj (op B))).injective
  apply Subtype.ext
  change D.unitaryPoints B ((D.clozelUnitaryConjugationPoints B g).symm u) =
    D.unitaryPoints B (D.clozelUnitaryConjugationPoints B g⁻¹ u)
  have h := D.clozelUnitaryConjugationPoints_apply B g
    ((D.clozelUnitaryConjugationPoints B g).symm u)
  rw [MulEquiv.apply_symm_apply] at h
  rw [clozelUnitaryConjugationPoints_apply, h, inv_inv]
  simp [mul_assoc]
  exact (inv_mul_cancel_left g _).symm

private theorem clozelUnitaryConjugationPoints_rational (g : RationalGroupPoints ℚ G)
    (u : RationalGroupPoints ℚ U) :
    D.clozelUnitaryConjugationPoints Bₐ (rational ℚ G g) (rational ℚ U u) =
      rational ℚ U (D.clozelUnitaryConjugationPoints Bq g u) := by
  apply (GroupScheme.kernelPointsEquiv D.rationalMultiplier ((algSpec R).obj (op Bₐ))).injective
  apply Subtype.ext
  change unitary (D.clozelUnitaryConjugationPoints Bₐ (rational ℚ G g) (rational ℚ U u)) =
    unitary (rational ℚ U (D.clozelUnitaryConjugationPoints Bq g u))
  have h (x : RationalGroupPoints ℚ U) : unitary (rational ℚ U x) =
      rational ℚ G (D.unitaryPoints Bq x) :=
    (DFunLike.congr_fun (rational_naturality ℚ U incl) x).symm
  calc
    _ = rational ℚ G g * unitary (rational ℚ U u) * (rational ℚ G g)⁻¹ :=
      D.clozelUnitaryConjugationPoints_apply Bₐ (rational ℚ G g) (rational ℚ U u)
    _ = rational ℚ G (g * D.unitaryPoints Bq u * g⁻¹) := by
      rw [h, map_mul, map_mul, map_inv]
    _ = _ := by
      rw [h, clozelUnitaryConjugationPoints_apply]

private theorem clozelUnitaryInclusion_isClosedEmbedding : IsClosedEmbedding unitary := by
  let : IsClosedImmersion (incl).hom.hom.left :=
    AlgebraInvolution.SchemeModel.unitaryInclusion_isClosedImmersion D.rationalBasis
      D.rationalInvolution
  exact AdelicGroupPoints.isClosedEmbedding_map ℚ U G incl

/-- On adelic points, the conjugation action on the unitary group is continuous. -/
def clozelAdelicUnitaryConjugation (g : Gₐ) : Uₐ ≃ₜ* Uₐ where
  toMulEquiv := D.clozelUnitaryConjugationPoints Bₐ g
  continuous_toFun := by
    apply D.clozelUnitaryInclusion_isClosedEmbedding.isInducing.continuous_iff.mpr
    change Continuous (fun u : Uₐ => D.unitaryPoints Bₐ (D.clozelUnitaryConjugationPoints Bₐ g u))
    simp only [clozelUnitaryConjugationPoints_apply]
    exact (continuous_const.mul (unitary).continuous).mul continuous_const
  continuous_invFun := by
    apply D.clozelUnitaryInclusion_isClosedEmbedding.isInducing.continuous_iff.mpr
    change Continuous (fun u : Uₐ =>
      D.unitaryPoints Bₐ ((D.clozelUnitaryConjugationPoints Bₐ g).symm u))
    simp only [clozelUnitaryConjugationPoints_symm, clozelUnitaryConjugationPoints_apply]
    exact (continuous_const.mul (unitary).continuous).mul continuous_const

theorem clozelAdelicUnitaryConjugation_apply (g : Gₐ) (u : Uₐ) :
    unitary (D.clozelAdelicUnitaryConjugation g u) = g * unitary u * g⁻¹ :=
  D.clozelUnitaryConjugationPoints_apply Bₐ g u

private theorem clozelAdelicUnitaryConjugation_symm (g : Gₐ) (u : Uₐ) :
    (D.clozelAdelicUnitaryConjugation g).symm u = D.clozelAdelicUnitaryConjugation g⁻¹ u :=
  DFunLike.congr_fun (D.clozelUnitaryConjugationPoints_symm Bₐ g) u

private theorem canonicalSimilitude_eq_scalar_mul_principal (hD : D.IsDivision) (g : Γ) :
    ∃ (s : AdelicGroupPoints ℚ (T).toGrp) (q : RationalGroupPoints ℚ G),
      (g : Gₐ) = scalar s * rational ℚ G q := by
  let P := PositiveRealTorus.imageSubgroup ℚ T G S
  have hP : P ≤ Subgroup.center Gₐ := by
    rintro _ ⟨s, _, rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro x
    exact (commute_of_mem_center
      (AlgebraInvolution.SchemeModel.scalarTorus_isCentral D.rationalBasis D.rationalInvolution
        ((algSpec R).obj (op Bₐ)) s) x).eq.symm
  letI : P.Normal := Subgroup.normal_of_le_center hP
  have hg : (g : Gₐ) ∈ P ⊔ Γq :=
    Eq.mp (congrArg (fun M : Subgroup Gₐ => (g : Gₐ) ∈ M)
      (D.clozelCanonicalSimilitudeSubgroup_eq hD)) g.property
  rw [Subgroup.mem_sup_of_normal_left] at hg
  obtain ⟨_, ⟨s, _, rfl⟩, _, ⟨q, rfl⟩, h⟩ := hg
  exact ⟨s, q, h.symm⟩

private theorem clozelAdelicUnitaryConjugation_scalar_mul (s : AdelicGroupPoints ℚ (T).toGrp)
    (g : Gₐ) (u : Uₐ) :
    D.clozelAdelicUnitaryConjugation (scalar s * g) u = D.clozelAdelicUnitaryConjugation g u := by
  apply D.clozelUnitaryInclusion_isClosedEmbedding.injective
  simp only [clozelAdelicUnitaryConjugation_apply, mul_inv_rev, mul_assoc]
  have h := AlgebraInvolution.SchemeModel.scalarTorus_isCentral D.rationalBasis D.rationalInvolution
    ((algSpec R).obj (op Bₐ)) s
  have hh : scalar s * (g * unitary u * g⁻¹) = (g * unitary u * g⁻¹) * scalar s :=
    (commute_of_mem_center h (g * unitary u * g⁻¹)).eq
  calc
    scalar s * (g * (unitary u * (g⁻¹ * (scalar s)⁻¹))) =
        scalar s * (g * unitary u * g⁻¹) * (scalar s)⁻¹ := by simp only [mul_assoc]
    _ = g * (unitary u * g⁻¹) := by rw [hh, mul_inv_cancel_right, mul_assoc]

/-- Elements of the defining similitude quotient subgroup normalize the defining
unitary quotient subgroup. -/
theorem clozelAdelicUnitaryConjugation_mem_canonicalSubgroup (hD : D.IsDivision)
    (g : Γ) (u : Uₐ) : D.clozelAdelicUnitaryConjugation g u ∈ Δ ↔ u ∈ Δ := by
  have hforward (a : Γ) (x : Uₐ) (hx : x ∈ Δ) :
      D.clozelAdelicUnitaryConjugation a x ∈ Δ := by
    rw [D.clozelCanonicalUnitarySubgroup_eq hD] at hx ⊢
    obtain ⟨s, q, hq⟩ := D.canonicalSimilitude_eq_scalar_mul_principal hD a
    obtain ⟨t, rfl⟩ := hx
    rw [hq, D.clozelAdelicUnitaryConjugation_scalar_mul]
    change D.clozelUnitaryConjugationPoints Bₐ (rational ℚ G q) (rational ℚ U t) ∈ _
    rw [D.clozelUnitaryConjugationPoints_rational]
    exact ⟨_, rfl⟩
  constructor
  · intro hu
    have h := hforward g⁻¹ _ hu
    change D.clozelAdelicUnitaryConjugation (g : Gₐ)⁻¹
      (D.clozelAdelicUnitaryConjugation g u) ∈ Δ at h
    rwa [← D.clozelAdelicUnitaryConjugation_symm,
      ContinuousMulEquiv.symm_apply_apply] at h
  · exact hforward g u

end Langlands.Shimura.CentralSimpleUnitaryData
