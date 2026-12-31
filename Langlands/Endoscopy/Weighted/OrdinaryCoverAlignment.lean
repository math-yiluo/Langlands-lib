import Langlands.Endoscopy.Weighted.OrdinaryCoverCorrection
import Langlands.Endoscopy.Weighted.OrdinaryCorrectionMap
import Langlands.Endoscopy.TransferFactor.SplittingFactors

/-! # Comparing the pinned correction at every local base -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie Ngo
open Nonstandard LocalGalois.Separable KostantTransition
open scoped ValuativeRel CategoryTheory.MonObj GeometricLie
universe u v w t
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 12000

open LocalDuality TransferFactor

namespace LocalLieFamily
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : BasedDatum}
    {Γ : Type v} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)
    {b : RegularParameter π ρ S} {Z : ToralPoint D (SeparableClosure F)}

variable {K : Type u} [Field K] [Algebra F K] (φ : SeparableClosure F ≃ₐ[F] K)
    (a : AlgebraicFundamentalGroup.Choice F C.M) [IsAffineHom a.cover.X.hom]
    [LocallyOfFiniteType a.cover.X.hom] (d : GaloisPinningData F K a.cover)

local notation "Ω" => SeparableClosure F
local notation "B" => Lie.affineBaseChangeEquiv F (SeparableClosure F) C.M (SeparableClosure F)
local notation "P" => d.toSplitPinning
local notation "πK" => coverPoints F K a
local notation "πΩ" => coverPoints F (SeparableClosure F) a

/-- Comparison between the cover pinning and the rescaled model pinning,
independent of the regular parameter. -/
structure CoverAlignment where
  m : Points K a.cover
  M : CorrectionMap P U.r φ.symm.toRingEquiv
  points : ∀ y, Lie.affineMap C.M φ.toAlgHom (B (M.f y)) =
    πK (m * basePoints F K a.cover y * m⁻¹)
  galois : ∀ (σ : Gal(K/F)) i, M.e ((d.galoisAction σ).indexEquiv i) =
    (C.P.galoisAction ((φ.trans σ).trans φ.symm)).indexEquiv (M.e i)
  central : ∀ σ : Gal(K/F), πK (m * (σ • m)⁻¹) ∈ Subgroup.center (Points K C.M)

namespace CoverAlignment
variable {U φ a d} (L : U.CoverAlignment φ a d) (R : U.CoverCorrection a b Z)

/-- Conjugate the pinned cover torus back to the torus at the local base. -/
def frame : Points K a.cover := (Lie.affineMap a.cover φ.toAlgHom R.g)⁻¹ * L.m

/-- A common central projection for all parameters. -/
def error (σ : Gal(K/F)) : Points K C.M := πK (L.m * (σ • L.m)⁻¹)

/-- The Cartan values in the coefficient field of the cover pinning. -/
def values (i : d.rootIndex) : Kˣ := Units.map φ.toMonoidHom (R.z.value (L.M.e i))

theorem neg (i : d.rootIndex) :
    L.values R (d.rootDatum.reflectionPerm i i) = -L.values R i := by
  apply Units.ext
  change φ (R.z.x (toralLinear Ω (C.P.rootDatum.root
    (L.M.e ((P).rootDatum.reflectionPerm i i))))) =
    -φ (R.z.x (toralLinear Ω (C.P.rootDatum.root (L.M.e i))))
  erw [L.M.reflection, C.P.rootDatum.root_eq_neg_iff.mpr rfl,
    show toralLinear Ω (-C.P.rootDatum.root (L.M.e i)) =
      -toralLinear Ω (C.P.rootDatum.root (L.M.e i)) from map_neg (toralLinearMap Ω _) _,
    map_neg, map_neg]

private theorem comp_smul (σ : Gal(K/F)) (g : Points Ω C.M) :
    Lie.affineMap C.M φ.toAlgHom (((φ.trans σ).trans φ.symm) • g) =
      σ • Lie.affineMap C.M φ.toAlgHom g := by
  change Lie.affineMap C.M φ.toAlgHom
    (Lie.affineMap C.M ((φ.trans σ).trans φ.symm).toAlgHom g) =
    Lie.affineMap C.M σ.toAlgHom (Lie.affineMap C.M φ.toAlgHom g)
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp]
  rw [show φ.toAlgHom.comp ((φ.trans σ).trans φ.symm).toAlgHom =
    σ.toAlgHom.comp φ.toAlgHom from AlgHom.ext fun x => φ.apply_symm_apply (σ (φ x))]

omit [IsAffineHom a.cover.X.hom] [LocallyOfFiniteType a.cover.X.hom] in
private theorem map_point (g : Points Ω a.cover) :
    πK (Lie.affineMap a.cover φ.toAlgHom g) = Lie.affineMap C.M φ.toAlgHom (πΩ g) := by
  change (_ ≫ g) ≫ _ = _ ≫ g ≫ _
  rw [Category.assoc]

omit [IsAffineHom a.cover.X.hom] [LocallyOfFiniteType a.cover.X.hom] in
private theorem smul_point (σ : Gal(K/F)) (g : Points K a.cover) :
    πK (σ • g) = σ • πK g := by
  change (_ ≫ g) ≫ _ = _ ≫ g ≫ _
  rw [Category.assoc]

private theorem cancel {G : Type*} [Group G] (m g s t y : G)
    (he : g * t⁻¹ = m * y * m⁻¹) (hc : m * s⁻¹ ∈ Subgroup.center G) :
    g⁻¹ * m * y * (t⁻¹ * s)⁻¹ = m * s⁻¹ := by
  have h := Subgroup.mem_center_iff.mp hc t
  calc
    _ = g⁻¹ * (m * y * m⁻¹) * (m * s⁻¹) * t := by group
    _ = m * s⁻¹ := by rw [← he, mul_assoc _ (m * s⁻¹), ← h]; group

/-- The corrected products project to the same central point for all the
local bases, and the chosen Weyl elements give the Galois rule for the values. -/
theorem products :
    ∃ w : Gal(K/F) → (P).rootDatum.weylGroup,
      (∀ σ i, L.values R ((w σ).val.indexEquiv ((d.galoisAction σ).indexEquiv i)) =
        Units.map σ.toMonoidHom (L.values R i)) ∧
      ∀ n, IsCanonicalTitsSection P n → ∀ σ,
        πK (L.frame R * Splitting.factor d n (L.values R) (w σ) * (σ • L.frame R)⁻¹) =
          L.error σ := by
  have hA (i) : Units.map φ.symm.toRingEquiv.toMonoidHom (L.values R i) = R.z.value (L.M.e i) :=
    Units.ext (φ.symm_apply_apply _)
  choose w l hl hw hn using fun σ : Gal(K/F) => L.M.corrected (L.values R) R.z hA
    (R.w ((φ.trans σ).trans φ.symm))
  refine ⟨w, fun σ i => ?_, fun n h σ => ?_⟩
  · apply Units.ext
    change φ (R.z.value (L.M.e ((w σ).val.indexEquiv ((d.galoisAction σ).indexEquiv i))) : Ω) =
      σ (φ (R.z.value (L.M.e i) : Ω))
    rw [hw, L.galois]
    exact (congrArg φ (R.values ((φ.trans σ).trans φ.symm) (L.M.e i)).symm).trans
      (φ.apply_symm_apply _)
  · have he := L.points (Splitting.corrected P n (L.values R) (w σ))
    rw [hn σ n h, ← R.correction _ _ (hl σ), map_mul, map_inv, comp_smul,
      map_mul, map_mul, map_inv] at he
    have hc := L.central σ
    rw [map_mul, map_inv, smul_point] at hc
    rw [frame, smul_mul', smul_inv', map_mul, map_mul, map_mul, map_inv, map_point,
      map_inv, map_mul, map_inv, smul_point, smul_point, map_point, error, map_mul,
      map_inv, smul_point]
    exact cancel _ _ _ _ _ he hc

end CoverAlignment
end LocalLieFamily
end Langlands.Endoscopy.Weighted
