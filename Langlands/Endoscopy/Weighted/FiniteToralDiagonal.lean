import Langlands.Endoscopy.Weighted.ToralUnramifiedTransport
import Langlands.Endoscopy.Weighted.FiniteIntegralCosets
import Langlands.Endoscopy.Weighted.UnramifiedStage
import Langlands.Endoscopy.Weighted.DiagonalCentralizer
import Langlands.Endoscopy.Weighted.ToralChartVector

/-! # Integral diagonalization from finite unramified diagonalizers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open GroupScheme.GaloisPointComparison Langlands.LocalGalois.Separable GeometricLie RationalLie
open PrimeDescent ClassFieldTheory.Local UnramifiedUnitLangProof
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 14000

attribute [local instance] actualDescentPointTop descentPointGroup
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "L" => inertiaFixedField F
local notation "Ω" => SeparableClosure F

namespace GeometricLie
variable {G : GroupScheme (Spec (CommRingCat.of F))}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem towerPoint_val (E : IntermediateField F Ω) (g : rationalPoints (baseChanged F E G)) :
    towerPoint Ω G g = G.affinePointMap (CommAlgCat.ofHom E.val) (baseChangeCoeffEquiv F E G g) := by
  have he : overField E G g = baseChangeCoeffEquiv F E G g := by
    change Lie.affineBaseChangeEquiv F E G E (AffineWeil.sectionsCoeffEquiv E _ g) = _
    apply Over.OverMorphism.ext
    rw [Lie.affineBaseChangeEquiv_left, AffineWeil.sectionsCoeffEquiv_left, baseChangeCoeffEquiv_left]
  rw [← he]
  rfl

/-- An integral point over a finite unramified stage has the same geometric
image as an integral point over the maximal unramified extension. -/
theorem lift_integral_towerPoint [IsAffine G.X.left] (M : IntegralModel ↥𝒪[F] F G)
    (P : UnramifiedStage F) {k : rationalPoints (baseChanged F P.K G)}
    (hk : k ∈ (M.baseChangeValued P.K).integralPoints) :
    ∃ l : rationalPoints (baseChanged F (L) G), l ∈ M.baseChangeUnramified.integralPoints ∧
      towerPoint Ω G l = towerPoint Ω G k := by
  let p := baseChangeCoeffEquiv F P.K G k
  have hi : M.HasIntegralCoordinates P.K p := by
    rw [← FiniteIntegralCosets.integral_iff]
    unfold p
    rwa [MulEquiv.symm_apply_apply]
  have hu : towerPoint Ω G k ∈ unramifiedUnit M := by
    rw [mem_unramifiedUnit_iff, towerPoint_val]
    exact ⟨(hasIntegralCoordinates_affinePointMap_iff M P.K p).mpr hi,
      fun a => P.le_inertia (definedOver_affinePointMap P.K p a)⟩
  obtain ⟨l, hl, he⟩ := Subgroup.mem_map.mp hu
  exact ⟨l, hl, (towerPoint_val (L) l).trans he⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem discriminant_of_geometricConjugate [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {x y : Space G} (h : GeometricConjugate x y) : lieDiscriminant F y = lieDiscriminant F x := by
  obtain ⟨g, hg⟩ := h
  apply (algebraMap F Ω).injective
  rw [← discriminant_extend, ← discriminant_extend]
  change lieDiscriminant Ω (extend Ω G y).val = lieDiscriminant Ω (extend Ω G x).val
  rw [← hg]
  exact discriminant_adjoint G Ω g _

end GeometricLie

namespace LocalLevi
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {Z : ToralPoint D (SeparableClosure F)}
    {x y : Space C.M}
local notation "M₀" => baseChanged F (L) C.M
private local instance affine {K : Type u} [Field K] [Algebra F K] :
    IsAffineHom (baseChanged F K C.M).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd C.M.X.hom (baseMap F K)))

/-- The geometric diagonalization occurs over a finite unramified extension
that splits the pinned torus. -/
def FiniteDiagonalization (C : LocalLevi π ρ S) (x : Space C.M) (Z : ToralPoint D Ω) : Prop :=
  ∃ P : UnramifiedStage F,
    IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap F P.K)).obj C.P.torus.toGrp) ∧
    ∃ g : rationalPoints (baseChanged F P.K C.M), C.Diagonalizes x Z (towerPoint Ω C.M g)

namespace ToralModel
variable (A : C.ToralModel)

/-- A finite diagonalizer can be improved to an integral one at unit
discriminant. Its target over the maximal unramified field agrees with any
other diagonalization with the same toral coordinates. -/
theorem diagonalization_of_finite (hr : ToralRegular Z)
    {g : rationalPoints M₀} (hg : C.Diagonalizes x Z (towerPoint Ω C.M g))
    (hy : y ∈ RationalLie.lattice A.levi) (hu : FML.ord F (lieDiscriminant F y) = 0)
    (hd : C.FiniteDiagonalization y Z) :
    A.IntegralDiagonalization y (g • RationalLie.extend (L) x) ∧ IntegralCompactSubgroups A.levi y := by
  obtain ⟨P, hs, f, hf⟩ := hd
  let : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation P.K) :=
    { val_isEquiv_comap := by
        intro a b
        change ValuativeRel.valuation F a ≤ ValuativeRel.valuation F b ↔
          ValuativeRel.valuation P.K (algebraMap F P.K a) ≤
            ValuativeRel.valuation P.K (algebraMap F P.K b)
        simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle] }
  have ht := hf.centralizer hr
  refine ⟨?_, A.compact_le hy hu f hs ht (spectralFiniteExtension_algebraMap_continuous F P.K)⟩
  obtain ⟨k, hk, he⟩ := A.improve_levi hy hu f hs ht
  obtain ⟨l, hl, hlk⟩ := lift_integral_towerPoint A.levi P hk
  refine ⟨l, hl, ?_⟩
  apply Lie.lieKernelMapLinear_base_injective (L) Ω M₀
  apply (Lie.kernelBaseChangeLinearEquiv F (L) C.M Ω).injective
  change Lie.kernelBaseChangeLinearEquiv F (L) C.M Ω
    (GeometricLie.extend Ω M₀ (l • RationalLie.extend (L) y)).val =
    Lie.kernelBaseChangeLinearEquiv F (L) C.M Ω
    (GeometricLie.extend Ω M₀ (g • RationalLie.extend (L) x)).val
  rw [towerPoint_smul, towerPoint_smul, hlk, ← towerPoint_smul, he, towerPoint_smul]
  exact (diagonalizes_iff.mp hf).trans (diagonalizes_iff.mp hg).symm

/-- The finite diagonalization condition on integral representatives supplies
both integral transitivity and the bounds on their stabilizers. -/
theorem integralOrbit_of_finite (hr : ToralRegular Z) (hu : FML.ord F (lieDiscriminant F x) = 0)
    {g : rationalPoints M₀} (hg : C.Diagonalizes x Z (towerPoint Ω C.M g))
    (hz : g • RationalLie.extend (L) x ∈ unramifiedLattice A.levi)
    (hd : ∀ σ : (L) ≃ₐ[F] (L), g * (rationalConjugate F (L) C.M σ g)⁻¹ ∈
      A.levi.baseChangeUnramified.integralPoints)
    (hfin : ∀ y : Space C.M, GeometricConjugate x y → y ∈ RationalLie.lattice A.levi →
      C.FiniteDiagonalization y Z) : IntegralOrbit A.levi x := by
  apply A.integralOrbit_of_diagonalization (hg.centralizer hr) hz g rfl hd
  intro y hy hi
  exact A.diagonalization_of_finite hr hg hi (by rw [discriminant_of_geometricConjugate hy, hu])
    (hfin y hy hi)

end ToralModel
end LocalLevi
end Langlands.Endoscopy.Weighted
