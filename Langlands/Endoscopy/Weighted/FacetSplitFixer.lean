import Langlands.Endoscopy.Weighted.FacetTameSplitFullLattice
import Langlands.Endoscopy.Weighted.FacetKPAssembly
import Langlands.Endoscopy.Weighted.FacetFixesRationalProof

/-! # Descent of a bounded point stabilizer using only the split Lie filtration -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GradedNilpotent
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Geometry.Building Langlands.LocalField
open Langlands.GroupScheme.GaloisPointComparison
open Langlands.Geometry.Building.ParahoricBuildingData.LieFiltrationData
open scoped CategoryTheory.MonObj RationalLie ValuativeRel GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

section Embedding

variable {F l K : Type u} [Field F] [Field l] [Algebra F l] [Field K] [Algebra F K]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]

/-- A rational element acts compatibly on the Lie algebra after two changes of field. -/
theorem lieAlongEmbedding_adjoint [ValuativeRel l] (j : l →ₐ[F] K) (g : rationalPoints G)
    (Y : GenericLie 𝒪[l] (baseChanged F l G)) :
    lieAlongEmbedding G j (GenericLie.adjoint 𝒪[l] (rationalExtend F l G g) Y) =
      adjoint G K (Lie.affineMap G (Algebra.ofId F K) (AffineWeil.sectionsCoeffEquiv F G g))
        (lieAlongEmbedding G j Y) := by
  have hg : Lie.affineBaseChangeEquiv F l G l
      (AffineWeil.sectionsCoeffEquiv l (baseChanged F l G) (rationalExtend F l G g)) =
        Lie.affineMap G (Algebra.ofId F l) (AffineWeil.sectionsCoeffEquiv F G g) := by
    apply Over.OverMorphism.ext
    rw [Lie.affineBaseChangeEquiv_left, AffineWeil.sectionsCoeffEquiv_left, rationalExtend_fst]
    change baseMap F l ≫ g.left = baseMap F l ≫ (AffineWeil.sectionsCoeffEquiv F G g).left
    rw [AffineWeil.sectionsCoeffEquiv_left]
  change lieKernelMapLinear G j (Lie.kernelBaseChangeLinearEquiv F l G l
    (adjoint (baseChanged F l G) l (AffineWeil.sectionsCoeffEquiv l (baseChanged F l G)
      (rationalExtend F l G g)) Y)) = _
  rw [Lie.kernelBaseChangeLinearEquiv_adjoint, hg, adjoint_naturality, ← Lie.affineMap_comp,
      show j.comp (Algebra.ofId F l) = Algebra.ofId F K from AlgHom.ext j.commutes]
  rfl

end Embedding

section Descent

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ}
  {l : Type u} [Field l] [ValuativeRel l]
  [Algebra F l] (j : l →ₐ[F] SeparableClosure F)

/-- To test a rational fixer one can restrict the geometric filtration to the
image of the Lie algebra over an intermediate field. -/
theorem Chart.fixes_iff_alongEmbedding
    (hN : WaldspurgerGood N (ringChar k)) (hrank : Module.finrank ℤ D.X ≤ N)
    (hw : C.NormalizedBy w) (ht : C.Realizes t) (hv : t.Position v) (g : rationalPoints C.G) :
    C.Fixes v g ↔ valuationHeight C.G g = 0 ∧
      ∀ (d : ℚ) (Y : GenericLie 𝒪[l] (baseChanged F l C.G)),
        C.splitBound v d (lieAlongEmbedding C.G j
          (GenericLie.adjoint 𝒪[l] (rationalExtend F l C.G g) Y)) ↔
        C.splitBound v d (lieAlongEmbedding C.G j Y) := by
  constructor
  · intro hg
    refine ⟨hg.1, fun d Y => ?_⟩
    rw [lieAlongEmbedding_adjoint]
    exact hg.2 d _
  · rintro ⟨hzero, h⟩
    refine (FixesRational.fixesRational hN hrank hw ht hv g).mpr ⟨hzero, fun d X => ?_⟩
    have hX := h d (GenericLie.baseChangeMap 𝒪[F] 𝒪[l] l C.G
      ((GenericLie.equiv 𝒪[F] C.G).symm X))
    rw [lieAlongEmbedding_adjoint, lieAlongEmbedding_baseChangeMap] at hX
    rw [C.extend_smul]
    exact hX

variable [TopologicalSpace l] [IsNonarchimedeanLocalField l]
  (𝔅 : KPBuildingAssignment.{u}) (hV : 𝔅.IsValid)
  (hU : ∀ (F' : Type u) [Field F'] [ValuativeRel F'] [TopologicalSpace F']
    [IsNonarchimedeanLocalField F'] (G' : GroupScheme (Spec (CommRingCat.of F')))
    [IsAffineHom G'.X.hom] (hG' : IsConnectedReductive G'),
    (𝔅.datum F' G' hG').SatisfiesUnramifiedDescent)

local notation "Bd" => 𝔅.datum l (baseChanged F l C.G)
  (isConnectedReductive_baseChanged F l C.G C.redG)

/-- Full comparison at a point over the intermediate field. The chart
depth is measured over `F` and the building depth is scaled by `e`. -/
def Chart.SplitLatticesAt (C : Chart R P) (v : ToralPoint D ℚ) (j : l →ₐ[F] SeparableClosure F)
    (e : ℕ) {Dₗ : KPBuildingDatum (baseChanged F l C.G)}
    {hP : Dₗ.base.SatisfiesApartmentAxioms}
    (hL : (kpLieFiltration Dₗ hP).IsAdjointCompatible) (y : Dₗ.base.ReducedBuilding) : Prop :=
  ∀ (d : ℚ) (Y : GenericLie 𝒪[l] (baseChanged F l C.G)),
    C.splitBound v d (lieAlongEmbedding C.G j Y) ↔
      Y ∈ (kpLieFiltration Dₗ hP).lieFiltrationOnBuilding hL y ((e : ℝ) * (d : ℝ))

include hV hU in
/-- The split lattice comparison at an embedded point determines the entire
bounded stabilizer of the original point. -/
theorem Chart.fixes_iff_of_splitLattices
    (hN : WaldspurgerGood N (ringChar k)) (hrank : Module.finrank ℤ D.X ≤ N)
    (hw : C.NormalizedBy w) (ht : C.Realizes t) (hv : t.Position v)
    {e : ℕ} (he : e ≠ 0)
    {ρ : (l ≃ₐ[F] l) →* Equiv.Perm (𝔅.baseChangeBuilding F l C.G C.redG)}
    {emb : 𝔅.building F C.G C.redG → 𝔅.baseChangeBuilding F l C.G C.redG}
    (hemb : 𝔅.IsTameDescentEmbedding F l C.G C.redG e ρ emb)
    {hP : (Bd).base.SatisfiesApartmentAxioms}
    {hL : (kpLieFiltration Bd hP).IsAdjointCompatible}
    {z : 𝔅.building F C.G C.redG}
    (hlat : C.SplitLatticesAt v j e hL (emb z))
    (g : rationalPoints C.G) :
    C.Fixes v g ↔ g ∈ (𝔅.buildingData F C.G C.redG).compactStabilizer z := by
  unfold Chart.SplitLatticesAt at hlat
  rw [Chart.fixes_iff_alongEmbedding j hN hrank hw ht hv g,
    ValuationBuildingData.mem_compactStabilizer, ← FixerTopology.valuationHeight_eq_zero_iff]
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
  · apply hemb.injective
    rw [hemb.equivariant]
    apply kpLatticePoint 𝔅 hV hU l (baseChanged F l C.G)
      (isConnectedReductive_baseChanged F l C.G C.redG) hP hL
    intro q
    have hq : (q : ℝ) = (e : ℝ) * (((q / e : ℚ)) : ℝ) := by
      have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he
      push_cast
      field_simp
    rw [← map_adjoint_lieFiltrationOnBuilding, hq]
    refine Submodule.ext fun Y => ?_
    rw [mem_map_genericAdjoint, ← hlat, ← hlat]
    have hY := h (q / e) (GenericLie.adjoint 𝒪[l] (rationalExtend F l C.G g)⁻¹ Y)
    rw [genericAdjoint_apply_inv] at hY
    exact hY.symm
  · intro d Y
    rw [hlat, hlat]
    have hx := map_adjoint_lieFiltrationOnBuilding hL (rationalExtend F l C.G g)
      (emb z) ((e : ℝ) * (d : ℝ))
    rw [← hemb.equivariant, h] at hx
    constructor
    · intro hm
      rw [← hx, mem_map_genericAdjoint, genericAdjoint_inv_apply] at hm
      exact hm
    · intro hm
      rw [← hx]
      exact Submodule.mem_map_of_mem hm

end Descent

end Langlands.Endoscopy.Weighted.Facet
