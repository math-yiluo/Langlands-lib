import Langlands.Endoscopy.Weighted.FacetLeviCells
import Mathlib.MeasureTheory.Group.ModularCharacter
import Langlands.Endoscopy.Weighted.FacetMovedIntegral

/-! # Proof of the cell expansion of a parabolic orbital integral

The theorem `cellExpansion` proves `CellExpansionStatement` (Waldspurger 2009, §6.9, proof of
Proposition 6.9, formula (14)). It expands the orbital integral over the cells with
`Inherited.Parabolic.integral_eq_sum_cells`, then rewrites each cell term with Fubini's theorem
and the change of variables `y = n x n⁻¹`, for `n` the integral representative of the cell. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open ActionOrbital
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

namespace CellExpansion

section Haar

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] (dg : Measure G)
  [dg.IsHaarMeasure] [dg.InnerRegular]

open private Langlands.Endoscopy.Weighted.Facet.right_integral Langlands.Endoscopy.Weighted.Facet.conjugate_integral from
  Langlands.Endoscopy.Weighted.FacetMovedIntegral

/-- Right translation by a point of an open subgroup of mass one preserves a Haar measure:
the modular character is trivial at that point. -/
theorem integral_mul_right (K : Subgroup G) (ho : IsOpen (K : Set G))
    (hm : dg (K : Set G) = 1) {n : G} (hn : n ∈ K) (f : G → ℂ) :
    (∫ x, f (x * n) ∂dg) = ∫ x, f x ∂dg :=
  Langlands.Endoscopy.Weighted.Facet.right_integral dg K ho hm hn f

/-- Change of variables `y = n x n⁻¹` between integrals over two open subgroups `A` and
`B = n A n⁻¹`, for `n` in an open subgroup of mass one. -/
theorem setIntegral_conj (K : Subgroup G) (ho : IsOpen (K : Set G))
    (hm : dg (K : Set G) = 1) {n : G} (hn : n ∈ K)
    {A B : Subgroup G} (hA : IsOpen (A : Set G)) (hB : IsOpen (B : Set G))
    (hc : ∀ y, y ∈ B ↔ n⁻¹ * y * n ∈ A) (f g : G → ℂ)
    (hf : ∀ y ∈ B, f (n⁻¹ * y * n) = g y) :
    (∫ x in (A : Set G), f x ∂dg) = ∫ y in (B : Set G), g y ∂dg :=
  Langlands.Endoscopy.Weighted.Facet.conjugate_integral dg K ho hm hn hA hB hc f g hf

end Haar

section Fubini

variable {X₁ X₂ X₃ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃]

/-- Fubini's theorem on a triple product `m₁ × (m₂ × m₃)`, integrating over the third factor
last and over the second factor first. -/
theorem integral_prod_rotate (m₁ : Measure X₁) (m₂ : Measure X₂) (m₃ : Measure X₃)
    [SFinite m₁] [SFinite m₂] [SFinite m₃] (f : X₁ × X₂ × X₃ → ℂ)
    (hf : Integrable f (m₁.prod (m₂.prod m₃))) :
    ∫ p, f p ∂(m₁.prod (m₂.prod m₃)) = ∫ c, ∫ a, ∫ b, f (a, b, c) ∂m₂ ∂m₁ ∂m₃ := by
  let e : X₃ × X₁ × X₂ ≃ᵐ X₁ × X₂ × X₃ :=
    MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e (m₃.prod (m₁.prod m₂)) (m₁.prod (m₂.prod m₃)) :=
    (measurePreserving_prodAssoc m₁ m₂ m₃).comp Measure.measurePreserving_swap
  have hg : Integrable (f ∘ e) (m₃.prod (m₁.prod m₂)) :=
    (he.integrable_comp hf.aestronglyMeasurable).mpr hf
  rw [← he.integral_comp' f, integral_prod (fun q => f (e q)) hg]
  refine integral_congr_ae ?_
  filter_upwards [hg.prod_right_ae] with c hc
  exact integral_prod _ hc

end Fubini

end CellExpansion

open CellExpansion

section Instances

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
private local instance pt : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance ms : MeasurableSpace (rationalPoints G) := borel _
private local instance bs : BorelSpace (rationalPoints G) := ⟨rfl⟩
private local instance tg [LocallyOfFiniteType G.X.hom] : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G
private local instance qm [LocallyOfFiniteType G.X.hom] (H : Subgroup (rationalPoints G)) :
    MeasurableSpace (LeftQuotient H) := borel _
private local instance qb [LocallyOfFiniteType G.X.hom] (H : Subgroup (rationalPoints G)) :
    BorelSpace (LeftQuotient H) := ⟨rfl⟩

/-- **The cell expansion of a parabolic orbital integral** (Waldspurger 2009, §6.9, (14), by the
computation of the proof of Lemma 5.3). -/
theorem cellExpansion : CellExpansionStatement.{i,x,y,r,u,w} := by
  intro D I R R₀ S T q k _ _ F _ _ _ _ A B P V _ _ _ e W t₀ t v₀ v d Y Y₀ Z Z₀ U₀ J U i nb a r
    hC z _ hz hL m mL du _ φ Φ hΦ χ hχ hint
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have := rationalPoint_t2Space F Y.C.G
  have := rationalPoint_locallyCompactSpace F Y.C.G
  have := rationalPoint_secondCountableTopology F Y.C.G
  have := rationalPoint_t2Space F J.L.G
  have := rationalPoint_locallyCompactSpace F J.L.G
  have := rationalPoint_secondCountableTopology F J.L.G
  have := rationalPoint_t2Space F J.U
  have := rationalPoint_locallyCompactSpace F J.U
  have := rationalPoint_secondCountableTopology F J.U
  -- the stabilizer measures of `z` in `L` and in `G` correspond
  have hH := (RationalLie.stabilizerStatement Y.C.G (Lie.targetMapLinear Y.i F z)).1
  have : LocallyCompactSpace (stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z)) :=
    hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology
      (stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z)) :=
    hH.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  have hmp := measurePreserving_of_largestCompact (J.centralizerEquiv z hz) mL.dt m.dt
    mL.standard m.standard
  have hm : mL.dt = m.dt.map (J.centralizerEquiv z hz).symm := by
    rw [← hmp.map_eq, Measure.map_map (show Continuous (J.centralizerEquiv z hz).symm from
      (J.centralizerEquiv z hz).symm.continuous).measurable hmp.measurable]
    have he : (J.centralizerEquiv z hz).symm ∘ (J.centralizerEquiv z hz) = id :=
      funext (J.centralizerEquiv z hz).symm_apply_apply
    rw [he, Measure.map_id]
  -- σ-finiteness of the measures of one cell
  have : LocallyCompactSpace (LeftQuotient (J.centralizer z)) :=
    leftQuotient_locallyCompactSpace _
  have : SecondCountableTopology (LeftQuotient (J.centralizer z)) :=
    Topology.IsOpenQuotientMap.secondCountableTopology (leftQuotient_isOpenQuotientMap _)
  have : mL.ν.Regular := mL.compatible.regular
  have : (RationalLie.groupHaar Y.base.model).InnerRegular := by
    unfold RationalLie.groupHaar
    infer_instance
  -- the expansion over the cells
  have hsum := J.integral_eq_sum_cells z hz m mL hm du i hC _ hint
  unfold Inherited.Parabolic.orbitIntegral
  dsimp only
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  -- one cell: Fubini's theorem and the change of variables `y = n x n⁻¹`
  have hcell := J.integrable_cell z hz m mL hm du (r c).moved (hC.2 c) (r c).n hint
  have hK : ∀ y, y ∈ (r c).moved.compact.K ↔ (r c).n⁻¹ * y * (r c).n ∈ U.compact.K :=
    U.mem_conjugate (r c).moved (r c).graded.carries
  have hI : ∫ p, (fun q => orbitFunction (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z)
          (Y.f.inflate (U.compact.range_eq d) φ) q * (J.orbitWeight z hz hL q : ℂ) *
            J.orbitDescend z hz Φ hΦ q)
          (J.orbitPoint z (J.unipotent p.2.1 * p.2.2 * (r c).n) p.1)
        ∂(mL.ν.prod (du.prod ((RationalLie.groupHaar Y.base.model).restrict
          ((r c).moved.compact.K : Set (rationalPoints Y.C.G))))) =
      ∫ x in (U.compact.K : Set (rationalPoints Y.C.G)),
        ∫ a, ∫ b, J.test z (Y.f.inflate (U.compact.range_eq d) φ)
            (J.unipotent b * (r c).n * x) a *
          J.weight z hL (J.unipotent b * (r c).n * x) a * χ c (J.heightVector ((r c).n * x))
          ∂du ∂mL.ν ∂(RationalLie.groupHaar Y.base.model) := by
    rw [integral_prod_rotate _ _ _ _ hcell]
    symm
    refine setIntegral_conj (RationalLie.groupHaar Y.base.model) Y.base.model.integralPoints
      Y.base.model.isOpen_integralPoints_localField (RationalLie.groupHaar_self _)
      (r c).integral U.compact.isOpen (r c).moved.compact.isOpen hK _ _ ?_
    intro y hy
    have hx : (r c).n⁻¹ * y * (r c).n ∈ U.compact.K := (hK y).mp hy
    have hny : (r c).n * ((r c).n⁻¹ * y * (r c).n) = y * (r c).n := by group
    refine integral_congr_ae (Filter.Eventually.of_forall fun a' => ?_)
    induction a' using Quotient.inductionOn with
    | h l =>
      refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
      have hg : J.unipotent b * (r c).n * ((r c).n⁻¹ * y * (r c).n) =
          J.unipotent b * y * (r c).n := by group
      have hpt : (J.unipotent b * y * (r c).n)⁻¹ •
            Lie.targetMapLinear J.l F (l⁻¹ • J.point z) =
          (rationalPoints.map J.l l * (J.unipotent b * y * (r c).n))⁻¹ •
            Lie.targetMapLinear Y.i F z := by
        rw [GeometricLie.target_smul, map_inv, J.map_point]
        simp only [mul_inv_rev, mul_smul]
      have hΦ' : χ c (J.heightVector ((r c).n * ((r c).n⁻¹ * y * (r c).n))) =
          Φ (rationalPoints.map J.l l * (J.unipotent b * y * (r c).n)) := by
        rw [← hχ c _ hx, hny, ← hΦ l b (y * (r c).n)]
        simp only [mul_assoc]
      show J.test z _ _ _ * _ * _ = _
      rw [hg, hΦ']
      dsimp only
      rw [J.orbitPoint_mk, leftQuotientMap_apply, J.orbitWeight_mk z hz hL, J.weight_mk]
      congr 1
      · congr 1
        exact congrArg (Y.f.inflate (U.compact.range_eq d) φ) hpt
  unfold Inherited.Parabolic.integral
  dsimp only
  rw [hI, Complex.real_smul]
  push_cast
  ring

end Instances

end Langlands.Endoscopy.Weighted.Facet
