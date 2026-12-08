import Langlands.Geometry.Building.MoyPrasadInstability.ProjectedOrbit
import Langlands.BruhatTits.IntegralModels.SpecialFibre
import Langlands.GroupScheme.HomScheme.HenselianSplitSourceLifting
import Langlands.GroupScheme.Rational.SplitUnipotentQuotientHomLift
import Langlands.GroupScheme.Rational.SplitUnipotentStableVectorProof

/-! # Lifting a positive-weight Moy–Prasad grade -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.GroupScheme.IntegralModel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [IsLocalRing R] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] {M N : IntegralModel R K G} [LocallyOfFiniteType N.group.X.hom]

local notation "k" => IsLocalRing.ResidueField R

private local instance : IsAffine M.specialFibre.X.left :=
  isAffine_of_isAffineHom M.specialFibre.X.hom

/-- Removing the nonpositive integral weights leaves the same projected
reduction when their projected Laurent coefficients vanish. -/
theorem exists_positive_lieMap_of_projected_laurent_coefficients
    (a : AutomorphicAction M.group N.group)
    (ha : ∀ (T : Over (Spec (CommRingCat.of K))) (g z : T ⟶ G.X),
      a.act (M.genericPointsEquiv T g) (N.genericPointsEquiv T z) =
        N.genericPointsEquiv T (g * z * g⁻¹))
    (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ M.group) (X : N.LieModule)
    {d : ℕ} (c : Lie.FiniteCoordinates N.specialFibre d) {V : Submodule k (Fin d → k)}
    (q : MatrixRepresentation.QuotientRepresentation
      ((a.baseChange (residueBaseMap R)).finiteRepresentation c) V)
    (hX : let A := LaurentPolynomial k
      let t : Lie.AffinePoints (Gm (Spec (CommRingCat.of k))).toGrp A :=
        Dynamic.CocharacterWeights.laurentGmPoint k
      let g := t ≫ (Dynamic.baseChangeCocharacter (residueBaseMap R) χ).hom.hom
      ∀ i j, j ≤ 0 →
        (q.representation.affineAction (CommAlgCat.of (CommRingCat.of k) A) g
          (fun i => LaurentPolynomial.C ((q.projection *ᵥ N.lieCoordinateReduction c X) i)) i :
            LaurentPolynomial k).coeff j = 0) :
    ∃ Y : N.LieModule,
      q.projection *ᵥ N.lieCoordinateReduction c Y =
        q.projection *ᵥ N.lieCoordinateReduction c X ∧
      GenericLie.equiv R G (N.lieMap Y) ∈
        ⨆ j : ℕ, weightSpace (Dynamic.baseChangeCocharacter (Spec.algebraMap R K) χ ≫ M.genericIso.hom)
          (Gm.powerHom (Spec (CommRingCat.of K)) ((j : ℤ) + 1)) := by
  classical
  let w := a.cocharacterCoefficients χ X
  let positive := w.support.filter fun m => 0 < m PUnit.unit
  let Y : N.LieModule := ∑ m ∈ positive, w m
  let proj : N.LieModule →+ (Fin q.dimension → k) :=
    q.projection.mulVecLin.toAddMonoidHom.comp (N.lieCoordinateReduction c).toAddMonoidHom
  have hw : ∑ m ∈ w.support, w m = X := a.cocharacterCoefficients_sum χ X
  have hnonpos (m : PUnit.{u + 1} → ℤ) (hm : m PUnit.unit ≤ 0) : proj (w m) = 0 := by
    funext i
    have he := projected_lieReduction_laurent_coefficient a χ X c q k i (m PUnit.unit)
    dsimp only at he
    have hz := hX i (m PUnit.unit) hm
    have ht : (fun _ : PUnit.{u + 1} => m PUnit.unit) = m := funext fun v => by cases v; rfl
    rw [ht, Algebra.algebraMap_self_apply] at he
    change (proj (w m)) i = 0
    exact he.symm.trans hz
  refine ⟨Y, ?_, ?_⟩
  · change proj (∑ m ∈ positive, w m) = proj X
    rw [← hw, map_sum proj, map_sum proj]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro m hm hn
    exact hnonpos m (le_of_not_gt fun hpos => hn (Finset.mem_filter.mpr ⟨hm, hpos⟩))
  · let f : N.LieModule →+ Additive (lieKernel G K) :=
      (GenericLie.equiv R G).toLinearMap.toAddMonoidHom.comp N.lieMap.toAddMonoidHom
    change f (∑ m ∈ positive, w m) ∈ _
    rw [map_sum f]
    apply Submodule.sum_mem
    intro m hm
    have hp : 0 < m PUnit.unit := (Finset.mem_filter.1 hm).2
    let j := (m PUnit.unit).toNat - 1
    have hj : (j : ℤ) + 1 = m PUnit.unit := by dsimp only [j]; omega
    apply Submodule.mem_iSup_of_mem j
    rw [hj]
    have h := a.cocharacterCoefficients_mem χ X (m PUnit.unit)
    have ht : (fun _ : PUnit.{u + 1} => m PUnit.unit) = m := funext fun v => by cases v; rfl
    rw [ht] at h
    exact lieMap_mem_weightSpace M N a ha χ _ (w m) h

end Langlands.GroupScheme.IntegralModel

namespace Langlands.BruhatTits.IntegralModels.SpecialFibreQuotientData

open Langlands.GroupScheme

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [HenselianLocalRing R] [PerfectField (IsLocalRing.ResidueField R)]
  {G : GroupScheme (Spec (CommRingCat.of K))}
  {D : RelativeComponentModelData R K G} (Q : SpecialFibreQuotientData D)

local notation "k" => IsLocalRing.ResidueField R

/-- Lift a cocharacter of the represented reductive quotient through its
unipotent radical and then through the Henselian integral model. -/
theorem exists_integral_cocharacter_comp_projection (hQ : Q.IsReductiveQuotient)
    (hD : D.neutral.IsSmooth) (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ Q.quotient) :
    ∃ χR : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ D.neutral.group,
      Dynamic.baseChangeCocharacter (IntegralModel.residueBaseMap R) χR ≫ Q.projection = χ := by
  let : Smooth Q.radical.X.hom := hQ.1.smooth
  let : ConnectedSpace Q.radical.X.left := hQ.1.connectedSpace
  let : IsClosedImmersion Q.radicalInclusion.hom.hom.left := hQ.1.isClosedSubgroup
  let : Mono Q.radicalInclusion.hom.hom := Over.mono_of_mono_left _
  let : IsAffineHom Q.radical.X.hom := by
    rw [← Over.w Q.radicalInclusion.hom.hom]
    infer_instance
  obtain ⟨χ₀, hχ₀⟩ := exists_cocharacter_lift_of_perfectField_unipotent_kernel
    Q.radicalInclusion Q.projection hQ.2.1 hQ.1.isUnipotent
    RelativeRoot.splitUnipotentStableVectorSubgroup χ
  let : Smooth D.neutral.group.X.hom := hD
  have hsurj : Function.Surjective (algebraMap R k) := IsLocalRing.residue_surjective
  have hlift (b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
      (h : Spec.algebraMap R k = b)
      (ψ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ (GroupScheme.baseChange b).obj D.neutral.group) :
      ∃ χR : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ D.neutral.group,
        Dynamic.baseChangeCocharacter b χR = ψ := by
    subst b
    exact HomScheme.exists_cocharacter_baseChange_eq hsurj D.neutral.group ψ
  obtain ⟨χR, hχR⟩ := hlift _ IntegralModel.algebraBaseMap_residueField χ₀
  exact ⟨χR, by rw [hχR, hχ₀]⟩

end Langlands.BruhatTits.IntegralModels.SpecialFibreQuotientData
