import Langlands.Endoscopy.Weighted.RaoParabolic
import Langlands.Endoscopy.Weighted.OrbitCoordinates
import Langlands.GroupScheme.Dynamic.CocharacterWeightCriterion
import Langlands.GroupScheme.Lie.KernelTargetMaps
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup
import Langlands.Global.LocalModularCharacter.AdjointBound
import Langlands.Representation.Aubert.General.RationalReductiveUnimodularityProof
import Langlands.HarmonicAnalysis.HaarAbsoluteValueComparison
import Langlands.GroupScheme.Dynamic.SmoothOverRing
import Langlands.Representation.Aubert.General.RationalLeviUnimodularityReduction

/-! # The rational parabolic action on the orbit filtration: proof -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology Langlands.LocalField
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie NNReal
open scoped Langlands.Endoscopy.Weighted.RationalLie

namespace Langlands.Endoscopy.Weighted.Unramified

namespace RaoParabolic

section Weights

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}

/-- The sum of the weight spaces of the natural weights is the nonnegative step. -/
theorem iSup_natCast_weightSpace_eq_weightsFrom_zero [IsAffineHom G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) :
    (⨆ n : ℕ, weightSpace χ (Gm.powerHom _ (n : ℤ)) : Submodule k (RationalLie.Space G)) =
      RationalLie.weightsFrom χ 0 := by
  let f : ℤ → Submodule k (RationalLie.Space G) := fun m => weightSpace χ (Gm.powerHom _ m)
  change (⨆ n : ℕ, f n) = ⨆ m : ℤ, ⨆ (_ : 0 ≤ m), f m
  apply le_antisymm
  · refine iSup_le fun n => ?_
    have hn : (0 : ℤ) ≤ (n : ℤ) := by omega
    exact le_iSup₂_of_le (f := fun (m : ℤ) (_ : 0 ≤ m) => f m) (n : ℤ) hn le_rfl
  · refine iSup₂_le fun m hm => ?_
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    exact le_iSup (fun n : ℕ => f n) n

/-- On dual numbers over the base field, membership in a represented subgroup
detects the image of the differential. -/
theorem mem_range_targetMapLinear_iff [IsAffineHom G.X.hom]
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
    {j : H ⟶ G} {U : SubgroupFunctor G} (h : U.IsRepresentedBy j)
    (X : Additive (lieKernel G k)) :
    X ∈ LinearMap.range (Lie.targetMapLinear j k) ↔ X.toMul.val ∈ U.carrier _ := by
  have : Mono j.hom.hom := h.1
  rw [← h.2]
  constructor
  · rintro ⟨Y, rfl⟩
    exact ⟨Y.toMul.val, rfl⟩
  · intro hx
    obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp hx
    have hyk : y ∈ lieKernel H k :=
      mem_lieKernel_of_comp j y (by rw [hy]; exact X.toMul.property)
    refine ⟨Additive.ofMul ⟨y, hyk⟩, ?_⟩
    apply Additive.toMul.injective
    exact Subtype.ext hy

/-- The differential of the affine dynamic parabolic has image the nonnegative step. -/
theorem range_targetMapLinear_parabolicHom [IsAffine G.X.left] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    [IsAffineHom (Dynamic.Affine.parabolicScheme χ).X.hom] :
    LinearMap.range (Lie.targetMapLinear (Dynamic.Affine.parabolicHom χ) k) =
      RationalLie.weightsFrom χ 0 := by
  rw [← iSup_natCast_weightSpace_eq_weightsFrom_zero]
  ext Y
  rw [mem_range_targetMapLinear_iff (Dynamic.Affine.isRepresentedBy_parabolicHom χ)]
  exact (dynamicLie k G χ Y.toMul).2.1

end Weights

section Filtration

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}

open Dynamic.CocharacterWeights in
/-- A coordinate function of negative weight for the conjugation action of `χ`
vanishes at every point of the dynamic parabolic `P(χ)`. -/
theorem pointCoordinates_eq_zero_of_mem_parabolic [IsAffineHom G.X.hom] [IsAffine G.X.left]
    (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) {A : Type u} [CommRing A] [Algebra k A]
    {x : Lie.AffinePoints G A}
    (hx : x ∈ (Dynamic.parabolic χ).carrier (Over.mk (testMap (k := k) A)))
    {w : ℤ} (hw : w < 0) {c : CharacterUnits.Coord G}
    (hc : CoordinateWeights.IsEigenfunction (AutomorphicAction.conjugation χ)
      (Gm.powerHom _ w) c) :
    Lie.pointCoordinates G x c = 0 := by
  obtain ⟨b, hb⟩ := DynamicLie.chartCoordinates_surjective G c
  have hbw : DynamicLie.chartCoordinates G b ∈
      CoordinateWeights.weightSpace (AutomorphicAction.conjugation χ) (Gm.powerHom _ w) := by
    rw [hb]
    exact hc
  have hpair : latticePairing (Gm (Spec (CommRingCat.of k))) (Gm.powerHom _ w) (𝟙 _) = w := by
    rw [latticePairing_apply, Category.id_comp, Gm.powerHom_apply, gmEndEquiv_zsmul_id]
  have hcoeff := coeff_pointCoordinates_laurentOrbit χ (𝟙 _) x hbw w
  rw [hpair, ite_eq_left (rfl : w = w)] at hcoeff
  have hχ : CommGroupScheme.groupHom (𝟙 (Gm (Spec (CommRingCat.of k)))) ≫ χ = χ :=
    Category.id_comp χ
  rw [hχ] at hcoeff
  have h1 := pointRing_coeff_coaction χ x b w
  rw [hcoeff, hb] at h1
  rw [← h1]
  exact (DynamicLie.chart_mem_parabolic_iff χ x).mp hx b w hw

/-- Points of the dynamic parabolic `P(χ)` preserve every step of the weight filtration. -/
theorem adjoint_mem_weightsFrom_of_mem_parabolic [IsAffineHom G.X.hom] [IsAffine G.X.left]
    [Smooth G.X.hom] (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) {y : Lie.AffinePoints G k}
    (hy : y ∈ (Dynamic.parabolic χ).carrier
      (Over.mk (Dynamic.CocharacterWeights.testMap (k := k) k)))
    (N : ℤ) {X : RationalLie.Space G} (hX : X ∈ RationalLie.weightsFrom χ N) :
    adjoint G k y X ∈ RationalLie.weightsFrom χ N := by
  let c := Lie.finiteCoordinates G
  let qb := c.homogeneousBasis isSplitTorus_gm (AutomorphicAction.conjugation (𝟙 G)) χ
  have hχ : χ ≫ 𝟙 G = χ := Category.comp_id χ
  have key : RationalLie.weightsFrom χ N ≤
      (RationalLie.weightsFrom χ N).comap (adjoint G k y) := by
    refine iSup_le fun d => iSup_le fun hd Z hZ => ?_
    change adjoint G k y Z ∈ RationalLie.weightsFrom χ N
    have hZ' : Z ∈ weightSpace (χ ≫ 𝟙 G) (Gm.powerHom _ d) := by
      rw [hχ]
      exact hZ
    have hmem := RationalLie.Orbit.mem_of_coord (𝟙 G) c χ qb (N := N) (adjoint G k y Z) ?_
    · rwa [hχ] at hmem
    intro i m hm hmN
    have he := RationalLie.Orbit.eigen_coord (𝟙 G) c χ qb hZ' i hm
    have h0 := pointCoordinates_eq_zero_of_mem_parabolic χ hy (by omega : m - d < 0) he
    rw [RationalLie.Orbit.eval_coord_base] at h0
    simpa using h0
  exact key hX

end Filtration

section Action

variable {k : Type u} [Field k]

/-- The affine point of a rational point is its composite with the canonical test
isomorphism. -/
theorem sectionsCoeffEquiv_eq_comp {G : GroupScheme (Spec (CommRingCat.of k))}
    (x : rationalPoints G) :
    AffineWeil.sectionsCoeffEquiv k G x = (ringTestSelfIso k).hom ≫ x := by
  apply Over.OverMorphism.ext
  rw [AffineWeil.sectionsCoeffEquiv_left, Over.comp_left]
  exact (Category.id_comp _).symm

/-- Passing to affine points commutes with composition by a homomorphism. -/
theorem sectionsCoeffEquiv_comp {H G : GroupScheme (Spec (CommRingCat.of k))} (f : H ⟶ G)
    (x : rationalPoints H) :
    AffineWeil.sectionsCoeffEquiv k H x ≫ f.hom.hom =
      AffineWeil.sectionsCoeffEquiv k G (x ≫ f.hom.hom) := by
  rw [sectionsCoeffEquiv_eq_comp, sectionsCoeffEquiv_eq_comp, Category.assoc]

/-- The determinant of `Ad(g⁻¹)` is the inverse of the determinant of `Ad(g)`. -/
theorem det_adjoint_inv_mul (P : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom P.X.hom]
    (g : P.affinePoints (CommAlgCat.of k k)) :
    LinearMap.det (adjoint P k g⁻¹) * LinearMap.det (adjoint P k g) = 1 := by
  rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [Smooth G.X.hom]

/-- A rational point of the dynamic parabolic `P(χ)` preserves every step of the weight
filtration. -/
theorem smul_mem_weightsFrom (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    {r : rationalPoints G} (hr : r ∈ (Dynamic.parabolic χ).rationalPoints) (n : ℤ)
    {a : RationalLie.Space G} (ha : a ∈ RationalLie.weightsFrom χ n) :
    r • a ∈ RationalLie.weightsFrom χ n := by
  have hy := (Dynamic.parabolic χ).comp_mem (ringTestSelfIso k).hom hr
  rw [← sectionsCoeffEquiv_eq_comp] at hy
  exact adjoint_mem_weightsFrom_of_mem_parabolic χ hy n ha

/-- The inverse of a rational point of `P(χ)` maps every step of the weight filtration onto
itself. -/
theorem image_smul_weightsFrom (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (q : (Dynamic.parabolic χ).rationalPoints) (n : ℤ) :
    (fun a => q.val⁻¹ • a) '' (RationalLie.weightsFrom χ n : Set (RationalLie.Space G)) =
      RationalLie.weightsFrom χ n := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a, ha, rfl⟩
    exact smul_mem_weightsFrom χ ((Dynamic.parabolic χ).rationalPoints.inv_mem q.2) n ha
  · intro a ha
    exact ⟨q.val • a, smul_mem_weightsFrom χ q.2 n ha, inv_smul_smul q.val a⟩

end Action

section Modulus

open Aubert.General Aubert.General.RationalPointFamily

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Over a nonarchimedean local field, Mathlib's modular character of the `F`-points of a
smooth affine group at `g` is the normalized absolute value of the determinant of `Ad(g)`. -/
theorem affinePoints_modularCharacter_eq (P : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom] [IsAffineHom P.X.hom]
    (hP : Smooth P.X.hom) :
    letI : TopologicalSpace (P.affinePoints (CommAlgCat.of F F)) :=
      P.affinePointsTopologicalSpace (CommAlgCat.of F F)
    letI : IsTopologicalGroup (P.affinePoints (CommAlgCat.of F F)) :=
      P.affinePointsIsTopologicalGroup (CommAlgCat.of F F)
    ∀ [LocallyCompactSpace (P.affinePoints (CommAlgCat.of F F))]
      [T2Space (P.affinePoints (CommAlgCat.of F F))] (g : P.affinePoints (CommAlgCat.of F F)),
      (Measure.modularCharacter g : ℝ) =
        residueNormalizedAbsoluteValue F (LinearMap.det (adjoint P F g)) := by
  let _ : TopologicalSpace (P.affinePoints (CommAlgCat.of F F)) :=
    P.affinePointsTopologicalSpace (CommAlgCat.of F F)
  have _ : IsTopologicalGroup (P.affinePoints (CommAlgCat.of F F)) :=
    P.affinePointsIsTopologicalGroup (CommAlgCat.of F F)
  intro _ _ g
  have hle : ∀ (h : P.affinePoints (CommAlgCat.of F F)) (u : Fˣ),
      (u : F) = LinearMap.det (adjoint P F h) →
        Measure.modularCharacter h ≤ distribHaarChar F u := by
    intro h u hu
    let N : NontriviallyNormedField F := localFieldNormedField F
    have := localFieldNormedField_completeSpace F
    have := localFieldNormedField_properSpace F
    have := localFieldNormedField_isUltrametricDist F
    have : SecondCountableTopology (CommAlgCat.of F F) :=
      HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
    have : SecondCountableTopology (P.affinePoints (CommAlgCat.of F F)) :=
      P.affinePointsSecondCountableTopology (CommAlgCat.of F F)
    borelize (P.affinePoints (CommAlgCat.of F F))
    refine Langlands.Global.LocalModularCharacter.modularCharacter_le_of_adjoint_ultrametric
      P hP h (distribHaarChar F u) ?_
    intro d _ _ A hA
    borelize F
    have hχ : ∀ a : Fˣ, (Measure.addHaar : Measure F).map (fun x => (a : F) * x) =
        (distribHaarChar F a)⁻¹ • (Measure.addHaar : Measure F) := by
      intro a
      have :=
        HarmonicAnalysis.GeneralLocalField.haarMeasure_regular F (Measure.addHaar : Measure F)
      ext s hs
      change ((Measure.addHaar : Measure F).map (fun x => a • x)) s = _
      rw [Measure.map_apply (measurable_const_smul a) hs, Set.preimage_smul,
        ← distribHaarChar_mul (Measure.addHaar : Measure F), map_inv, Measure.smul_apply]
      rfl
    rw [Global.addEquivAddHaarChar_linearPi_eq (Field.toIsField F) Measure.addHaar
      (distribHaarChar F) hχ A]
    have hAu : LinearEquiv.det A = u := Units.ext (by rw [LinearEquiv.coe_det, hA, hu])
    rw [hAu]
  have hmul := det_adjoint_inv_mul P g
  let u : Fˣ := ⟨LinearMap.det (adjoint P F g), LinearMap.det (adjoint P F g⁻¹),
    (mul_comm _ _).trans hmul, hmul⟩
  have h1 := hle g u rfl
  have h2 := hle g⁻¹ u⁻¹ rfl
  rw [map_inv, map_inv] at h2
  have hpos : 0 < Measure.modularCharacter g := pos_of_ne_zero
    ((Group.isUnit g).map
      (Measure.modularCharacter (G := P.affinePoints (CommAlgCat.of F F)))).ne_zero
  have hΔ : Measure.modularCharacter g = distribHaarChar F u :=
    le_antisymm h1 ((inv_le_inv₀ hpos distribHaarChar_pos).mp h2)
  have hc := (HarmonicAnalysis.haarAbsoluteValueComparison F).1 (u : F)
  rw [HarmonicAnalysis.LinearHaarScaling.Internal.absE_units, ENNReal.coe_toReal] at hc
  rw [hΔ]
  exact hc

/-- For the rational points `Q` of a subgroup represented by a smooth closed subgroup scheme
`H` whose differential has image `V`, right conjugation by `q ∈ Q` restricts to a linear
automorphism of `V`, and the modulus of `q` is the inverse normalized absolute value of its
determinant. -/
theorem exists_linearEquiv_modularCharacter {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] (hH : Smooth H.X.hom)
    (S : SubgroupFunctor G) (j : H ⟶ G) (hi : S.IsRepresentedBy j) (hc : IsClosedSubgroup j)
    (V : Submodule F (RationalLie.Space G))
    (hV : LinearMap.range (Lie.targetMapLinear j F) = V) :
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    letI : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
    letI : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
    ∀ hQ : IsClosed (S.rationalPoints : Set (rationalPoints G)),
      letI : LocallyCompactSpace S.rationalPoints := hQ.locallyCompactSpace
      ∀ q : S.rationalPoints, ∃ T : V ≃ₗ[F] V, (∀ a, (T a).val = q.val⁻¹ • a.val) ∧
        (Measure.modularCharacter q : ℝ) =
          (residueNormalizedAbsoluteValue F (LinearMap.det T.toLinearMap))⁻¹ := by
  let _ : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  have _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  have _ : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  intro hQ
  have _ : LocallyCompactSpace S.rationalPoints := hQ.locallyCompactSpace
  intro q
  have : IsClosedImmersion j.hom.hom.left := hc
  have : IsAffine H.X.left := isAffine_of_isAffineHom j.hom.hom.left
  have : Mono j.hom.hom := hi.1
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  let _ : TopologicalSpace (rationalPoints H) := rationalPointTopology F H.X
  have : IsTopologicalGroup (rationalPoints H) := rationalPoint_isTopologicalGroup F H
  have : T2Space (rationalPoints H) := rationalPoint_t2Space F H
  let Φ : rationalPoints H ≃ₜ* S.rationalPoints := rationalPointSubgroupHomeomorph F S j hi hc
  have : LocallyCompactSpace (rationalPoints H) :=
    Φ.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  let _ : TopologicalSpace (H.affinePoints (CommAlgCat.of F F)) :=
    H.affinePointsTopologicalSpace (CommAlgCat.of F F)
  have : IsTopologicalGroup (H.affinePoints (CommAlgCat.of F F)) :=
    H.affinePointsIsTopologicalGroup (CommAlgCat.of F F)
  let Ψ : rationalPoints H ≃ₜ* H.affinePoints (CommAlgCat.of F F) :=
    rationalPointsAffineContinuousMulEquiv F H
  have : LocallyCompactSpace (H.affinePoints (CommAlgCat.of F F)) :=
    Ψ.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : T2Space (H.affinePoints (CommAlgCat.of F F)) :=
    Ψ.symm.toHomeomorph.isEmbedding.t2Space
  let g := Ψ (Φ.symm q)
  have hΔ : Measure.modularCharacter g = Measure.modularCharacter q := by
    have h1 := modularCharacter_continuousMulEquiv Ψ (Φ.symm q)
    have h2 := modularCharacter_continuousMulEquiv Φ (Φ.symm q)
    rw [ContinuousMulEquiv.apply_symm_apply] at h2
    exact h1.trans h2.symm
  have hΦ : ∀ x, ((Φ x : S.rationalPoints) : rationalPoints G) = x ≫ j.hom.hom := fun x => rfl
  have hΨ : ∀ x, Ψ x = AffineWeil.sectionsCoeffEquiv F H x := fun x => rfl
  have hg : g⁻¹ ≫ j.hom.hom = AffineWeil.sectionsCoeffEquiv F G q.val⁻¹ := by
    have h : g⁻¹ = Ψ (Φ.symm q⁻¹) := by
      change (Ψ (Φ.symm q))⁻¹ = _
      rw [map_inv, map_inv]
    rw [h, hΨ, sectionsCoeffEquiv_comp, ← hΦ, ContinuousMulEquiv.apply_symm_apply,
      Subgroup.coe_inv]
  let e : RationalLie.Space H ≃ₗ[F] V :=
    (LinearEquiv.ofInjective _ (Lie.targetMapLinear_injective j F)).trans
      (LinearEquiv.ofEq _ _ hV)
  have he : ∀ x, ((e x : V) : RationalLie.Space G) = Lie.targetMapLinear j F x := fun x => rfl
  have hmul := det_adjoint_inv_mul H g
  let A : RationalLie.Space H ≃ₗ[F] RationalLie.Space H :=
    LinearEquiv.ofLinearMap (adjoint H F g⁻¹) (adjoint H F g)
      (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)
      (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
  refine ⟨e.symm.trans (A.trans e), fun a => ?_, ?_⟩
  · change Lie.targetMapLinear j F (adjoint H F g⁻¹ (e.symm a)) = _
    rw [lieKernelHomLinear_adjoint, hg, ← he, LinearEquiv.apply_symm_apply]
    rfl
  · have hdet : LinearMap.det (e.symm.trans (A.trans e)).toLinearMap =
        LinearMap.det (adjoint H F g⁻¹) :=
      LinearMap.det_conj (adjoint H F g⁻¹) e
    calc (Measure.modularCharacter q : ℝ) = (Measure.modularCharacter g : ℝ) := by rw [hΔ]
      _ = residueNormalizedAbsoluteValue F (LinearMap.det (adjoint H F g)) :=
        affinePoints_modularCharacter_eq F H hH g
      _ = _ := by rw [hdet, eq_inv_of_mul_eq_one_left hmul, map_inv₀, inv_inv]

end Modulus

end RaoParabolic

open RaoParabolic in
/-- **MW II.1.5.** The affine dynamic parabolic `P(χ)` of a smooth affine group over a
nonarchimedean local field has tangent space the nonnegative step `W 0`, its rational points
form a closed subgroup `Q` acting on every step of the weight filtration, and the modulus of
`q ∈ Q` is the inverse normalized absolute value of the determinant of `Ad(q⁻¹)` on `W 0`. -/
theorem raoParabolic : RaoParabolicStatement.{u} := by
  intro F _ _ _ _ _ G _ _ _ χ _
  have hi := Dynamic.Affine.isRepresentedBy_parabolicHom χ
  have hc := Dynamic.Affine.isClosedSubgroup_parabolicHom χ
  have hPs : Smooth (Dynamic.Affine.parabolicScheme χ).X.hom :=
    (dynamicSmooth_ring F G χ _ (Dynamic.Affine.parabolicHom χ)).1 hi
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have hrange := range_targetMapLinear_parabolicHom χ
  intro W Q
  have hQ := isClosed_rationalPoint_subgroup F (Dynamic.parabolic χ) _ hi hc
  refine ⟨hrange, hQ, ?_⟩
  intro q
  exact ⟨fun n => image_smul_weightsFrom χ q n,
    exists_linearEquiv_modularCharacter F hPs (Dynamic.parabolic χ) _ hi hc (W 0) hrange hQ q⟩

end Langlands.Endoscopy.Weighted.Unramified
