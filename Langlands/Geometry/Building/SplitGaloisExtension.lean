import Langlands.Geometry.Building.Admissible.ScalarExtension
import Langlands.Geometry.Building.ChevalleyApartmentScaling
import Langlands.Geometry.Building.EnlargedSplitTorusTranslation
import Langlands.Geometry.Building.GenericApartmentInjection
import Langlands.Geometry.Building.IntegerValuationCommonApartments
import Langlands.Geometry.Building.QuasiSplitApartmentAssembly
import Langlands.Geometry.Building.UnramifiedValuationDescentReduction

/-! # Extension to a finite Galois field splitting the centralizer torus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.SU3Root

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Geometry.Building.IntegerValuationBuildingData

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (B : IntegerValuationBuildingData v G)
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (j : T.toGrp ⟶ G) (s : B.S ⟶ T)

local notation "b" => algebraBaseMap k K
local notation "S_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) B.S
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T
local notation "G_K" => baseChanged k K G
local notation "i_K" => CategoryTheory.Functor.map (GroupScheme.baseChange b) B.i
local notation "j_K" => CategoryTheory.Functor.map (GroupScheme.baseChange b) j
local notation "s_K" => CategoryTheory.Functor.map (CommGroupScheme.baseChange b) s
local notation "a_K" a => characterLattice.baseChange b B.S a

omit [LocallyOfFiniteType G.X.hom] in
private theorem sourceSplit : IsSplitTorus B.S.toGrp :=
  B.isMaximalSplitTorus.isSplitSubtorus.1

local notation "hS" => sourceSplit B

private instance splitExtensionAffine : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance

private instance splitExtensionFiniteType : LocallyOfFiniteType (G_K).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom b)
  infer_instance

variable (hs : CommGroupScheme.groupHom s ≫ j = B.i)
  (hTK : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T).toGrp)

omit [LocallyOfFiniteType G.X.hom] in
include hs in
private theorem factorization_baseChange : CommGroupScheme.groupHom s_K ≫ j_K = i_K := by
  rw [← hs, Functor.map_comp]
  rfl

omit [LocallyOfFiniteType G.X.hom] in
/-- The descended cocharacter map is the natural scalar-extension direction of
`IsGaloisScalarExtension`. -/
theorem descentCocharacterMap_eq_scalarExtensionDirection :
    descentCocharacterMap k K s hS = scalarExtensionDirection K s := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro r w
  rw [descentCocharacterMap_tmul]
  simp only [scalarExtensionDirection, LinearMap.comp_apply, cocharacterMapReal_tmul,
    LinearMap.baseChange_tmul]
  change r ⊗ₜ[ℤ] (cocharacterLattice.baseChange b B.S w ≫ s_K) =
    r ⊗ₜ[ℤ] cocharacterLattice.baseChange b T (w ≫ s)
  rw [cocharacterLattice.baseChange_comp]

/-- The natural scalar-extension direction on the reduced split apartments. -/
def splitReducedDirection (hs : CommGroupScheme.groupHom s ≫ j = B.i)
    (hTK : IsSplitTorus (T_K).toGrp) :
    TranslationSpace B.i →ₗ[ℝ] TranslationSpace (S := T_K) (G := G_K) j_K :=
  (splitTorusTranslationMap ((hS).baseChange b) hTK s_K i_K j_K
    (factorization_baseChange (K := K) B j s hs)).comp
      (splitTranslationBaseChange (K := K) hS B.i).toLinearMap

@[simp]
theorem splitReducedDirection_mk (w : V B.S) :
    B.splitReducedDirection j s hs hTK ((rootAnnihilator B.i).mkQ w) =
      (rootAnnihilator (S := T_K) j_K).mkQ (descentCocharacterMap k K s hS w) := rfl

/-- The reduced direction is injective by reflection of the root annihilator. -/
theorem splitReducedDirection_injective : Function.Injective
    (B.splitReducedDirection (K := K) j s hs hTK) :=
  (splitTorusTranslationMap_injective ((hS).baseChange b) hTK s_K i_K j_K
    (factorization_baseChange (K := K) B j s hs)).comp
      (splitTranslationBaseChange (K := K) hS B.i).injective

variable [instMono : Mono (CategoryTheory.Functor.map
    (GroupScheme.baseChange (algebraBaseMap k K)) j).hom.hom.left]
  {ω : Kˣ → ℝ}
  (D : KPApartmentData
    (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T) (G := baseChanged k K G)
    ((GroupScheme.baseChange (algebraBaseMap k K)).map j) ω)
  (o : B.Apartment) (oK : D.Apartment) (c : ℝ)

/-- Affine extension to the split apartment of the base-changed torus, with chosen
origins and the normalization factor `c`. -/
def splitApartmentExtension : B.Apartment →ᵃ[ℝ] D.Apartment where
  toFun x := (c • B.splitReducedDirection j s hs hTK (x -ᵥ o)) +ᵥ oK
  linear := c • B.splitReducedDirection j s hs hTK
  map_vadd' x w := by
    change (c • B.splitReducedDirection j s hs hTK ((w +ᵥ x) -ᵥ o)) +ᵥ oK =
      (c • B.splitReducedDirection j s hs hTK w) +ᵥ
        ((c • B.splitReducedDirection j s hs hTK (x -ᵥ o)) +ᵥ oK)
    rw [vadd_vsub_assoc, map_add, smul_add, add_vadd]

private theorem splitApartmentExtension_apply (x : B.Apartment) :
    B.splitApartmentExtension j s hs hTK D o oK c x =
      (c • B.splitReducedDirection j s hs hTK (x -ᵥ o)) +ᵥ oK := rfl

@[simp]
theorem splitApartmentExtension_origin : B.splitApartmentExtension j s hs hTK D o oK c o = oK := by
  change (c • B.splitReducedDirection j s hs hTK (o -ᵥ o)) +ᵥ oK = oK
  rw [vsub_self, map_zero, smul_zero, zero_vadd]

/-- On real cocharacter representatives the map has the normalization factor times
`scalarExtensionDirection` as its derivative. -/
theorem splitApartmentExtension_mk_vadd (x : B.Apartment) (w : V B.S) :
    B.splitApartmentExtension j s hs hTK D o oK c ((rootAnnihilator B.i).mkQ w +ᵥ x) =
      (rootAnnihilator (S := T_K) j_K).mkQ (c • scalarExtensionDirection K s w) +ᵥ
        B.splitApartmentExtension j s hs hTK D o oK c x := by
  rw [AffineMap.map_vadd]
  change (c • B.splitReducedDirection j s hs hTK ((rootAnnihilator B.i).mkQ w)) +ᵥ _ = _
  rw [splitReducedDirection_mk, map_smul, B.descentCocharacterMap_eq_scalarExtensionDirection s]

/-- The affine extension of the split apartments is injective for a positive scale. -/
theorem splitApartmentExtension_injective (hc : 0 < c) :
    Function.Injective (B.splitApartmentExtension j s hs hTK D o oK c) := by
  intro x y heq
  have hw := (B.splitApartmentExtension j s hs hTK D o oK c).linear_apply_vsub x y
  rw [heq, vsub_self] at hw
  change c • B.splitReducedDirection j s hs hTK (x -ᵥ y) = 0 at hw
  have hd : B.splitReducedDirection j s hs hTK (x -ᵥ y) = 0 := by
    rw [← one_smul ℝ (B.splitReducedDirection j s hs hTK (x -ᵥ y)),
      ← inv_mul_cancel₀ hc.ne', ← smul_smul, hw, smul_zero]
  exact vsub_eq_zero_iff_eq.mp (B.splitReducedDirection_injective j s hs hTK (by simpa using hd))

variable (hfix : ∀ σ : K ≃ₐ[k] K, RootFunctionFamily.galoisAction k K T G σ oK.val = oK.val)

include hfix in
/-- Each point in the extended apartment is fixed by the coefficient automorphisms
when the upper origin is fixed. -/
theorem splitApartmentExtension_galoisFixed (x : B.Apartment) (σ : K ≃ₐ[k] K) :
    RootFunctionFamily.galoisAction k K T G σ (B.splitApartmentExtension j s hs hTK D o oK c x).val =
      (B.splitApartmentExtension j s hs hTK D o oK c x).val := by
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (x -ᵥ o)
  have hx : x = (rootAnnihilator B.i).mkQ w +ᵥ o := by
    rw [show (rootAnnihilator B.i).mkQ w = x -ᵥ o from hw, vsub_vadd]
  rw [hx, splitApartmentExtension_mk_vadd, splitApartmentExtension_origin,
    ← B.descentCocharacterMap_eq_scalarExtensionDirection s]
  change RootFunctionFamily.galoisAction k K T G σ
      ((c • descentCocharacterMap k K s hS w) +ᵥ oK.val) = _
  rw [RootFunctionFamily.galoisAction_vadd, map_smul, galoisCocharacterAction_descentCocharacterMap,
    hfix σ]
  rfl

section FixedRange

variable [IsGalois k K] [IsAffineHom T.toGrp.X.hom] [LocallyOfFiniteType T.toGrp.X.hom]
  [Finite (relativeRoots (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
    ((GroupScheme.baseChange (algebraBaseMap k K)).map j))]
  (hsMax : IsLargestSplitSubtorus (CommGroupScheme.groupHom s)) (hT : IsTorus T.toGrp)

include hfix hsMax hT in
/-- In a Galois splitting extension the affine image is the fixed set in the
split apartment. A positive change of normalization leaves this set unchanged. -/
theorem range_splitApartmentExtension (hc : 0 < c) :
    Set.range (B.splitApartmentExtension j s hs hTK D o oK c) =
      {y | ∀ σ : K ≃ₐ[k] K, RootFunctionFamily.galoisAction k K T G σ y.val = y.val} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact B.splitApartmentExtension_galoisFixed j s hs hTK D o oK c hfix x
  · intro hy
    obtain ⟨w, hw⟩ := D.exists_descent_vadd_of_galoisFixed hS hsMax hT oK y hfix hy
    refine ⟨(rootAnnihilator B.i).mkQ (c⁻¹ • w) +ᵥ o, ?_⟩
    rw [splitApartmentExtension_mk_vadd, splitApartmentExtension_origin,
      ← B.descentCocharacterMap_eq_scalarExtensionDirection s,
      (descentCocharacterMap k K s hS).map_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    exact KPApartmentData.Apartment.ext hw.symm

end FixedRange

section Normalizer

variable (hjc : IsClosedSubgroup j) (hj : (torusCentralizer B.i).IsRepresentedBy j)

/-- Extending an original normalizer point also normalizes the scalar-extended
centralizer torus. -/
def splitNormalizerExtend (hjc : IsClosedSubgroup j) (hj : (torusCentralizer B.i).IsRepresentedBy j) :
    normalizerPoints B.i →* normalizerPoints (T := T_K) j_K := by
  letI : IsClosedImmersion j.hom.hom.left := hjc
  refine MonoidHom.codRestrict ((rationalExtend k K G).comp (normalizerPoints B.i).subtype) _ ?_
  intro n
  exact (normalizerPointsFieldExtend (K := K) j
    ⟨n.val, mem_normalizerPoints_of_torusCentralizer B.i j hj n⟩).property

omit [LocallyOfFiniteType G.X.hom] instMono in
@[simp]
theorem splitNormalizerExtend_coe (n : normalizerPoints B.i) :
    (B.splitNormalizerExtend (K := K) j hjc hj n : rationalPoints G_K) =
      rationalExtend k K G n := rfl

end Normalizer

section Restriction

variable [Smooth G.X.hom]
  (hE : RelativeRoot.HasOppositeFactorPairs
    (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
    ((GroupScheme.baseChange (algebraBaseMap k K)).map j))

/-- Torus-then-field restriction of a split apartment point to the source root family. -/
abbrev splitTorusFieldRestriction (hTK : IsSplitTorus (T_K).toGrp)
    (hE : RelativeRoot.HasOppositeFactorPairs (T := T_K) j_K) (z : D.Apartment) :
    RootFunctionFamily B.S G :=
  torusFieldRestrictedRootFunctionFamily (G := G) (T := T_K) (j := j_K)
    hS hTK hE z.isValuation s_K

variable (ho : o.val = B.splitTorusFieldRestriction j s D hTK hE oK)

include ho in
/-- At the common valuation, restricting any image point recovers its lower family
when the two origins are related by the same restriction. -/
theorem splitApartmentExtension_restrict (x : B.Apartment) :
    B.splitTorusFieldRestriction j s D hTK hE
      (B.splitApartmentExtension j s hs hTK D o oK 1 x) = x.val := by
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (x -ᵥ o)
  have hx : x = (rootAnnihilator B.i).mkQ w +ᵥ o := by
    rw [show (rootAnnihilator B.i).mkQ w = x -ᵥ o from hw, vsub_vadd]
  have hval : (B.splitApartmentExtension j s hs hTK D o oK 1 x).val =
      descentCocharacterMap k K s hS w +ᵥ oK.val := by
    rw [hx, splitApartmentExtension_mk_vadd, splitApartmentExtension_origin, one_smul,
      ← B.descentCocharacterMap_eq_scalarExtensionDirection s]
    rfl
  have hr : B.splitTorusFieldRestriction j s D hTK hE
      (B.splitApartmentExtension j s hs hTK D o oK 1 x) =
      w +ᵥ B.splitTorusFieldRestriction j s D hTK hE oK :=
    torusFieldRestricted_eq_vadd_of_eq_descent_vadd hS hTK hE oK.isValuation _ w hval
  rw [hr, ← ho, hx]
  rfl

section NormalizerCommon

variable (hjc : IsClosedSubgroup j) (hj : (torusCentralizer B.i).IsRepresentedBy j)
  [IsGalois k K] [FiniteDimensional k K] [IsAffineHom T.toGrp.X.hom]
  (hsMax : IsLargestSplitSubtorus (CommGroupScheme.groupHom s))

include hfix hsMax ho in
/-- The affine map for the common valuation commutes with the normalizer action.
The displacement of an extended normalizer point descends because that point
and the split origin are fixed by the coefficient automorphisms. -/
theorem splitApartmentExtension_normalizer_common (n : normalizerPoints B.i) (x : B.Apartment) :
    B.splitApartmentExtension j s hs hTK D o oK 1 (n • x) =
      B.splitNormalizerExtend (K := K) j hjc hj n • B.splitApartmentExtension j s hs hTK D o oK 1 x := by
  classical
  let : Fintype (K ≃ₐ[k] K) := Fintype.ofFinite _
  let : IsClosedImmersion j.hom.hom.left := hjc
  let n₀ : normalizerPoints j := ⟨n.val, mem_normalizerPoints_of_torusCentralizer B.i j hj n⟩
  let nK := B.splitNormalizerExtend (K := K) j hjc hj n
  have hnK : normalizerPointsFieldExtend (K := K) j n₀ = nK := Subtype.ext rfl
  let y := B.splitApartmentExtension j s hs hTK D o oK 1 x
  have hy := B.splitApartmentExtension_restrict j s hs hTK D o oK hE ho x
  have hyfix := B.splitApartmentExtension_galoisFixed j s hs hTK D o oK 1 hfix x
  obtain ⟨w, hw'⟩ := D.equipollent_of_mem y.mem (nK • y).mem
  have hw : normalizerPointsFieldExtend (K := K) j n₀ • y.val = w +ᵥ y.val := by
    rw [hnK]
    exact hw'
  obtain ⟨u, hu⟩ := exists_descentCocharacterMap_sub_mem s j hS y.isValuation hyfix hsMax n₀ w hw
  have hlow : n • x.val = u +ᵥ x.val := by
    rw [← hy]
    unfold splitTorusFieldRestriction torusFieldRestrictedRootFunctionFamily
    rw [← RootFunctionFamily.fieldRestrict_normalizer B.i n,
      normalizerPointsFieldExtend_smul_torusRestricted B.i s j hS hTK hE y.isValuation
        (factorization_baseChange (K := K) B j s hs) n n₀ rfl w hw u hu,
      RootFunctionFamily.fieldRestrict_vadd hS]
  have hx : n • x = (rootAnnihilator B.i).mkQ u +ᵥ x :=
    KPApartmentData.Apartment.ext hlow
  rw [hx, splitApartmentExtension_mk_vadd, one_smul, ← B.descentCocharacterMap_eq_scalarExtensionDirection s]
  apply KPApartmentData.Apartment.ext
  change _ = (nK • y).val
  rw [hw']
  exact y.isValuation.vadd_eq_vadd_iff.mpr (by rw [← neg_sub]; exact neg_mem hu)

end NormalizerCommon

section Normalized

variable (vK : Valuation K (WithZero (Multiplicative ℤ)))
  (E : KPApartmentData
    (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T) (G := baseChanged k K G)
    ((GroupScheme.baseChange (algebraBaseMap k K)).map j) (IntegerValuation.order vK))
  (oK' : E.Apartment) (e : ℕ) (he : 0 < (e : ℝ))
  (hscale : ∀ (a : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T))
    (g : rationalPoints (baseChanged k K G)), oK'.val a g = scaleTop (e : ℝ) (oK.val a g))

omit [Smooth G.X.hom] in
private theorem splitApartmentExtension_normalization (x : B.Apartment) :
    B.splitApartmentExtension j s hs hTK E o oK' (e : ℝ) x =
      KPApartmentData.scaleEquiv oK oK' he (B.splitApartmentExtension j s hs hTK D o oK 1 x) := by
  simp only [KPApartmentData.scaleEquiv_apply, splitApartmentExtension_apply, one_smul, vadd_vsub]

include ho he hscale in
/-- The extended point has exactly the original filtration after scaling levels
by the normalization factor and taking the preimage of the torus-restricted groups. -/
theorem filtration_splitApartmentExtension (x : B.Apartment) (a : relativeRoots B.i) (r : ℝ) :
    B.filtration x a r = (torusRestrictedRootDepthSubgroup
      (B.splitApartmentExtension j s hs hTK E o oK' (e : ℝ) x).isValuation
      s_K (a_K a.val) ((e : ℝ) * r)).comap (rationalExtend k K G) := by
  let y := B.splitApartmentExtension j s hs hTK D o oK 1 x
  let y' := B.splitApartmentExtension j s hs hTK E o oK' (e : ℝ) x
  have hnorm := splitApartmentExtension_normalization B j s hs hTK D o oK vK E oK' e he x
  have hv : ∀ a g, y'.val a g = scaleTop (e : ℝ) (y.val a g) := fun a g => by
    change (B.splitApartmentExtension j s hs hTK E o oK' (e : ℝ) x).val a g = _
    rw [hnorm]
    exact KPApartmentData.scaleEquiv_value oK oK' he hscale y a g
  change B.filtration x a r = (torusRestrictedRootDepthSubgroup y'.isValuation
    s_K (a_K a.val) ((e : ℝ) * r)).comap (rationalExtend k K G)
  rw [torusRestrictedRootDepthSubgroup_scale y.isValuation y'.isValuation he hv]
  apply SetLike.coe_injective
  change rootFiltration B.i x.val a r = (torusFieldRestrictedRootDepthSubgroup
    (G := G) (T := T_K) (j := j_K) y.isValuation s_K a.val r : Set (rationalPoints G))
  rw [← B.splitApartmentExtension_restrict j s hs hTK D o oK hE ho x]
  exact rootFiltration_torusFieldRestrictedRootFunctionFamily B.i hS hTK hE y.isValuation s_K
    (factorization_baseChange (K := K) B j s hs) a.val a.property r

variable (hjc : IsClosedSubgroup j) (hj : (torusCentralizer B.i).IsRepresentedBy j)
  [IsGalois k K] [FiniteDimensional k K] [IsAffineHom T.toGrp.X.hom]
  (hsMax : IsLargestSplitSubtorus (CommGroupScheme.groupHom s))

include ho he hscale hfix hsMax in
/-- Rescaling the upper valuation preserves the equivariance for original normalizer points. -/
theorem splitApartmentExtension_normalizer (n : normalizerPoints B.i) (x : B.Apartment) :
    B.splitApartmentExtension j s hs hTK E o oK' (e : ℝ) (n • x) =
      B.splitNormalizerExtend (K := K) j hjc hj n •
        B.splitApartmentExtension j s hs hTK E o oK' (e : ℝ) x := by
  simp only [splitApartmentExtension_normalization B j s hs hTK D o oK vK E oK' e he,
    B.splitApartmentExtension_normalizer_common j s hs hTK D o oK hfix hE ho hjc hj hsMax,
    KPApartmentData.scaleEquiv_smul oK oK' he hscale]

variable (hmax : IsMaximalSplitTorus (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
  ((GroupScheme.baseChange (algebraBaseMap k K)).map j))

local notation "UpperBuilding" => KPApartmentData.ReducedBuilding
  (S := T_K) (G := G_K) (i := j_K) E

/-- The map of reduced buildings for the split target, constructed on the given
normalizer-stable valuation apartments and their root subgroup quotients. -/
def splitReducedExtension
    (hfix : ∀ σ : K ≃ₐ[k] K, RootFunctionFamily.galoisAction k K T G σ oK.val = oK.val)
    (ho : o.val = B.splitTorusFieldRestriction j s D hTK hE oK) :
    letI : MulAction (rationalPoints G) UpperBuilding :=
      MulAction.compHom UpperBuilding (rationalExtend k K G)
    B.ReducedBuilding →[rationalPoints G] UpperBuilding := by
  letI : MulAction (rationalPoints G) UpperBuilding :=
    MulAction.compHom UpperBuilding (rationalExtend k K G)
  let α := B.splitApartmentExtension j s hs hTK E o oK' (e : ℝ)
  let chart : B.Apartment →[normalizerPoints B.i] UpperBuilding :=
    { toFun := fun x => E.apartmentMap (α x)
      map_smul' := fun n x => by
        change E.apartmentMap (α (n • x)) = rationalExtend k K G n • E.apartmentMap (α x)
        dsimp only [α]
        rw [B.splitApartmentExtension_normalizer j s hs hTK D o oK hfix hE ho vK E oK' e he
          hscale hjc hj hsMax, E.apartmentMap_smul, splitNormalizerExtend_coe] }
  refine ApartmentQuotient.lift B.apartment.sharpFixerFamily chart (fun x g hg => ?_)
  apply MulAction.mem_stabilizer_iff.mpr
  change rationalExtend k K G g • E.apartmentMap (α x) = E.apartmentMap (α x)
  apply E.mem_reducedFixer.mp
  apply E.sharpFixer_le_reducedFixer
  have hle : B.apartment.sharpFixer {x} ≤ (E.sharpFixer {α x}).comap (rationalExtend k K G) := by
    refine iSup_le fun a : relativeRoots B.i => ?_
    rw [B.apartment.rootFixer_singleton]
    change B.filtration x a.val 0 ≤ (E.sharpFixer {α x}).comap (rationalExtend k K G)
    rw [B.filtration_splitApartmentExtension j s hs hTK D o oK hE ho vK E oK' e he hscale, mul_zero]
    apply Subgroup.comap_mono
    refine iSup_le fun χ => iSup_le fun hχ => iSup_le fun m => iSup_le fun _ => iSup_le fun _ => ?_
    rw [mul_zero]
    have hχ' := E.rootFixer_le_sharpFixer ⟨χ, hχ⟩ {α x}
    rw [E.rootFixer_singleton] at hχ'
    exact hχ'
  exact hle hg

local notation "θ" => B.splitReducedExtension j s hs hTK D o oK
  hE vK E oK' e he hscale hjc hj hsMax hfix ho

@[simp]
theorem splitReducedExtension_apartment (x : B.Apartment) :
    θ (B.apartmentMap x) = E.apartmentMap (B.splitApartmentExtension j s hs hTK E o oK' (e : ℝ) x) := by
  change (rationalExtend k K G 1) • E.apartmentMap
    (B.splitApartmentExtension j s hs hTK E o oK' (e : ℝ) x) = _
  rw [map_one, one_smul]

theorem splitReducedExtension_smul (g : rationalPoints G) (x : B.ReducedBuilding) :
    θ (g • x) = rationalExtend k K G g • θ x := by
  let : MulAction (rationalPoints G) UpperBuilding :=
    MulAction.compHom UpperBuilding (rationalExtend k K G)
  exact (θ).map_smul g x

include hmax in
/-- Injectivity follows by putting each pair of source points into a common
translated apartment and using the target chart injection. -/
theorem splitReducedExtension_injective
    (hcommon : B.apartment.HasCommonApartments) (hG_K : IsConnectedReductive G_K) :
    Function.Injective θ := by
  let : MulAction (rationalPoints G) UpperBuilding :=
    MulAction.compHom UpperBuilding (rationalExtend k K G)
  refine ApartmentQuotient.injective_of_common_translated_apartment B.apartment.sharpFixerFamily hcommon θ ?_
  intro x y heq
  change θ (B.apartmentMap x) = θ (B.apartmentMap y) at heq
  rw [splitReducedExtension_apartment, splitReducedExtension_apartment] at heq
  exact B.splitApartmentExtension_injective j s hs hTK E o oK' (e : ℝ) he
    (E.apartmentMap_injective hG_K hmax heq)

omit [Smooth G.X.hom] [LocallyOfFiniteType G.X.hom] [IsGalois k K] [FiniteDimensional k K]
  [IsAffineHom T.toGrp.X.hom] in
include hfix hscale in
private theorem galoisFixed_scaled_origin (σ : K ≃ₐ[k] K) :
    RootFunctionFamily.galoisAction k K T G σ oK'.val = oK'.val := by
  ext a g
  rw [RootFunctionFamily.galoisAction_apply, hscale, hscale]
  exact congrArg (scaleTop (e : ℝ)) (congrArg (fun φ => φ a g) (hfix σ))

/-- The constructed embedding satisfies the existing split Galois scalar extension
characterization, with the displayed normalization factor in its affine law. -/
theorem isGaloisScalarExtension_splitReducedExtension :
    IsGaloisScalarExtension K vK j B s E e θ := by
  refine ⟨hs, B.splitReducedExtension_smul j s hs hTK D o oK hfix hE ho vK E oK' e he hscale hjc hj hsMax,
    B.splitApartmentExtension j s hs hTK E o oK' (e : ℝ), ?_, ?_, ?_⟩
  · intro x
    exact B.splitReducedExtension_apartment j s hs hTK D o oK hfix hE ho vK E oK' e he hscale hjc hj hsMax x
  · exact B.splitApartmentExtension_mk_vadd j s hs hTK E o oK' (e : ℝ)
  · exact B.splitApartmentExtension_galoisFixed j s hs hTK E o oK' (e : ℝ)
      (galoisFixed_scaled_origin j D oK hfix vK E oK' e hscale)

omit [Smooth G.X.hom] [FiniteDimensional k K] in
include hfix hscale he hsMax hjc in
/-- The normalized affine image in the split target is the entire fixed apartment. -/
theorem range_splitApartmentExtension_normalized (hT : IsTorus T.toGrp) :
    Set.range (B.splitApartmentExtension j s hs hTK E o oK' (e : ℝ)) =
      {y | ∀ σ : K ≃ₐ[k] K, RootFunctionFamily.galoisAction k K T G σ y.val = y.val} := by
  let : LocallyOfFiniteType T.toGrp.X.hom := hjc.locallyOfFiniteType
  let : Finite (relativeRoots (T := T_K) j_K) :=
    (@IsSplitTorus.finite_relativeRoots K _ T_K G_K
      (splitExtensionAffine (G := G) (K := K)) (splitExtensionFiniteType (G := G) (K := K))
      j_K hTK).to_subtype
  exact B.range_splitApartmentExtension j s hs hTK E o oK' (e : ℝ)
    (galoisFixed_scaled_origin j D oK hfix vK E oK' e hscale) hsMax hT he

include hmax in
/-- The split Galois characterization determines the map on these buildings.
Any constant displacement between the two chart maps descends to a vector
fixed by the relative Weyl action, hence vanishes in the reduced apartment. -/
theorem eq_splitReducedExtension_of_isGaloisScalarExtension
    (hT : IsTorus T.toGrp) (hG_K : IsConnectedReductive G_K)
    {f : B.ReducedBuilding → UpperBuilding}
    (hf : IsGaloisScalarExtension K vK j B s E e f) :
    f = θ := by
  obtain ⟨β, hβ, hβvadd, hβfix⟩ := hf.apartment
  let α := B.splitApartmentExtension j s hs hTK E o oK' (e : ℝ)
  have hrange := B.range_splitApartmentExtension_normalized j s hs hTK D o oK hfix
    vK E oK' e he hscale hjc hsMax hT
  obtain ⟨y, hy⟩ : ∃ y : B.Apartment, α y = β o := by
    change β o ∈ Set.range α
    rw [show Set.range α = _ from hrange]
    exact hβfix o
  let d : TranslationSpace B.i := y -ᵥ o
  have hy' : y = d +ᵥ o := (vsub_vadd y o).symm
  have hβshift (x : B.Apartment) : β x = α (d +ᵥ x) := by
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (x -ᵥ o)
    have hx : x = (rootAnnihilator B.i).mkQ w +ᵥ o := by
      rw [show (rootAnnihilator B.i).mkQ w = x -ᵥ o from hw, vsub_vadd]
    rw [hx, hβvadd, ← hy, vadd_comm d, ← hy']
    exact (B.splitApartmentExtension_mk_vadd j s hs hTK E o oK' (e : ℝ) y w).symm
  have hd (n : normalizerPoints B.i) : translationAction B.i n d = d := by
    have hβn : β (n • o) = α (n • y) := by
      apply E.apartmentMap_injective hG_K hmax
      calc
        E.apartmentMap (β (n • o)) = f (B.apartmentMap (n • o)) := (hβ _).symm
        _ = rationalExtend k K G n • f (B.apartmentMap o) := by
          rw [← B.normalizer_smul_apartmentMap, hf.equivariant]
        _ = E.apartmentMap (α (n • y)) := by
          rw [hβ, ← hy]
          dsimp only [α]
          rw [B.splitApartmentExtension_normalizer j s hs hTK D o oK hfix hE ho vK E oK' e
            he hscale hjc hj hsMax, E.apartmentMap_smul, splitNormalizerExtend_coe]
    rw [hβshift, hy', KPApartmentData.smul_vadd] at hβn
    have h := B.splitApartmentExtension_injective j s hs hTK E o oK' (e : ℝ) he hβn
    exact (vadd_right_cancel (n • o) h).symm
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ d
  have hz : w ∈ rootAnnihilator B.i := by
    rw [mem_rootAnnihilator]
    intro a ha
    obtain ⟨u, hu, hutop⟩ := o.isValuation.exists_ne_top ha
    have hu1 : u ≠ 1 := fun h => hutop ((o.isValuation.eq_top_iff a ha u hu).mpr h)
    obtain ⟨p, hp⟩ := (rootRankOneFactorization k G B.isConnectedReductive
      B.S B.i B.isMaximalSplitTorus a ha u hu hu1).1.exists
    let m : normalizerPoints B.i := ⟨p.1 * u * p.2, hp.2.2⟩
    obtain ⟨hν, hact⟩ := hp.coroot_spec B.i hS ha.1 hu hu1
    have hm : weylAction B.i m a = -a := by
      change weylAction B.i ⟨p.1 * u * p.2, hp.2.2⟩ a = -a
      rw [hact, hν]
      module
    have hn := congrArg (rootForm B.i ⟨a, ha⟩) (hd m⁻¹)
    rw [← hw, translationAction_mk, rootForm_mk, rootForm_mk,
      eval_normalizer_smul, inv_inv, hm, eval_neg_char] at hn
    linarith
  have hd0 : d = 0 := hw ▸ (Submodule.Quotient.mk_eq_zero _).mpr hz
  funext z
  obtain ⟨g, x, rfl⟩ := B.exists_smul_apartmentMap z
  rw [hf.equivariant, splitReducedExtension_smul, hβ, hβshift, hd0, zero_vadd,
    splitReducedExtension_apartment]

end Normalized

end Restriction

end Langlands.Geometry.Building.IntegerValuationBuildingData
