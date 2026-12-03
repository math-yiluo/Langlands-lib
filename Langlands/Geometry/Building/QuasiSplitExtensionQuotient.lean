import Langlands.Geometry.Building.QuasiSplitExtensionApartment
import Langlands.Geometry.Building.QuasiSplitApartmentAssembly
import Langlands.Geometry.Building.IntegerValuationCommonApartments
import Langlands.Geometry.Building.GenericApartmentInjection
import Langlands.GroupScheme.Rational.OrthogonalOrbitWeylNormalizer

/-! # From the origin comparisons to the scalar extension of reduced buildings -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GaloisPointComparison TensorProduct

namespace Langlands.Geometry.Building.QuasiSplitExtensionTorus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private theorem cocharacterMapReal_normalizer
    {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {S T : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : S.toGrp ⟶ G} {j : T.toGrp ⟶ G} [Mono i.hom.hom.left] [Mono j.hom.hom.left]
    (f : S ⟶ T) (hf : CommGroupScheme.groupHom f ≫ j = i)
    (nS : normalizerPoints i) (nT : normalizerPoints j)
    (hn : (nS : rationalPoints G) = nT) (v : V S) :
    cocharacterMapReal f (normalizerAction i nS v) =
      normalizerAction j nT (cocharacterMapReal f v) := by
  subst i
  have h := commonNormalizer_normalizingAut_comp f nS nT hn
  induction v using TensorProduct.inductionOn with
  | tmul r ξ =>
    simp only [normalizerAction_tmul, cocharacterMapReal_tmul]
    rw [Category.assoc, h, ← Category.assoc]
  | add v w hv hw => simp only [map_add, hv, hw]

variable {k ℓ : Type u} [Field k] [Field ℓ] [Algebra k ℓ]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {S T : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
  [Mono i.hom.hom.left] {t : T.toGrp ⟶ G}
  (A : QuasiSplitExtensionTorus (ℓ := ℓ) (i := i) t)

local notation "b" => algebraBaseMap k ℓ
local notation "Gℓ" => baseChanged k ℓ G
local notation "Sℓ" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) S
local notation "iℓ" => CategoryTheory.Functor.map (GroupScheme.baseChange b) i
local notation "tℓ" => CategoryTheory.Functor.map (GroupScheme.baseChange b) t
local notation "j" => A.ambientInclusion
local notation "aℓ" a => characterLattice.baseChange b S a

private instance extensionAffine : IsAffineHom (Gℓ).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance

private instance extensionMono : Mono (j).hom.hom.left := mono_of_isMaximalSplitTorus A.isMaximal

private instance : Mono (iℓ).hom.hom.left := by
  let : Mono i.hom.hom := Over.mono_of_mono_left _
  change Mono ((Over.pullback b).map i.hom.hom).left
  infer_instance

variable (ht : IsClosedSubgroup t) (hc : (torusCentralizer i).IsRepresentedBy t)

/-- The extension of a rational point normalizing `S` normalizes the largest split
subtorus of the extended centralizer of `S`. -/
def normalizerExtend : normalizerPoints i →* normalizerPoints j := by
  letI : IsClosedImmersion t.hom.hom.left := ht
  refine MonoidHom.codRestrict ((rationalExtend k ℓ G).comp (normalizerPoints i).subtype) _ ?_
  intro n
  have hn := mem_normalizerPoints_of_torusCentralizer i t hc n
  exact A.isMaximal.mem_normalizerPoints_of_mem_normalizerPoints
    (CommGroupScheme.groupHom A.inclusion) tℓ
    (normalizerPointsFieldExtend (K := ℓ) t ⟨n.val, hn⟩).property

omit [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
@[simp]
theorem normalizerExtend_coe (n : normalizerPoints i) :
    (A.normalizerExtend ht hc n : rationalPoints Gℓ) = rationalExtend k ℓ G n := rfl

variable (hS : IsSplitTorus S.toGrp)

omit [LocallyOfFiniteType G.X.hom] in
private theorem direction_normalizer (n : normalizerPoints i) (w : V S) :
    A.direction hS (n • w) = A.normalizerExtend ht hc n • A.direction hS w := by
  change cocharacterMapReal A.fromBase
      (splitCocharacterBaseChange (K := ℓ) S hS (normalizerAction i n w)) =
    normalizerAction j (A.normalizerExtend ht hc n)
      (cocharacterMapReal A.fromBase (splitCocharacterBaseChange (K := ℓ) S hS w))
  rw [splitCocharacterBaseChange_normalizerAction]
  exact cocharacterMapReal_normalizer A.fromBase A.factorization
    (normalizerPointsFieldExtend (K := ℓ) i n) (A.normalizerExtend ht hc n) rfl _

theorem reducedDirection_normalizer (n : normalizerPoints i) (w : TranslationSpace i) :
    A.reducedDirection hS (translationAction i n w) =
      translationAction j (A.normalizerExtend ht hc n) (A.reducedDirection hS w) := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  change (rootAnnihilator j).mkQ (A.direction hS (n • w)) =
    (rootAnnihilator j).mkQ (A.normalizerExtend ht hc n • A.direction hS w)
  rw [A.direction_normalizer ht hc hS]

variable {ω : kˣ → ℝ} {ν : ℓˣ → ℝ}
  {D : KPApartmentData (S := S) (G := G) i ω}
  {E : @KPApartmentData ℓ _ A.splitPart (baseChanged k ℓ G) A.ambientInclusion
    (extensionMono A) (extensionAffine (G := G) (ℓ := ℓ)) ν}
  (e : ℕ) (o : D.Apartment) (oℓ : E.Apartment)

/-- The two comparisons of the unadjusted Chevalley origins used in the quotient
construction. The finite levels range over every relative root and every real threshold. -/
structure OriginComparisons (A : QuasiSplitExtensionTorus (ℓ := ℓ) (i := i) t)
    (ht : IsClosedSubgroup t) (hc : (torusCentralizer i).IsRepresentedBy t)
    (hS : IsSplitTorus S.toGrp) (e : ℕ)
    {D : KPApartmentData (S := S) (G := G) i ω}
    {E : KPApartmentData (S := A.splitPart) (G := Gℓ) A.ambientInclusion ν}
    (o : D.Apartment) (oℓ : E.Apartment) : Prop where
  normalizer : ∀ n : normalizerPoints i,
    A.apartmentExtension hS e o oℓ (n • o) = A.normalizerExtend ht hc n • oℓ
  filtration : ∀ (a : relativeRoots i) (r : ℝ),
    D.filtration o a r = (torusRestrictedRootDepthSubgroup oℓ.isValuation A.fromBase
      (aℓ a.val) ((e : ℝ) * r)).comap (rationalExtend k ℓ G)

/-- The linear normalizer comparison propagates equivariance at the origin to every point. -/
theorem apartmentExtension_normalizer (h : OriginComparisons (D := D) (E := E) A ht hc hS e o oℓ)
    (n : normalizerPoints i) (x : D.Apartment) :
    A.apartmentExtension hS e o oℓ (n • x) =
      A.normalizerExtend ht hc n • A.apartmentExtension hS e o oℓ x := by
  rw [← vsub_vadd x o, KPApartmentData.smul_vadd, AffineMap.map_vadd,
    AffineMap.map_vadd, KPApartmentData.smul_vadd, h.normalizer n]
  change ((e : ℝ) • A.reducedDirection hS (translationAction i n (x -ᵥ o))) +ᵥ _ =
    translationAction j (A.normalizerExtend ht hc n) ((e : ℝ) • A.reducedDirection hS (x -ᵥ o)) +ᵥ _
  rw [map_smul, A.reducedDirection_normalizer ht hc hS, A.apartmentExtension_origin]

/-- The multiplier-scaled filtration comparison at the origin implies the same comparison
throughout the original apartment. -/
theorem filtration_apartmentExtension (h : OriginComparisons (D := D) (E := E) A ht hc hS e o oℓ)
    (x : D.Apartment) (a : relativeRoots i) (r : ℝ) :
    D.filtration x a r = (torusRestrictedRootDepthSubgroup
      (A.apartmentExtension hS e o oℓ x).isValuation A.fromBase (aℓ a.val) ((e : ℝ) * r)).comap
        (rationalExtend k ℓ G) := by
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (x -ᵥ o)
  have hx : x = (rootAnnihilator i).mkQ w +ᵥ o := by
    change x = (Submodule.Quotient.mk w : TranslationSpace i) +ᵥ o
    rw [hw, vsub_vadd]
  let wℓ := (e : ℝ) • splitCocharacterBaseChange (K := ℓ) S hS w
  have heval : eval Sℓ (aℓ a.val) wℓ = (e : ℝ) * eval S a w := by
    dsimp only [wℓ]
    rw [map_smul, eval_splitCocharacterBaseChange, smul_eq_mul]
  have hdir : cocharacterMapReal A.fromBase wℓ = (e : ℝ) • A.direction hS w :=
    map_smul (cocharacterMapReal A.fromBase) _ _
  rw [hx, D.filtration_vadd, A.apartmentExtension_mk_vadd,
    A.apartmentExtension_origin, ← hdir]
  change D.filtration o a (r - eval S a w) =
    (torusRestrictedRootDepthSubgroup (oℓ.isValuation.vadd (cocharacterMapReal A.fromBase wℓ))
      A.fromBase (aℓ a.val) ((e : ℝ) * r)).comap (rationalExtend k ℓ G)
  rw [torusRestrictedRootDepthSubgroup_vadd, heval, ← mul_sub]
  exact h.filtration a _

/-- Each depth-zero generator of the original sharp fixer maps into the sharp fixer of
the extended point. -/
theorem sharpFixer_le_apartmentExtension (h : OriginComparisons (D := D) (E := E) A ht hc hS e o oℓ)
    (x : D.Apartment) :
    D.sharpFixer {x} ≤ (E.sharpFixer {A.apartmentExtension hS e o oℓ x}).comap
      (rationalExtend k ℓ G) := by
  refine iSup_le fun a : relativeRoots i => ?_
  rw [D.rootFixer_singleton, A.filtration_apartmentExtension ht hc hS e o oℓ h, mul_zero]
  apply Subgroup.comap_mono
  refine iSup_le fun χ => iSup_le fun hχ => iSup_le fun m => iSup_le fun _ => iSup_le fun _ => ?_
  rw [mul_zero]
  have hχ' := E.rootFixer_le_sharpFixer ⟨χ, hχ⟩ {A.apartmentExtension hS e o oℓ x}
  rw [E.rootFixer_singleton] at hχ'
  exact hχ'

variable (h : OriginComparisons (D := D) (E := E) A ht hc hS e o oℓ)

local notation "TargetBuilding" => KPApartmentData.ReducedBuilding
  (G := Gℓ) (S := A.splitPart) (i := A.ambientInclusion) E

/-- The equivariant scalar extension on the actual reduced quotients, given the two
comparisons at the Chevalley origins. -/
def extensionBuilding :
    letI : MulAction (rationalPoints G) TargetBuilding :=
      MulAction.compHom TargetBuilding (rationalExtend k ℓ G)
    D.ReducedBuilding →[rationalPoints G] TargetBuilding := by
  letI : MulAction (rationalPoints G) TargetBuilding :=
    MulAction.compHom TargetBuilding (rationalExtend k ℓ G)
  let chart : D.Apartment →[normalizerPoints i] TargetBuilding :=
    { toFun := fun x => E.apartmentMap (A.apartmentExtension hS e o oℓ x)
      map_smul' := fun n x => by
        change E.apartmentMap (A.apartmentExtension hS e o oℓ (n • x)) =
          rationalExtend k ℓ G n • E.apartmentMap (A.apartmentExtension hS e o oℓ x)
        rw [A.apartmentExtension_normalizer ht hc hS e o oℓ h, E.apartmentMap_smul,
          normalizerExtend_coe] }
  refine ApartmentQuotient.lift D.sharpFixerFamily chart (fun x g hg => ?_)
  apply MulAction.mem_stabilizer_iff.mpr
  change rationalExtend k ℓ G g • E.apartmentMap (A.apartmentExtension hS e o oℓ x) = _
  apply E.mem_reducedFixer.mp
  apply E.sharpFixer_le_reducedFixer
  exact A.sharpFixer_le_apartmentExtension ht hc hS e o oℓ h x hg

@[simp]
theorem extensionBuilding_apartment (x : D.Apartment) :
    A.extensionBuilding ht hc hS e o oℓ h (D.apartmentMap x) =
      E.apartmentMap (A.apartmentExtension hS e o oℓ x) := by
  change (rationalExtend k ℓ G 1) • E.apartmentMap (A.apartmentExtension hS e o oℓ x) = _
  rw [map_one, one_smul]

theorem extensionBuilding_smul (g : rationalPoints G) (x : D.ReducedBuilding) :
    A.extensionBuilding ht hc hS e o oℓ h (g • x) =
      rationalExtend k ℓ G g • A.extensionBuilding ht hc hS e o oℓ h x := by
  let : MulAction (rationalPoints G) TargetBuilding :=
    MulAction.compHom TargetBuilding (rationalExtend k ℓ G)
  exact (A.extensionBuilding ht hc hS e o oℓ h).map_smul g x

/-- A common translated source apartment and injectivity of the target chart give
injectivity on the reduced quotients. -/
theorem extensionBuilding_injective (he : 0 < e) (hcommon : D.HasCommonApartments)
    (hGℓ : IsConnectedReductive Gℓ) :
    Function.Injective (A.extensionBuilding ht hc hS e o oℓ h) := by
  let : MulAction (rationalPoints G) TargetBuilding :=
    MulAction.compHom TargetBuilding (rationalExtend k ℓ G)
  refine ApartmentQuotient.injective_of_common_translated_apartment D.sharpFixerFamily hcommon
    (A.extensionBuilding ht hc hS e o oℓ h) ?_
  intro x y hxy
  change A.extensionBuilding ht hc hS e o oℓ h (D.apartmentMap x) =
    A.extensionBuilding ht hc hS e o oℓ h (D.apartmentMap y) at hxy
  rw [A.extensionBuilding_apartment, A.extensionBuilding_apartment] at hxy
  exact A.apartmentExtension_injective hS e o oℓ he
    (E.apartmentMap_injective hGℓ A.isMaximal hxy)

end Langlands.Geometry.Building.QuasiSplitExtensionTorus
