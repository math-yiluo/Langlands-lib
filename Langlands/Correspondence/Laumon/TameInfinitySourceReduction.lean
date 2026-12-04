import Langlands.Correspondence.Laumon.FourierKernelConvolution
import Langlands.Correspondence.Laumon.TameInfinityBlowUp
import Langlands.Correspondence.Laumon.TameInfinityGenericVanishing

/-!
# The isolated source stalk on the tame infinity chart

Weakly étale base change through the geometric generic fibre identifies the nearby cycles
of the generic direct image with those of the direct image on the strict chart. The target
and the source origins correspond under the special-fibre map. The isolated-support lemma
then transfers vanishing at the target origin to the source origin.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ArtinSchreierTrace AlgebraicGeometry.ProEtale
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Transfer

variable {k : Type u} [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ringChar k ≠ ℓ)
  {A : Type u} [CommRing A] (rι : A →+* endStrictRing k) {X Y : Scheme.{u}}
  (g : Y ⟶ Spec (.of A)) (h : X ⟶ Y) {f : X ⟶ Spec (.of A)} (hf : h ≫ g = f)

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "D[" Z "]" => DerivedCategory
  (Mod (Sheaf (Scheme.ProEt.topology Z) Ab) (condensedRingObj Λ Z))

omit [Finite k] in
private theorem strictChartMap_congr {h₁ h₂ : X ⟶ Y} {a₁ : h₁ ≫ g = f} {a₂ : h₂ ≫ g = f}
    (e : h₁ = h₂) : strictChartMap rι h₁ a₁ = strictChartMap rι h₂ a₂ := by
  subst h₂
  rfl

omit [Finite k] in
private theorem compactificationChartMap_comp (c : Compactification h) :
    compactificationChartOpen rι g c ≫ compactificationChartProper rι g c =
      strictChartMap rι (f₂ := g) h rfl :=
  (strictChartMap_comp rι c.i (compactification_i_structure g c) c.g
    (rfl : c.g ≫ g = c.g ≫ g)).trans
    (strictChartMap_congr rι g c.comm.symm)

variable [LocallyOfFiniteType (strictChartStructure rι f)]
  [QuasiCompact (strictChartStructure rι f)]
  [IsSeparated (strictChartStructure rι f)] [LocallyOfFiniteType (strictChartStructure rι g)]
  [QuasiCompact (strictChartStructure rι g)] [IsSeparated (strictChartStructure rι g)]

include hℓ in
/-- If the stalk on the source special fibre satisfies the isolation hypotheses, then zero
nearby cycles at its target point for the strict direct image imply zero nearby cycles at the
source point. -/
theorem isZero_sourceNearbyStalk_of_isZero_targetNearbyStalk
    (hs : IsolatedNearbyCyclesSummandStatement.{u})
    (hp : IsProper (strictChartGenericMap rι h hf)) (c : Compactification h)
    (K : D[strictChart rι f]) (hK : boundedConstructible (condensedRingObj Λ (strictChart rι f)) K)
    {F : Type u} [Field F] [IsSepClosed F] (x : Spec (.of F) ⟶ strictChartSpecial rι f)
    (hx : IsClosed ({x (IsLocalRing.closedPoint F)} : Set (strictChartSpecial rι f)))
    (hiso : ∃ U : (strictChartSpecial rι f).Opens, x (IsLocalRing.closedPoint F) ∈ U ∧
      ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (w : Spec (.of Ω) ⟶ strictChartSpecial rι f),
        w (IsLocalRing.closedPoint Ω) ∈ U →
        strictChartSpecialMap rι h hf (w (IsLocalRing.closedPoint Ω)) =
          strictChartSpecialMap rι h hf (x (IsLocalRing.closedPoint F)) →
        w (IsLocalRing.closedPoint Ω) ≠ x (IsLocalRing.closedPoint F) →
        IsZero (L((w)^*⟦Λ⟧).obj (((traitNearbyModel rι f).nearbyCycles Λ).obj K)))
    (hz : IsZero (L((x ≫ strictChartSpecialMap rι h hf)^*⟦Λ⟧).obj
      (((traitNearbyModel rι g).nearbyCycles Λ).obj
        (R((strictChartMap rι h hf)_*⟦Λ⟧).obj K)))) :
    IsZero (L((x)^*⟦Λ⟧).obj (((traitNearbyModel rι f).nearbyCycles Λ).obj K)) := by
  subst f
  obtain ⟨_, hcmp, hsplit⟩ := hs ℓ k hℓ A rι X Y g h hp c K hK
  let P := (traitNearbyModel rι g).nearbyCycles Λ
  let Fst := L((x ≫ strictChartSpecialMap rι (f₂ := g) h rfl)^*⟦Λ⟧)
  let C := R((compactificationChartProper rι g c)_*⟦Λ⟧).obj (compactifiedZeroExtension rι Λ g c K)
  let e := P.mapIso (eqToIso (congrArg (fun m ↦ R((m)_*⟦Λ⟧).obj K)
    (compactificationChartMap_comp rι g h c)))
  have hz' : IsZero (Fst.obj (P.obj C)) := hz.of_iso
    (Fst.mapIso (asIso (compactifiedNearbyComparison rι Λ g c K) ≪≫ e))
  have := hsplit F x hx hiso
  exact IsZero.of_epi (isolatedNearbyStalkRestriction rι Λ g c x K) hz'

end Transfer

section Comparison

variable (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "D[" Z "]" => DerivedCategory
  (Mod (Sheaf (Scheme.ProEt.topology Z) Ab) (condensedRingObj Λ Z))
local notation "X" => tameInfinityChart k
local notation "rι" => endStrictRingHom k
local notation "p" => tameInfinityProjection k
local notation "h" => tameInfinityBlowUpMap k
local notation "hv" => tameInfinityBlowUpMap_over k
local notation "a" => tameInfinityGenericToChart k
local notation "G" => tameInfinityGenericNearbyModel k
local notation "M" => traitNearbyModel rι p
local notation "H" => strictChartMap rι h hv
local notation "Hη" => tameInfinityBlowUpGenericMap k
local notation "Hg" => traitNearbyGenericMap rι h hv
local notation "π" => strictChartProjection rι p
local notation "x" => tameInfinityStrictPoint k

private def geometricInputsIso (B : D[X]) :
    L(((G).ε)^*⟦Λ⟧).obj (L((a)^*⟦Λ⟧).obj B) ≅
      L(((M).ε)^*⟦Λ⟧).obj (strictChartPullback Λ rι p B) :=
  ((leftDerivedUpperStarCompOfEq Λ (tameInfinityGenericToChart_comp k)).app B).symm ≪≫
    (leftDerivedUpperStarComp Λ (M).ε π).app B

private def geometricGenericDirectImageIso (B : D[X]) :
    L(((G).ε)^*⟦Λ⟧).obj (R((Hη)_*⟦Λ⟧).obj (L((a)^*⟦Λ⟧).obj B)) ≅
      L(((M).ε)^*⟦Λ⟧).obj (R((H)_*⟦Λ⟧).obj (strictChartPullback Λ rι p B)) := by
  let s := isPullback_tameInfinityBlowUpGeometricGenericMap k
  let t := isPullback_traitNearbyGenericMap rι h hv
  haveI hG : WeaklyEtale (G).ε := weaklyEtale_tameInfinityGenericNearbyModel_input k
  haveI hG' : @WeaklyEtale (traitNearbyGeneric rι p) (tameInfinityGenericChart k) (G).ε := hG
  haveI : IsIso (baseChangeMap Λ s.toCommSq) := isIso_baseChangeMap_of_weaklyEtale Λ s
  haveI : IsIso (baseChangeMap Λ t.toCommSq) :=
    @isIso_baseChangeMap_of_weaklyEtale Λ _ _ _ _ _ _ _ _ _ _ t
      (weaklyEtale_traitNearbyModel_ε rι) (weaklyEtale_traitNearbyModel_ε rι)
  exact (asIso (baseChangeMap Λ s.toCommSq)).app (L((a)^*⟦Λ⟧).obj B) ≪≫
    R((Hg)_*⟦Λ⟧).mapIso (geometricInputsIso k ℓ B) ≪≫
    ((asIso (baseChangeMap Λ t.toCommSq)).app (strictChartPullback Λ rι p B)).symm

/-- The arithmetic generic direct image and the strict chart direct image give the same nearby
cycles. Each is pulled back to the geometric generic fibre by weakly étale base change. -/
def tameInfinityGenericDirectImageNearbyIso (B : D[X]) :
    ((G).nearbyCycles Λ).obj (R((Hη)_*⟦Λ⟧).obj (L((a)^*⟦Λ⟧).obj B)) ≅
      ((M).nearbyCycles Λ).obj (R((H)_*⟦Λ⟧).obj (strictChartPullback Λ rι p B)) :=
  (R(((M).j)_*⟦Λ⟧) ⋙ L(((M).i)^*⟦Λ⟧)).mapIso (geometricGenericDirectImageIso k ℓ B)

variable [Fintype k] [Fact (ringChar k ≠ ℓ)]

private theorem isZero_tameInfinitySourceStalk_of_isZero_genericStalk
    (hs : IsolatedNearbyCyclesSummandStatement.{u})
    (B : D[X]) (hB : boundedConstructible (condensedRingObj Λ X) B)
    (hzero : IsZero (L((x)^*⟦Λ⟧).obj
      (((G).nearbyCycles Λ).obj (R((Hη)_*⟦Λ⟧).obj (L((a)^*⟦Λ⟧).obj B)))))
    (hiso : let := strictResidueField k
      ∀ (F : Type u) [Field F] [IsSepClosed F] (w : Spec (.of F) ⟶ strictChartSpecial rι p),
        w (IsLocalRing.closedPoint F) ≠ x (IsLocalRing.closedPoint (strictResidueRing k)) →
        IsZero (arithmeticNearbyStalk Λ (ι := rι) (f := p) B w)) :
    IsZero (arithmeticNearbyStalk Λ (ι := rι) (f := p) B x) := by
  let := strictResidueField k
  have : IsSepClosed (strictResidueRing k) := isSepClosed_strictResidueRing (k := k)
  let K := strictChartPullback Λ rι p B
  have hK : boundedConstructible (condensedRingObj Λ (strictChart rι p)) K :=
    boundedConstructible_leftDerivedUpperStar_obj_of_scheme Λ π B hB
  have h0 : IsZero (L((x)^*⟦Λ⟧).obj (((M).nearbyCycles Λ).obj (R((H)_*⟦Λ⟧).obj K))) :=
    hzero.of_iso (L((x)^*⟦Λ⟧).mapIso (tameInfinityGenericDirectImageNearbyIso k ℓ B)).symm
  have hzero' : IsZero (L((x ≫ strictChartSpecialMap rι h hv)^*⟦Λ⟧).obj
      (((M).nearbyCycles Λ).obj (R((H)_*⟦Λ⟧).obj K))) :=
    (congrArg (fun m ↦ IsZero (L((m)^*⟦Λ⟧).obj (((M).nearbyCycles Λ).obj (R((H)_*⟦Λ⟧).obj K))))
      (tameInfinityStrictPoint_comp_specialMap k)).mpr h0
  have hx : IsClosed ({x (IsLocalRing.closedPoint (strictResidueRing k))} :
      Set (strictChartSpecial rι p)) := isClosed_tameInfinityStrictPoint k
  change IsZero (L((x)^*⟦Λ⟧).obj (((M).nearbyCycles Λ).obj K))
  exact isZero_sourceNearbyStalk_of_isZero_targetNearbyStalk ℓ (Fact.out : ringChar k ≠ ℓ)
    rι p h hv hs (isProper_tameInfinityBlowUpStrictGenericMap k)
    (tameInfinityBlowUpCompactification k) K hK x hx
    ⟨⊤, trivial, fun F _ _ w _ _ hw ↦ hiso F w hw⟩ hzero'

variable (n : ℕ) [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)
  (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (ψ : AddChar k (PadicAlgCl ℓ))

private theorem boundedConstructible_laumonArtinSchreier (U : Scheme.{u}) [U.Over (Spec (.of k))]
    (hψ : ψ ≠ 1) (b : Γ(U, ⊤)) :
    boundedConstructible (condensedRingObj Λ U)
      ((DerivedCategory.singleFunctor _ 0).obj
        (condensedArtinSchreierSheafOf Λ k U (condensedFourierCharacter k ℓ ψ) b)) := by
  refine boundedConstructible_singleFunctor_zero_obj _ _
    (IsLocallyFree.isConstructibleModuleObject ?_)
  obtain ⟨_, ⟨V, hV⟩, _⟩ := condensedArtinSchreierSheafOf_lisse_tensor_inv k ℓ U
    (condensedFourierCharacter k ℓ ψ) (condensedFourierCharacter_ne_one k ℓ ψ hψ) b b
  apply (isLocallyFree_iff _).2
  exact ⟨V, fun j ↦ ⟨1, ⟨(hV j).some ≪≫
    (biproductUniqueIso (fun _ : Fin 1 ↦ Mod.regular (condensedRingObj Λ (V.X j)))).symm⟩⟩⟩

/-- The zero-extended tame Fourier kernel on the arithmetic chart is bounded constructible. -/
theorem boundedConstructible_tameInfinityKernel (hψ : ψ ≠ 1) :
    boundedConstructible (condensedRingObj Λ X) (tameInfinityKernel k ℓ n hζ₀ χ ψ) := by
  let U := tameInfinityKernelOpen k
  have : IsNoetherian X := isNoetherian_of_locallyOfFiniteType p
  have : TopologicalSpace.NoetherianSpace U.toScheme :=
    U.ι.isOpenEmbedding.isInducing.noetherianSpace
  let : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ p ≫ endTraitBase k⟩
  unfold tameInfinityKernel
  exact boundedConstructible_mapDerivedCategory_openImmersionLowerShriek_obj Λ U.ι _
    (boundedConstructible_tensorObj (tensorHypotheses_padicAlgClRingObj ℓ).lisseTensorHypotheses
      (boundedConstructible_leftDerivedUpperStar_obj_of_scheme Λ _ _
        (boundedConstructible_kummerLine k ℓ n hζ₀ χ))
      (boundedConstructible_laumonArtinSchreier k ℓ ψ U.toScheme hψ _))

/-- Nearby-stalk vanishing on the strict source chart away from its origin. -/
def TameInfinityKernelOffOriginVanishing : Prop :=
  let := strictResidueField k
  ∀ (F : Type u) [Field F] [IsSepClosed F] (w : Spec (.of F) ⟶ strictChartSpecial rι p),
    w (IsLocalRing.closedPoint F) ≠ x (IsLocalRing.closedPoint (strictResidueRing k)) →
    IsZero (arithmeticNearbyStalk Λ (ι := rι) (f := p) (tameInfinityKernel k ℓ n hζ₀ χ ψ) w)

/-- The vanishing at the source origin follows from the vanishing at the target origin and
away from the source origin by the isolated-summand lemma. -/
theorem isZero_tameInfinitySourceStalk_of_vanishing
    (hs : IsolatedNearbyCyclesSummandStatement.{u}) (hψ : ψ ≠ 1)
    (hzero : TameInfinityGenericNearbyStalkVanishing k ℓ n hζ₀ χ ψ)
    (hiso : TameInfinityKernelOffOriginVanishing k ℓ n hζ₀ χ ψ) :
    IsZero (arithmeticNearbyStalk Λ (ι := rι) (f := p) (tameInfinityKernel k ℓ n hζ₀ χ ψ) x) :=
  isZero_tameInfinitySourceStalk_of_isZero_genericStalk k ℓ hs (tameInfinityKernel k ℓ n hζ₀ χ ψ)
    (boundedConstructible_tameInfinityKernel k ℓ n hζ₀ χ ψ hψ) hzero hiso

end Comparison

end Langlands.Henniart.Laumon
