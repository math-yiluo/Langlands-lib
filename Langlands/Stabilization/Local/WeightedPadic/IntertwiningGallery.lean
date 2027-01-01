import Langlands.Stabilization.Local.WeightedPadic.IntertwiningInjective
import Langlands.Representation.Plancherel.DynamicContinuedPairComposition

/-! # Composition on the compact picture for finite length unitary data -/

noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option quotPrecheck false

universe u uV
open Classical CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Stabilization.Local.WeightedPadic.StandardChart
open Plancherel
open Aubert.General Aubert.General.RepresentedParabolic Induction
open CompactInduction
open Plancherel.StandardIntertwining
open Plancherel Plancherel.DynamicOppositeStandardIntertwining
open Plancherel.DynamicCommonLeviComposition Plancherel.DynamicCommonLeviCompact
open Plancherel.DynamicCommonLeviContinuation Plancherel.ActualCommonLeviTensor
open Plancherel.ActualCommonLeviCompactTensor Plancherel.ActualCommonLeviV3
open Plancherel.DynamicCommonLeviPresentationComparison Plancherel.UnramifiedOperatorFamily

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2 dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup centralizerClosedImmersion centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel
  ambientMeasurable ambientBorel leviMeasurable leviBorel leviLocallyCompact parabolicLocallyCompact
open Plancherel.DynamicCommonLeviPresentations Plancherel.DynamicOppositeCanonicalScalar
open private Langlands.Plancherel.DynamicCommonLeviPresentations.comp_smul_of_conjugate
  from Langlands.Representation.Plancherel.DynamicContinuedPairComposition
open private separates compactMap map_cross
  from Langlands.Stabilization.Local.WeightedPadic.IntertwiningInjective

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {a : T.toGrp ⟶ parameterScheme χ}
  (hG : IsConnectedReductive G) (ha : IsSplitComponent a)
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (A : SmoothRep.{0, u, uV} ℂ (levi χ))
  (x y w : GalleryVertex χ)

set_option hygiene false in
local notation "Iwasawa[" x "]" => ∀ g : rationalPoints G, ∃ q : parabolic (x : GalleryVertex χ).val,
  ∃ k : K, g = (q : rationalPoints G) * (k : rationalPoints G)

variable (hxK : Iwasawa[x]) (hyK : Iwasawa[y]) (hwK : Iwasawa[w])
  (p : ContinuedPair χ hG K hK x.val x.property hxK y.val y.property hyK A)
  (q : ContinuedPair χ hG K hK y.val y.property hyK w.val w.property hwK A)
  (r : ContinuedPair χ hG K hK x.val x.property hxK w.val w.property hwK A)

set_option hygiene false in
local notation "H" => parameterScheme χ
set_option hygiene false in
local notation "hH" => parameterScheme_isConnectedReductive χ hG
set_option hygiene false in
local notation "d" => galleryVertexData hG ha
set_option hygiene false in
local notation "X" => unramifiedCharacters (normCharacters χ)
set_option hygiene false in
local notation "σ" => SmoothRep.pullback (parameterHomeomorph χ) A
set_option hygiene false in
local notation "σz" => fun z : X => SmoothRep.pullback (parameterHomeomorph χ) (twistObject χ z A)
set_option hygiene false in
local notation "J" => galleryIntegralOperator hG ha K hK
set_option hygiene false in
local notation "E" => compactRepresentedGalleryEquiv hG ha K hK A
set_option hygiene false in
local notation "Reg" => ((p.regularRegion ∩ q.regularRegion) ∩ r.regularRegion : Set X)
set_option hygiene false in
local notation "U₀" => CompactInductionPicture (commonDecomposition χ x.val x.property) K A
set_option hygiene false in
local notation "U₁" => CompactInductionPicture (commonDecomposition χ w.val w.property) K A

include ha hxK hyK hwK in
set_option backward.isDefEq.respectTransparency.types false in
private theorem uniform_gallery (hd : IsDistanceAdditive x.val y.val w.val) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (A : SmoothRep.{0,u,uV} ℂ (levi χ))
      (p : ContinuedPair χ hG K hK x.val x.property hxK y.val y.property hyK A)
      (q : ContinuedPair χ hG K hK y.val y.property hyK w.val w.property hwK A)
      (r : ContinuedPair χ hG K hK x.val x.property hxK w.val w.property hwK A),
      A.IsIrreducible → A.IsAdmissible →
      ∃ D : Set X, IsOpen D ∧ D.Nonempty ∧ ∀ z ∈ D, ∃ hz : z ∈ Reg,
        (q.presentation.continuedOperator ⟨z,hz.1.2⟩).comp
          (p.presentation.continuedOperator ⟨z,hz.1.1⟩) = c • r.presentation.continuedOperator ⟨z,hz.2⟩ := by
  classical
  obtain ⟨s, hs, hcomp⟩ := exists_galleryIntegralOperator_comp_smul.{u,uV} hG ha K hK x y w hd
  let a₀ := galleryQuotientChart hG ha K hK x y
  let a₁ := galleryQuotientChart hG ha K hK y w
  let a₂ := galleryQuotientChart hG ha K hK x w
  let c := (a₁.scale * a₀.scale * s) / a₂.scale
  have hc : 0 < c := div_pos (mul_pos (mul_pos a₁.scale_pos a₀.scale_pos) hs) a₂.scale_pos
  refine ⟨c, by exact_mod_cast hc.ne', fun A p q r hirr hadm => ?_⟩
  let sp := continuedPairGalleryScale hG ha K hK x y hxK hyK A p
  let sq := continuedPairGalleryScale hG ha K hK y w hyK hwK A q
  let sr := continuedPairGalleryScale hG ha K hK x w hxK hwK A r
  have hCoeff : (sq.val : ℂ) * (sp.val : ℂ) * (s : ℂ) = (c : ℂ) * (sr.val : ℂ) := by
    have he : sq.val * sp.val * s = c * sr.val :=
      (div_mul_cancel₀ _ sr.property.1.ne').symm
    exact_mod_cast he
  have hirr' : (σ).IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff A.representation (parameterHomeomorph χ)).mpr hirr
  have hadm' : (σ).IsAdmissible :=
    isAdmissible_comp_continuousMulEquiv A.representation (parameterHomeomorph χ) hadm
  let vertices : Finset (GalleryVertex χ) := {x, y, w}
  obtain ⟨b, hb, hpq⟩ := exists_generic_galleryRegular hG ha vertices σ hirr' hadm'
  let O := rationalUnramifiedPrincipalOpen H hH b
  have hOo : IsOpen O := isOpen_rationalUnramifiedPrincipalOpen H hH b
  have hOd : Dense O := dense_rationalUnramifiedPrincipalOpen H hH b hb
  have hReg : IsOpen Reg :=
    (p.presentation.regularRegion_isOpen.inter q.presentation.regularRegion_isOpen).inter
      r.presentation.regularRegion_isOpen
  have hpDense := continuation_regularRegion_dense H (parameterProjection_continuous χ) hH
    p.presentation p.nonempty_region
  have hqDense := continuation_regularRegion_dense H (parameterProjection_continuous χ) hH
    q.presentation q.nonempty_region
  have hrDense := continuation_regularRegion_dense H (parameterProjection_continuous χ) hH
    r.presentation r.nonempty_region
  have hRegDense : Dense Reg := (hpDense.inter_of_isOpen_right hqDense
    q.presentation.regularRegion_isOpen).inter_of_isOpen_right hrDense r.presentation.regularRegion_isOpen
  refine ⟨Reg ∩ O,hReg.inter hOo,(hRegDense.inter_of_isOpen_right hOd hOo).nonempty,
    fun z hz => ⟨hz.1,?_⟩⟩
  let zp : p.regularRegion := ⟨z, hz.1.1.1⟩
  let zq : q.regularRegion := ⟨z, hz.1.1.2⟩
  let zr : r.regularRegion := ⟨z, hz.1.2⟩
  have hPQ : ∀ j ∈ vertices, ∀ k ∈ vertices, representedIsPQRegular hG (d j) (d k) (σz z) :=
    (intrinsicGalleryCoefficient_twist χ A z).symm ▸ hpq z hz.2
  have hx : x ∈ vertices := by simp [vertices]
  have hy : y ∈ vertices := by simp [vertices]
  have hw : w ∈ vertices := by simp [vertices]
  have hpq₀ := hPQ x hx y hy
  have hpq₁ := hPQ y hy w hw
  have hpq₂ := hPQ x hx w hw
  have he₀ (v : U₀) :=
    (representedContinuedPairOperator_compact_apply hG ha K hK A x y hxK hyK p zp v).symm.trans
      (DFunLike.congr_fun (sp.property.2 zp hpq₀) (E x hxK z v))
  have he₁ (v : CompactInductionPicture (commonDecomposition χ y.val y.property) K A) :=
    (representedContinuedPairOperator_compact_apply hG ha K hK A y w hyK hwK q zq v).symm.trans
      (DFunLike.congr_fun (sq.property.2 zq hpq₁) (E y hyK z v))
  have he₂ (v : U₀) :=
    (representedContinuedPairOperator_compact_apply hG ha K hK A x w hxK hwK r zr v).symm.trans
      (DFunLike.congr_fun (sr.property.2 zr hpq₂) (E x hxK z v))
  exact Langlands.Plancherel.DynamicCommonLeviPresentations.comp_smul_of_conjugate
    (E x hxK z) (E y hyK z) (E w hwK z)
    (p.presentation.continuedOperator zp) (q.presentation.continuedOperator zq)
    (r.presentation.continuedOperator zr) (J (σz z) x y).toLinearMap
    (J (σz z) y w).toLinearMap (J (σz z) x w).toLinearMap
    _ _ _ _ _ hCoeff he₀ he₁ he₂ (DFunLike.congr_fun (hcomp (σz z) hpq₀ hpq₁ hpq₂))

private theorem commute_numerator {B : SmoothRep.{0,u,uV} ℂ (levi χ)}
    (p' : ContinuedPair χ hG K hK x.val x.property hxK y.val y.property hyK B)
    (U : A.representation.IntertwiningMap B.representation) (he : p'.region = p.region)
    (f : U₀) (z : X) (hz : z ∈ p'.regularRegion) :
    compactMap χ A K y.val y.property U (p.presentation.numerator z f) =
      p.presentation.denominator.val z • p'.presentation.continuedOperator ⟨z,hz⟩
        (compactMap χ A K x.val x.property U f) := by
  have h := map_cross χ hG A K hK x.val x.property hxK y.val y.property hyK p p' U he f z
  apply smul_right_injective _ (show p'.presentation.denominator.val z ≠ 0 from hz)
  dsimp only [RationalOperatorContinuationData.continuedOperator,LinearMap.smul_apply]
  rw [h,smul_comm (p'.presentation.denominator.val z),smul_inv_smul₀
    (show p'.presentation.denominator.val z ≠ 0 from hz)]

set_option hygiene false in
local notation "Starts[" v "," k "," v' "," k' "," p "]" =>
  ∀ B : SmoothRep.{0,u,uV} ℂ (levi χ), B.IsAdmissible → B.HasFiniteLength →
    IsUnitarizable B.representation → ∃ p' : ContinuedPair χ hG K hK
      (v : GalleryVertex χ).val (v).property k (v' : GalleryVertex χ).val (v').property k' B,
      p'.region = (p).region

include ha in
/-- One constant works for all parameters after clearing the three denominators. -/
theorem gallery_numerators (hd : IsDistanceAdditive x.val y.val w.val)
    (haA : A.IsAdmissible) (hf : A.HasFiniteLength) (hu : IsUnitarizable A.representation)
    (hp : Starts[x,hxK,y,hyK,p]) (hq : Starts[y,hyK,w,hwK,q]) (hr : Starts[x,hxK,w,hwK,r]) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (z : X) (f : U₀),
      r.presentation.denominator.val z • q.presentation.numerator z (p.presentation.numerator z f) =
        p.presentation.denominator.val z • q.presentation.denominator.val z •
          c • r.presentation.numerator z f := by
  obtain ⟨c,hc,hcomp⟩ := uniform_gallery.{u,uV} hG ha K hK x y w hxK hyK hwK hd
  refine ⟨c,hc,fun z f => ?_⟩
  apply sub_eq_zero.mp
  let g : U₁ := r.presentation.denominator.val z • q.presentation.numerator z (p.presentation.numerator z f)
    - p.presentation.denominator.val z • q.presentation.denominator.val z • c • r.presentation.numerator z f
  apply Subtype.ext
  apply Subtype.ext
  funext k
  change eval _ _ g k = 0
  by_contra hne
  obtain ⟨B,hi,hB,huB,U,hU⟩ := separates (compactOpenCofinal_of_nonarchimedean (levi χ)) A haA hf hu
    (eval _ _ g k) hne
  have hlen := SmoothRep.hasFiniteLength_of_isIrreducible hi
  obtain ⟨p',hep⟩ := hp B hB hlen huB
  obtain ⟨q',heq⟩ := hq B hB hlen huB
  obtain ⟨r',her⟩ := hr B hB hlen huB
  obtain ⟨D,ho,hn,hD⟩ := hcomp B p' q' r' hi hB
  let V := compactMap χ A K w.val w.property U
  have hleft := (q.presentation.polynomial.apply (p.presentation.polynomial f)).regular_smul
    r.presentation.denominator
  have hright := (((r.presentation.polynomial f).linearMap
    (c • LinearMap.id : U₁ →ₗ[ℂ] U₁)).regular_smul q.presentation.denominator).regular_smul
      p.presentation.denominator
  have hpoly := rationalUnramifiedPolynomial_eq_zero_of_isOpen H (parameterProjection_continuous χ) hH
    ho hn (show D ⊆ Set.univ from fun _ _ => Set.mem_univ _) _ ((hleft.sub hright).linearMap V)
  apply hU
  suffices hv : ∀ t (ht : t ∈ D), V (r.presentation.denominator.val t •
      q.presentation.numerator t (p.presentation.numerator t f) -
      p.presentation.denominator.val t • q.presentation.denominator.val t •
        c • r.presentation.numerator t f) = 0 from
    congrArg (fun g : CompactInductionPicture (commonDecomposition χ w.val w.property) K B =>
      Induction.eval _ _ g k) (hpoly hv ⟨z,Set.mem_univ _⟩)
  intro t ht
  obtain ⟨hz,he⟩ := hD t ht
  have ht' := DFunLike.congr_fun he (compactMap χ A K x.val x.property U f)
  rw [LinearMap.comp_apply,LinearMap.smul_apply] at ht'
  unfold V
  rw [map_sub,map_smul,map_smul,map_smul,map_smul,
    commute_numerator hG K hK A y w hyK hwK q q' U heq _ _ hz.1.2,
    commute_numerator hG K hK A x y hxK hyK p p' U hep _ _ hz.1.1,
    commute_numerator hG K hK A x w hxK hwK r r' U her _ _ hz.2,map_smul,ht',
    smul_comm (q.presentation.denominator.val t) (p.presentation.denominator.val t),
    smul_comm (r.presentation.denominator.val t) (p.presentation.denominator.val t),
    smul_comm (r.presentation.denominator.val t) (q.presentation.denominator.val t),
    smul_comm (r.presentation.denominator.val t) c,sub_self]

end Langlands.Stabilization.Local.WeightedPadic.StandardChart
