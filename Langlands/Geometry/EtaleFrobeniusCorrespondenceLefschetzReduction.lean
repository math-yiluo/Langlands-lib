import Langlands.Geometry.CoefficientPresentationExistence
import Langlands.Geometry.EtaleFrobeniusCorrespondencePackage
import WeilConjectures.TraceFormula.ContractingGraph
import WeilConjectures.TraceFormula.FixedPointComponent
import WeilConjectures.TraceFormula.FrobeniusSupportedRestriction
import WeilConjectures.TraceFormula.LefschetzVerdier

/-! # The reduction of the λ-adic Lefschetz formula to package comparisons -/

noncomputable section

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry.ProEtale
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections EtaleInverseImage EtaleTorsorTrace LambdaAdicRealization
open Langlands.Shimura.Coefficients
open scoped BigOperators CategoryTheory.Functor CategoryTheory.Obj

universe u wX wC wR

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

attribute [local instance] boundedConstructibleBraiding

section FixedLoci

variable {Ω : Type u} [Field Ω] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar Ω).Prime]
  [Fact (ringChar Ω ≠ ℓ)] {X : Over (Spec (.of Ω))} [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] [IsSeparated X.hom]
  {𝒦 : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧}
  (c : Correspondence ℓ 𝒦)

/-- The equalizer of the two legs supplies a fixed locus of a correspondence. -/
private def equalizerFixedLocus : c.FixedLocus where
  F := equalizer c.c₁ c.c₂
  locallyOfFiniteType := by
    rw [← Over.w (equalizer.ι c.c₁ c.c₂)]
    infer_instance
  quasiCompact := by
    rw [← Over.w (equalizer.ι c.c₁ c.c₂)]
    infer_instance
  isSeparated := by
    rw [← Over.w (equalizer.ι c.c₁ c.c₂)]
    infer_instance
  ι := equalizer.ι _ _
  w := equalizer.condition _ _
  isLimit := equalizerIsEqualizer _ _

variable {c}

private theorem proper_fixedLocus (F : c.FixedLocus) [IsProper c.C.hom] : IsProper F.F.hom := by
  rw [← Over.w F.ι]
  infer_instance

private theorem disjoint_fixedPointRanges [IsAlgClosed Ω] (F : c.FixedLocus) :
    Pairwise fun y z : c.FixedRationalPoints ↦
      Disjoint (Set.range (F.liftPoint y.1 y.2).left.base)
        (Set.range (F.liftPoint z.1 z.2).left.base) := by
  intro y z hne
  rw [range_rationalPoint_left_base, range_rationalPoint_left_base, Set.disjoint_singleton]
  intro h
  apply hne
  apply Subtype.ext
  have he : (default : Spec (.of Ω)) = IsLocalRing.closedPoint Ω := Subsingleton.elim _ _
  have h' : F.liftPoint y.1 y.2 = F.liftPoint z.1 z.2 :=
    rationalPoint_ext (by simpa only [he] using h)
  simpa only [Correspondence.FixedLocus.liftPoint_ι] using congrArg (· ≫ F.ι) h'

private theorem cover_fixedPointRanges [IsAlgClosed Ω] (F : c.FixedLocus)
    [Fintype c.FixedRationalPoints] :
    ⋃ y : c.FixedRationalPoints, Set.range (F.liftPoint y.1 y.2).left.base = Set.univ := by
  let U := ⋃ y : c.FixedRationalPoints, Set.range (F.liftPoint y.1 y.2).left.base
  have hcl : IsClosed U := isClosed_iUnion_of_finite fun y ↦ by
    let := F.isClosedImmersion_left (F.liftPoint y.1 y.2)
    exact (F.liftPoint y.1 y.2).left.isClosedEmbedding.isClosed_range
  have hsub : closedPoints F.F.left ⊆ U := by
    intro t ht
    let x : RationalPoint F.F := Over.homMk (pointOfClosedPoint F.F.hom t ht)
      (pointOfClosedPoint_comp F.F.hom t ht)
    let y : c.FixedRationalPoints := ⟨x ≫ F.ι, by simp only [Category.assoc, F.w]⟩
    have hx : F.liftPoint y.1 y.2 = x := Fork.IsLimit.hom_ext F.isLimit (by
      change F.liftPoint y.1 y.2 ≫ F.ι = x ≫ F.ι
      rw [Correspondence.FixedLocus.liftPoint_ι])
    refine Set.mem_iUnion.mpr ⟨y, IsLocalRing.closedPoint Ω, ?_⟩
    rw [hx]
    exact pointOfClosedPoint_apply F.F.hom t ht _
  let : JacobsonSpace F.F.left := LocallyOfFiniteType.jacobsonSpace F.F.hom
  apply Set.Subset.antisymm (Set.subset_univ _)
  rw [← closure_closedPoints]
  exact hcl.closure_subset_iff.mpr hsub

end FixedLoci

/-- Comparison of the λ-adic operators with the pro-étale operators, and contraction on
support opens, suffice for the Lefschetz formula. -/
def FrobeniusCorrespondenceLefschetzReductionStatement : Prop :=
  LambdaAdicComparisonStatement.{u, wX, wC, wR} →
  FrobeniusCorrespondencePackageStatement.{u, wX, wC, wR} →
  EtaleFirstLegFrobeniusContractingStatement.{u} →
  FrobeniusCorrespondenceLefschetzStatement.{u, wX, wC, wR}

set_option maxHeartbeats 1200000 in
/-- Integrate the local trace classes on the fixed locus and descend the trace equality. -/
theorem frobeniusCorrespondenceLefschetz_of_comparison :
    FrobeniusCorrespondenceLefschetzReductionStatement.{u, wX, wC, wR} := by
  classical
  intro hcompare hpackage hcontract k _ _ Ω _ _ _ X₀ X C₀ f₀ _ _ pr s hX c₁ c₂ _ _ _ hlegs
    Γ _ _ P hP prC hC c₂' hc₂ hc₂' 𝒪 _ _ _ _ _ _ K _ _ _ hchar
    _ _ _ L v hL j hj Fj hFj hFjΩ
  let ℓ := ringChar (IsLocalRing.ResidueField 𝒪)
  let : Fact ℓ.Prime := ⟨FiniteField.ringChar_prime _⟩
  let : Fact (ringChar Ω).Prime :=
    ⟨Algebra.ringChar_eq k Ω ▸ FiniteField.ringChar_prime k⟩
  let : Fact (ringChar Ω ≠ ℓ) := ⟨Algebra.ringChar_eq k Ω ▸ Ne.symm hchar⟩
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  obtain ⟨A⟩ := CoefficientPresentationExistence.exists_coefficientPresentation
    (𝒪 := 𝒪) (ℓ := ℓ) rfl K
  obtain ⟨B⟩ := hcompare k Ω 𝒪 K ℓ rfl hchar.symm A
  let : IsFinite P.V.hom := hP.2.1
  let : IsProper s := MorphismProperty.of_isPullback (P := @IsProper) hX inferInstance
  let : IsProper (Over.mk s).hom := ‹IsProper s›
  let : LocallyOfFiniteType (Over.mk s).hom := inferInstanceAs (LocallyOfFiniteType s)
  let : QuasiCompact (Over.mk s).hom := inferInstanceAs (QuasiCompact s)
  let : IsSeparated (Over.mk s).hom := inferInstanceAs (IsSeparated s)
  let XΩ := SeparatedFiniteType.of (Over.mk s)
  let : IsProper XΩ.base.hom := ‹IsProper (Over.mk s).hom›
  let S := (B.realization.pull pr).obj (⟨L, hL⟩ : LisseSystems 𝒪 X₀)
  let φ : S.obj ⋙ inverseImage Fj 𝒪 ⟶ S.obj :=
    (Functor.associator L (inverseImage pr 𝒪) (inverseImage Fj 𝒪)).hom ≫
    Functor.whiskerLeft L (frobeniusCoefficient (𝒪 := 𝒪) f₀ pr Fj j hFj)
  let v' : S.obj ⋙ inverseImage c₂' 𝒪 ⟶ S.obj ⋙ inverseImage P.V.hom 𝒪 :=
    correspondenceCoefficient (pr := pr) (prC := prC) (L := L) hC.w.symm hc₂ v
  let 𝒦 := (B.realization.realize XΩ).obj S
  let c := packageCorrespondence s P hP hc₂' hFjΩ B.realization S φ v'
  let points : c.FixedRationalPoints ≃ fixedPoints s P.V.hom c₂' Fj :=
    packageFixedPointsEquiv s P hP hc₂' hFjΩ _ _
  let : IsProper c.C.hom := inferInstanceAs (IsProper (P.V.hom ≫ s))
  let : IsProper c.c₂.left := by
    change IsProper (c₂' ≫ Fj)
    have : IsProper ((c₂' ≫ Fj) ≫ s) := by
      rw [Category.assoc, hFjΩ, hc₂']
      infer_instance
    exact IsProper.of_comp (c₂' ≫ Fj) s
  let : HasRightDual ((boundedConstructibleLowerShriek ℓ (toPoint XΩ.base)).obj 𝒦) :=
    (nonempty_hasRightDual_point ℓ Ω _).some
  have H := hpackage k Ω X₀ X C₀ f₀ pr s hX c₁ c₂ hlegs Γ P hP prC hC c₂' hc₂ hc₂'
    𝒪 K ℓ rfl hchar.symm A B L v hL j hj Fj hFj hFjΩ
  obtain ⟨_, _, ⟨N, hN, hglobal⟩, hlocal⟩ := H
  let Φ : Over.mk s ⟶ Over.mk s := Over.homMk
    (hX.lift (pr ≫ f₀.modelFrobenius) s (by rw [Category.assoc, Scheme.Hom.modelFrobenius_comp, hX.w]))
    (hX.lift_snd _ _ _)
  have hΦpr : Φ.left ≫ pr = pr ≫ f₀.modelFrobenius := hX.lift_fst _ _ _
  have hΦ : IsModelFrobenius Φ f₀ pr :=
    ⟨hX, f₀.modelFrobenius, f₀.isFrobenius_modelFrobenius, hΦpr⟩
  have hpow : (frobeniusIterate Φ j).left = Fj := by
    apply hX.hom_ext
    · rw [frobeniusIterate_left, hFj]
      exact End.asHom_pow_comp_eq_comp_asHom_pow hΦpr j
    · exact (Over.w (frobeniusIterate Φ j)).trans hFjΩ.symm
  have htwist : c.c₂ = packageUntwistedSecondLeg s P c₂' hc₂' ≫ frobeniusIterate Φ j := by
    apply Over.OverMorphism.ext
    change c₂' ≫ Fj = c₂' ≫ (frobeniusIterate Φ j).left
    rw [hpow]
  let : Etale c.c₁.left := P.V.prop
  obtain ⟨hfinite, hrest⟩ := hcontract k Ω ℓ (Over.mk s) X₀ f₀ pr Φ hΦ 𝒦 c
    (packageUntwistedSecondLeg s P c₂' hc₂') j hj htwist
  let : Fintype c.FixedRationalPoints := Fintype.ofFinite _
  let : Finite (fixedPoints s P.V.hom c₂' Fj) := Finite.of_equiv _ points
  let F := equalizerFixedLocus c
  let : IsProper F.F.hom := proper_fixedLocus F
  let b (y : c.FixedRationalPoints) : RationalPoint F.F := F.liftPoint y.1 y.2
  let (y : c.FixedRationalPoints) : IsClosedImmersion (b y).left := F.isClosedImmersion_left _
  let (y : c.FixedRationalPoints) : IsOpenImmersion (b y).left := by
    obtain ⟨W, z, hz, hz', hW⟩ := hrest y
    exact (hW F).choose
  let scalar := (padicAlgClUnitEndRingHom ℓ (point Ω)).comp A.embedding
  have hterm (y : c.FixedRationalPoints) : (c.traceClass F).localTerm (b y) =
      scalar (lambdaTrace K (localOperator φ v' (points y).1 (points y).2.2)) := by
    obtain ⟨W, z, hz, hc, hW⟩ := hrest y
    let c' := c.restrictSupport W
    let G := equalizerFixedLocus c'
    let zG := G.liftPoint z hc.comp_c₁_eq_comp_c₂
    obtain ⟨hF, hW'⟩ := hW F
    obtain ⟨hG, hloc⟩ := hW' G
    let := hG
    let : IsClosedImmersion zG.left := G.isClosedImmersion_left zG
    let : HasRightDual ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
        (z ≫ c'.c₁)).obj 𝒦) := (nonempty_hasRightDual_point ℓ Ω _).some
    calc
      _ = (c'.traceClass G).localTerm zG := hloc
      _ = ((Correspondence.ofEnd _ (Correspondence.contractingStalkMap hc)).traceClass
          (Correspondence.fixedLocusOfEnd _)).integral :=
        Correspondence.localTerm_traceClass_eq_integral_of_isContractingAt G z hc zG
          (range_rationalPoint_left_base zG)
      _ = categoricalTrace (Correspondence.contractingStalkMap hc) :=
        Correspondence.integral_traceClass_ofEnd _
      _ = _ := hlocal y W z hz hc
  refine ⟨B.finiteDimensional XΩ S, inferInstance, N, hN, ?_⟩
  apply ((bijective_padicAlgClUnitEndRingHom_point ℓ Ω).1.comp A.embedding.injective)
  change scalar _ = scalar _
  rw [← show categoricalTrace c.globalOperator = scalar _ from hglobal]
  change End.of (MonoidalCategory.trace c.globalOperator) = _
  rw [c.trace_globalOperator_eq_sum_localTerm F (fun _ ↦ point Ω) b
    (disjoint_fixedPointRanges F) (cover_fixedPointRanges F)]
  simp only [hterm]
  let : Fintype (fixedPoints s P.V.hom c₂' Fj) := Fintype.ofFinite _
  rw [fixedPointSum, finsum_eq_sum_of_fintype]
  change _ = scalar.toAddMonoidHom
    (∑ y : fixedPoints s P.V.hom c₂' Fj, lambdaTrace K (localOperator φ v' y.1 y.2.2))
  rw [map_sum scalar.toAddMonoidHom]
  exact Equiv.sum_comp points (fun y ↦ scalar (lambdaTrace K (localOperator φ v' y.1 y.2.2)))

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
