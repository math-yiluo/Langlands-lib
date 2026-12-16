import Langlands.Covering.KazhdanPatterson.KPRankTwoLeviLine
import Langlands.Covering.KazhdanPatterson.KPRankTwoCutoffScattering

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported ENNReal NNReal InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration
section Family
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "B" => fam.bot
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
private local instance (J : Idx) : Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left :=
  (fam.standardPresentation J).mono_groupHom_f

variable [Fintype (relativeWeylGroup fam.i)]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : ∀ J, IsIwasawaCompact (fam.p J) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs)

attribute [local instance] StandardParabolicFamily.closedU

/-- The minimal packet transform at an arbitrary common maximal Iwasawa compact. -/
theorem rankOneMinimalPlancherel (α : fam.relativeSimpleRoots B) (hα : ∀ β : fam.relativeSimpleRoots B, β = α)
    (hN : 0 < N) (hr : IsClosedSubgroup rho) (hk : IsMaximalCompactSubgroup F G K) :
    MinimalPlancherel fam hK rho hs hc α := by
  refine minimalPlancherel fam hK rho hs hc α hα hN hr hk ?_
  have ha := simpleRoots_singleton fam α hα
  refine discrete_orthogonal_of_two_parabolics fam hK rho hs hc hk hr ?_ ?_
  · intro he
    have he' : ∅ = simpleRelativeRoots fam.i fam.ν := congrArg Subtype.val he
    rw [ha] at he'
    exact Set.singleton_ne_empty α.val he'.symm
  · intro J
    rcases J.val.eq_empty_or_nonempty with h | ⟨β, hβ⟩
    · exact Or.inl (Subtype.ext h)
    right
    refine le_antisymm (fam.le_top J) ?_
    change simpleRelativeRoots fam.i fam.ν ⊆ J.val
    have hβ' := J.property hβ
    rw [ha] at hβ'
    exact ha.le.trans (Set.singleton_subset_iff.mpr ((Set.mem_singleton_iff.mp hβ') ▸ hβ))

/-- Transport the spectral coordinate and reflection to any presentation of the empty index. -/
theorem MinimalPlancherel.leviAtIndex (α : fam.relativeSimpleRoots B)
    (h : MinimalPlancherel fam hK rho hs hc α) (J : Idx) (hJ : J.val = ∅)
    (hcomm : ∀ x y : AdelicGroupPoints F (fam.M J), x * y = y * x)
    (hN : 0 < N) (hr : IsClosedSubgroup rho) (hk : IsMaximalCompactSubgroup F G K)
    (pr : fam.P J ⟶ fam.M J) (hpr : fam.l J ≫ pr = 𝟙 _) :
    ∃ (a : fam.relativeSimpleRoots J) (er : (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (fam.p J)),
      a.val = α.val ∧ (∀ x, realParameterPairing F (fam.P J) (er x).val (fam.relativeCoroot J a) = x 0) ∧
      (∃ (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (d₀ : fam.M J ⟶ fam.M J),
        IsWeylConjugation (fam.p J) (fam.l J) (fam.p J) (fam.l J) w d₀ ∧
        weylParameter (fam.l J) d₀ pr ≠ weylParameter (fam.l J) (𝟙 _) pr) ∧
      LeviLineExpansion (iU := fam.iU J) (fam.standardPresentation J)
        (fam.isSplitTorus_splitComponent J) fam.isSplitTorus_torus fam.connectedReductive (hK J) rho hs hc er := by
  have he : J = B := Subtype.ext hJ
  subst J
  obtain ⟨er, her, hcut⟩ := h
  obtain ⟨d₀, hw, hne⟩ := minimalReflection_parameter fam α hpr
  refine ⟨α, er, rfl, her, ⟨_, d₀, hw, hne⟩, ?_⟩
  exact leviLineExpansion (fam.standardPresentation B) (fam.isSplitTorus_splitComponent B)
    fam.isSplitTorus_torus fam.connectedReductive (hK B) rho hs hc er (minimalReflection fam α).val
    (fam.isCompatible B).parabolic (fam.isCompatible B).levi hcomm (fam.isUnipotentRadical B)
    (fam.isIso_subgroupMultiplication_levi_radical B) hN hr hk hcut

end Family
open Langlands.Global
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Aubert.General.RepresentedParabolic

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  (J : ArthurTruncation.StandardIndex hG hi ν)
private local instance (fam : StandardParabolicFamily F G) (S : Langlands.Global.StandardIndex F G fam.i fam.ν) :
    Mono (CommGroupScheme.groupHom (fam.f S)).hom.hom.left := (fam.standardPresentation S).mono_groupHom_f
local notation "AI" => ArthurTruncation.StandardIndex hG hi ν
local notation "Fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "idxA" => familyIndex (Fam)
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p StandardParabolicFamily.closedU
local notation "X₁" => (Fin 1 → ℝ)
local notation "P₀" => Standard.parabolicScheme i ν J.roots
local notation "p₀" => Standard.parabolicHom i ν J.roots
variable [Fintype (relativeWeylGroup (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).i)]
variable {K : Subgroup (AdelicGroupPoints F G)} (hK : ∀ S : ArthurTruncation.StandardIndex hG hi ν, IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs)
  (proj : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Standard.parabolicScheme i ν S.roots ⟶ Standard.leviScheme i ν S.roots)

local notation "H" => AdelicGroupPoints F G
local notation "Λ" => ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots)
local notation "S₀" => idxA J
local notation "M₀" => Standard.leviScheme i ν J.roots
local notation "l₀" => Standard.leviToParabolic i ν J.roots
local notation "u₀" => Standard.unipotentToParabolic i ν J.roots
open scoped Classical

/-- A Levi eigenbasis expansion in the coordinate and Weyl normalization of truncation. -/
def LeviCorootData (α : (Fam).relativeSimpleRoots (Fam).bot) : Prop :=
  simpleFinset ν hG hi \ J.val = {α.val} ∧
  ∃ er : X₁ ≃ₗ[ℝ] relativeParameterSpace (F := F) p₀,
    (∀ x, realParameterPairing F P₀ (er x).val (toCharacterDual F i ν J.roots
      (corootVector (Fam).coroots α.val)) = x 0) ∧
    (∃ (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (d₀ : M₀ ⟶ M₀),
      IsWeylConjugation p₀ l₀ p₀ l₀ w d₀ ∧ weylParameter l₀ d₀ (proj J) ≠ weylParameter l₀ (𝟙 _) (proj J)) ∧
    LeviLineExpansion (iU := (Fam).iU S₀) ((Fam).standardPresentation S₀)
      ((Fam).isSplitTorus_splitComponent S₀) (Fam).isSplitTorus_torus hG (hK J) rho hs hc er

theorem leviCorootData (α : (Fam).relativeSimpleRoots (Fam).bot)
    (hα : ∀ a : (Fam).relativeSimpleRoots (Fam).bot, a = α) (hJ : J.roots = ∅)
    (hcomm : ∀ x y : AdelicGroupPoints F M₀, x * y = y * x)
    (hp : ∀ S : AI, Standard.leviToParabolic i ν S.roots ≫ proj S = 𝟙 _)
    (hk : IsMaximalCompactSubgroup F G K) (hN : 0 < N) (hr : IsClosedSubgroup rho) :
    LeviCorootData hG hi hν J hK rho hs hc proj α := by
  have hKI := familyIwasawa hG hi hν hK
  have hmin := rankOneMinimalPlancherel (Fam) hKI rho hs hc α hα hN hr hk
  obtain ⟨a, er, ha, he, hw, he'⟩ := MinimalPlancherel.leviAtIndex (Fam) hKI rho hs hc α hmin
    S₀ hJ hcomm hN hr hk (proj J) (hp J)
  refine ⟨?_, er, fun x => ?_, hw, he'⟩
  · have hsimp : simpleRelativeRoots i ν = {α.val} := simpleRoots_singleton (Fam) α hα
    have hz : J.val = ∅ := Finset.coe_injective (hJ.trans Finset.coe_empty.symm)
    rw [hz, Finset.sdiff_empty]
    ext z
    rw [mem_simpleFinset, hsimp, Finset.mem_singleton, Set.mem_singleton_iff]
  · rw [← ha]
    exact (corootPairing_eq hG hi hν J a _).trans (he x)

end Langlands.KazhdanPatterson.RankTwoMoments
