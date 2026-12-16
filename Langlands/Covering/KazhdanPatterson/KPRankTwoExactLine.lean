import Langlands.Covering.KazhdanPatterson.KPRankTwoStandardUnitarity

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
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Aubert.General.RepresentedParabolic
open Filter Langlands.GroupScheme.RealTorusSpace
open scoped _root_.Topology
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  (J : ArthurTruncation.StandardIndex hG hi ν)
variable {K : Subgroup (AdelicGroupPoints F G)} (hK : ∀ S : ArthurTruncation.StandardIndex hG hi ν, IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs)
  (proj : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Standard.parabolicScheme i ν S.roots ⟶ Standard.leviScheme i ν S.roots)

local notation "H" => AdelicGroupPoints F G
local notation "Λ" => ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots)
local notation "AI" => ArthurTruncation.StandardIndex hG hi ν
local notation "P[" S "]" => Standard.parabolicScheme i ν (ArthurTruncation.StandardIndex.roots S)
local notation "M[" S "]" => Standard.leviScheme i ν (ArthurTruncation.StandardIndex.roots S)
local notation "p[" S "]" => Standard.parabolicHom i ν (ArthurTruncation.StandardIndex.roots S)
local notation "l[" S "]" => Standard.leviToParabolic i ν (ArthurTruncation.StandardIndex.roots S)
local notation "u[" S "]" => Standard.unipotentToParabolic i ν (ArthurTruncation.StandardIndex.roots S)
open scoped Classical TensorProduct
attribute [local irreducible] inducedHilbertSpace relativeSymmetricFamilySpace
local notation "Fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "X₁" => (Fin 1 → ℝ)
variable (er : (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (Standard.parabolicHom i ν J.roots))

private local instance (fam : StandardParabolicFamily F G) (S : Langlands.Global.StandardIndex F G fam.i fam.ν) :
    Mono (CommGroupScheme.groupHom (fam.f S)).hom.hom.left := (fam.standardPresentation S).mono_groupHom_f
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p StandardParabolicFamily.closedU
local notation "S₀" => familyIndex (Fam) J

/-- One threshold per central chart, independent of the pair of expansions.
The signs label the two Weyl actions on the relative line. -/
def ExactPairings (hρ : Function.Bijective (restrictToTorus F i ν ∅))
    (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (L : ∀ S : AI, LeviChart hG hi S hK) (α : characterLattice T) : Prop :=
  ∀ (Z : CentreChart (F := F) (i := i)), ∃ R₀ : ℝ, ∀ {v v' : H → ℂ} {f f' : C_c(H, ℂ)} {B B' : Λ → H → ℂ}
    (A : StandardExpansion hG hi D J hK rho hs hc proj v f B)
    (A' : StandardExpansion hG hi D J hK rho hs hc proj v' f' B'),
    let x := corootPath (L J).e er
    let W := weylGram hG hi D J hK rho hs hc proj (fun S => (L S).measure) (fun S => (L S).n)
      (fun S => (L S).e) (fun S => (L S).β) Z.c A A' x
    let P₀ := truncatedGram hG hi D J hρ hK₀ (fun S => (L S).n) (fun S => (L S).e) Z.measure x (corootVector D α) B B'
    ∃ (σ : Bool ≃ Fin (A.size J)) (σ' : Bool ≃ Fin (A'.size J)),
      (∀ b y, realWeylParameter l[J] (A.cw J (σ b)) (proj J) (er y).val = (er (lineAction b y)).val) ∧
      (∀ b y, realWeylParameter l[J] (A'.cw J (σ' b)) (proj J) (er y).val = (er (lineAction b y)).val) ∧
      (∀ b, W (σ false) (σ' false) b b = W (σ true) (σ' true) b b) ∧
      W (σ false) (σ' true) 0 0 = W (σ true) (σ' false) 0 0 ∧
      ExactDiagonal R₀ P₀ (W (σ false) (σ' false)) (W (σ true) (σ' true))
        (W (σ false) (σ' true)) (W (σ true) (σ' false))

include hν in
/-- Upgrade the compact estimates using positivity of the chosen compact. -/
theorem CompactPairings.exactPairings {α : characterLattice T}
    {hρ : Function.Bijective (restrictToTorus F i ν ∅)}
    {hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K}
    {L : ∀ S : ArthurTruncation.StandardIndex hG hi ν, LeviChart hG hi S hK}
    (hJ : J.roots = ∅) (hk : IsMaximalCompactSubgroup F G K)
    (hpos : ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      AdelicSiegelFactors.IsSiegelAlgebraicSetup F G T i ν T₀ j →
        AdelicSiegelFactors.IsPositiveTorusCompatible F G T i ν T₀ j K)
    (hN : 0 < N) (hr : IsClosedSubgroup rho)
    (hY : ∀ a ∈ simpleRelativeRoots i ν, 0 < RealTorusSpace.eval T a (corootVector D α))
    (h : CompactPairings hG hi D J hK rho hs hc proj er hρ hK₀ L α) :
    ExactPairings hG hi D J hK rho hs hc proj er hρ hK₀ L α := by
  intro Z
  obtain ⟨R₀, hR₀⟩ := exists_exactDiagonal hG hi hν D J hK rho hs hc proj er hρ hK₀ L Z
    hJ hk hpos hN hr _ hY
  refine ⟨R₀, ?_⟩
  intro v v' f f' B B' A A'
  obtain ⟨σ, σ', hσ, hσ', hd⟩ := h Z A A'
  exact ⟨σ, σ', hσ, hσ', hd.1, hd.2.1, hR₀ A A' _ _ _ _ hd⟩

/-- Joint spectral and exact Maass–Selberg data for a single compact and
one system of measures and coordinates. -/
def ExactLineData (α : characterLattice T) : Prop :=
  ∃ (K : Subgroup H) (hK : ∀ S : AI, IsIwasawaCompact p[S] K)
    (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅)) (proj : ∀ S : AI, P[S] ⟶ M[S])
    (er : X₁ ≃ₗ[ℝ] relativeParameterSpace (F := F) p[J]) (L : ∀ S : AI, LeviChart hG hi S hK),
    IsMaximalCompactSubgroup F G K ∧ (∀ S : AI, l[S] ≫ proj S = 𝟙 _) ∧
    (∀ y, realParameterPairing F P[J] (er y).val (toCharacterDual F i ν J.roots (corootVector D α)) = y 0) ∧
    LineBasis hG hi D J hK rho hs hc proj er (L J) ∧
    ExactPairings hG hi D J hK rho hs hc proj er hρ hK₀ L α

/-- A common basis for the spectral integral and the exact Maass–Selberg formula. -/
theorem exactLineData (α : (Fam).relativeSimpleRoots (Fam).bot)
    (hα : ∀ a : (Fam).relativeSimpleRoots (Fam).bot, a = α) (hJ : J.roots = ∅)
    (hN : 0 < N) (hr : IsClosedSubgroup rho) :
    ExactLineData hG hi (Fam).coroots J rho hs hc α.val := by
  let : Fintype (relativeWeylGroup (Fam).i) := @Fintype.ofFinite _ (hG.finite_relativeWeylGroup i hi)
  obtain ⟨K, hk, hk₀, hk', hpos, hbound⟩ := exists_truncationEstimate hG hi hν
  have hρ := bijective_restrictToTorus_minimal F G T i ν hG hi hν
  obtain ⟨pr, hp⟩ := exists_leviProjections hG hi hν
  obtain ⟨hΔ, er, her, ⟨w, d₀, hw, hne⟩, he⟩ := cutoffAtCoroot hG hi hν J hk' rho hs hc pr α hα hJ hp hk hN hr
  let D := (Fam).coroots
  obtain ⟨μM, hμ, hμ', n, e, β, hβ, κ, hκ, s, b, v, E, hv, hE, hcut⟩ := he
  let C : LeviChart hG hi J hk' := ⟨μM, hμ, hμ', n, e, β, hβ.1, hβ.2.1, hβ.2.2.2⟩
  obtain ⟨L, hL⟩ := extend_leviChart hG hi hν J hk' hk C
  refine ⟨K, hk', hk₀, hρ, pr, er, L, hk, hp, her, ?_, ?_⟩
  · rw [hL]
    refine ⟨hβ.2.2.1, κ, hκ, s, b, v, E, hv, ?_, ?_⟩
    · intro j f hf
      obtain ⟨D₀, hD, hreg, hser⟩ := hE j
      have hmin : IsMinimalParabolicSubgroup p[J] := by
        rw [hJ]
        exact Standard.isMinimalParabolicSubgroup_parabolicHom_of_genericMinimal i ν genericMinimalParabolic hG hi hν
      obtain ⟨B, hB, hright⟩ := exists_convolvedFamily ((Fam).standardPresentation S₀)
        ((Fam).isSplitTorus_splitComponent S₀) (Fam).isSplitTorus_torus hG (hk' J) rho hs hc
        ((Fam).isUnipotentRadical S₀) hN hr hk hmin (hv j).1 hD hreg hser hf
      have hsc := standardScattering hG hi hν D J hk' rho hs hc pr hp hk hr hB
      exact ⟨B, HasStandardScattering.expansion hG hi hν D J hk' rho hs hc pr hsc, hright⟩
    · exact eisensteinLineExpansion hG rho hs hc er κ E ((Fam).standardPresentation S₀)
        ((Fam).isSplitTorus_splitComponent S₀) (Fam).isSplitTorus_torus (hk' J)
        ((Fam).isUnipotentRadical S₀) hN hr hk hκ (v := v) (fun j => (hv j).1) hE hcut
  · apply CompactPairings.exactPairings hG hi hν D J hk' rho hs hc pr er hJ hk hpos hN hr
      (corootRay_positive D α.val (simpleRoots_singleton (Fam) α hα))
    intro Z v v' f f' B B' A A'
    let x := corootPath (L J).e er
    have hY := corootRay_positive D α.val (simpleRoots_singleton (Fam) α hα)
    have ht := hbound D hρ hk₀ hk' rho hs hc hr pr hp (fun S => (L S).measure)
      (fun S => ⟨(L S).haar, (L S).compat⟩) (fun S => (L S).n) (fun S => (L S).e)
      (fun S => (L S).β) (fun S => (L S).weight) Z.m Z.c Z.independent Z.span Z.measure Z.haar
      Z.s Z.log Z.disintegrate J A A' x (corootVector D α.val) x.continuous_of_finiteDimensional
      (corootPath_sub_mem hG hi hν J (L J).e er) hY
    exact TruncationEstimate.diagonal hG hi hν D J hk' rho hs hc pr hρ hk₀ (fun S => (L S).measure)
      (fun S => (L S).n) (fun S => (L S).e) (fun S => (L S).β) Z.c Z.measure A A' x α.val hJ hΔ hp er her
      (corootPath_apply (L J).e er) hw hne hk hpos hr Z.haar hY ht

section GLTwo
open Langlands.Aubert.General.RepresentedParabolic
open Langlands.Global.GeneralLinearStandardFamily Langlands.Global.AdelicBlockEisensteinGeometry

private local instance (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

variable (F : Type) [Field F] [NumberField F]
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)
local notation "𝓕" => family F 2
local notation "std" => MatrixRepresentation.standard (Fin 2) (CommRingCat.of F)

/-- Exact truncation and line expansion data for the same standard representation and coroot of GL₂. -/
theorem exists_borelExactLineData :
    ∃ (d : ℕ) (hs : SmoothOfRelativeDimension d (GLG).X.hom)
      (hc : AdelicDifferentialCommutator F GLG hs),
      Nonempty (CentreChart (F := F) (i := (𝓕).i)) ∧
      ExactLineData (𝓕).connectedReductive (𝓕).maximalSplit (𝓕).coroots
        (borelTruncationIndex F) std hs hc (borelRoot F).val := by
  obtain ⟨_, d, hs, hc, _⟩ := exists_borelPlancherel F
  have hr : IsClosedSubgroup std := by
    change IsClosedImmersion (𝟙 (GLG).X.left)
    infer_instance
  refine ⟨d, hs, hc, exists_centreChart (𝓕).connectedReductive (𝓕).maximalSplit, ?_⟩
  exact exactLineData (𝓕).connectedReductive (𝓕).maximalSplit (𝓕).generic
    (borelTruncationIndex F) std hs hc (borelRoot F) (borelRoot_unique F)
    (borelTruncationIndex_roots F) (by decide) hr

end GLTwo
end Langlands.KazhdanPatterson.RankTwoMoments
