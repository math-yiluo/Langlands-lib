import Langlands.Global.AdelicLeviRegularizedPairingCentreAdjointStatement
import Langlands.Global.AdelicLeviRegularizedPairingZeroFactor
import Langlands.Global.AdelicLeviTwistedPairingParameterTwist
import Langlands.Global.AdelicNestedExponentPairingProof
import Langlands.Global.AdelicStandardConstantTermTwist
import Langlands.Global.AdelicCuspidalTestAlgebra
import Langlands.Global.AdelicParameterTwistAutomorphy
import Langlands.Global.CuspidalTestExpansion.PieceTranslates

/-! # Vanishing by a single centre adjunction -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints InfiniteAdelicGroupPoints
  Automorphic.GroupSchemeFunctions ArthurTruncation ArthurParabolicSpaces

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i)

local notation "fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "A" => AdelicGroupPoints F G
local notation "Idx" => Langlands.Global.StandardIndex F G i ν
local notation "Λ(" R ")" => ComplexCharacterParameter F ((fam).P R)

set_option backward.isDefEq.respectTransparency true in
omit [Mono i.hom.hom.left] in
/-- Automorphy on a standard parabolic quotient is preserved by height twists, for an
arbitrary standard parabolic family. -/
private theorem isAutomorphicOn_parameterTwist_family (𝓕 : StandardParabolicFamily F G)
    (I : StandardIndex F G 𝓕.i 𝓕.ν) [IsClosedImmersion (𝓕.p I).hom.hom.left]
    {K : Subgroup (AdelicGroupPoints F G)}
    (hKI : IsIwasawaCompact (𝓕.p I) K) (hmax : IsMaximalCompactSubgroup F G K)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hs : SmoothOfRelativeDimension d G.X.hom) (hρG : IsClosedSubgroup rho) {φ : A → ℂ}
    (hφ : 𝓕.IsAutomorphicOn hs (K.comap (ofInfinite F G).toMonoidHom) rho I φ) (lam : ComplexCharacterParameter F (𝓕.P I)) :
    𝓕.IsAutomorphicOn hs (K.comap (ofInfinite F G).toMonoidHom) rho I (hKI.parameterTwist φ lam) := by
  obtain ⟨hleft, hsm, hfin, hcen, hgrowth⟩ := hφ
  exact ⟨hKI.isLeftInvariantUnder_parameterTwist (𝓕.iU I) (𝓕.l I)
      (𝓕.isUnipotentRadical I).1.isUnipotent hleft lam,
    hKI.isAdelicSmoothFunction_parameterTwist hmax hs hsm lam,
    hKI.isInfiniteSubgroupFiniteFunction_parameterTwist hfin lam,
    parameterTwistCenterFinite F G 𝓕 I K hKI hmax hs _ φ
      (fun x hx g => hleft x (Subgroup.mem_sup_left hx) g) hsm hcen lam,
    hKI.hasModerateGrowthFunction_parameterTwist rho hρG hgrowth lam⟩

/-- A central element of the archimedean enveloping algebra transported along an equality of
group schemes, with the values at `1` of its action and of the action of its adjoint. -/
private theorem exists_envelopingCenter_transport {X Y : GroupScheme (Spec (CommRingCat.of F))}
    (h : X = Y) [iX : IsAffine X.X.left] [iY : IsAffine Y.X.left] {d : ℕ}
    (hX : SmoothOfRelativeDimension d X.X.hom) (hY : SmoothOfRelativeDimension d Y.X.hom)
    (cX : AdelicDifferentialCommutator F X hX) (cY : AdelicDifferentialCommutator F Y hY)
    (z : AdelicEnvelopingCenter F X hX) :
    ∃ z' : AdelicEnvelopingCenter F Y hY,
      ∀ (f : InfiniteAdelicGroupPoints F X → ℂ) (hf : f ∈ InfinitePlotSmoothFunctions F X)
        (f' : InfiniteAdelicGroupPoints F Y → ℂ), (∀ m, f' m = f (h ▸ m)) →
        ∃ hf' : f' ∈ InfinitePlotSmoothFunctions F Y,
          (plotSmoothEnvelopingAction F X hX cX z.val ⟨f, hf⟩).val 1 =
            (plotSmoothEnvelopingAction F Y hY cY z'.val ⟨f', hf'⟩).val 1 ∧
          (plotSmoothEnvelopingAction F X hX cX (adelicCenterAdjoint hX z).val ⟨f, hf⟩).val 1 =
            (plotSmoothEnvelopingAction F Y hY cY (adelicCenterAdjoint hY z').val
              ⟨f', hf'⟩).val 1 := by
  subst h
  obtain rfl : iX = iY := rfl
  obtain rfl : hX = hY := rfl
  refine ⟨z, fun f hf f' hff' => ?_⟩
  obtain rfl : f' = f := funext hff'
  exact ⟨hf, rfl, rfl⟩

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
private local instance (J : Idx) : IsAffine ((fam).M J).X.left := (fam).affineM J

/-- The relative cone exponent is unchanged by height twists from the outer parabolic. -/
theorem relativeTruncatedInnerProductExponent_parameterTwists {R J : Idx} (hRJ : R ≤ J)
    (x y : Λ(R)) (a b : Λ(J)) :
    relativeTruncatedInnerProductExponent F i ν hG hi hν D J.val R
      (x + parameterRestrict ((fam).nestedParabolicHom hRJ) a)
      (y + parameterRestrict ((fam).nestedParabolicHom hRJ) b) =
    relativeTruncatedInnerProductExponent F i ν hG hi hν D J.val R x y := by
  apply LinearMap.ext
  intro H
  let H₀ := H - ArthurRelative.levelProjection hG hi ν D J.val H
  let f := (fam).nestedParabolicHom hRJ
  have hf : torusToParabolic F i ν R.val ≫ f = torusToParabolic F i ν J.val := by
    let := (Standard.isClosedSubgroup_parabolicHom i ν J.val).mono
    apply cancel_mono_of_left ((fam).p J)
    rw [Category.assoc, (fam).nestedParabolicHom_comp hRJ]
    change torusToParabolic F i ν R.val ≫ Standard.parabolicHom i ν R.val =
      torusToParabolic F i ν J.val ≫ Standard.parabolicHom i ν J.val
    rw [torusToParabolic_comp, torusToParabolic_comp]
  have hJ : toCharacterDual F i ν J.val H₀ = 0 := by
    have hker := (parabolicSpacesComparison F G hG T i hi ν hν D J.val J.property).2.2.2.1
    rw [← LinearMap.mem_ker, hker]
    exact ArthurRelative.sub_levelProjection_mem_span hG hi (ν := ν) D J.val H
  have hMap : realCharacterDualMap F (Standard.parabolicScheme i ν R.val)
      (Standard.parabolicScheme i ν J.val) f (toCharacterDual F i ν R.val H₀) =
      toCharacterDual F i ν J.val H₀ := by
    rw [toCharacterDual_eq_realCharacterDualMap i ν R.val,
      toCharacterDual_eq_realCharacterDualMap i ν J.val]
    exact (realCharacterDualMap_comp_apply (torusToParabolic F i ν R.val) f _).trans
      (congrArg (fun h => realCharacterDualMap F T.toGrp (Standard.parabolicScheme i ν J.val) h
        (PositiveRealTorus.cocharacterFunctional H₀)) hf)
  have hZero (c : Λ(J)) : complexParameterPairing F ((fam).P R) (parameterRestrict f c)
      (toCharacterDual F i ν R.val H₀) = 0 := by
    rw [complexParameterPairing_parameterRestrict]
    refine (congrArg (complexParameterPairing F ((fam).P J) c) hMap).trans ?_
    rw [hJ, map_zero]
  let ρ := halfModulusParameter F ((fam).P R)
  let H₁ := toCharacterDual F i ν R.val H₀
  change complexParameterPairing F ((fam).P R)
    (x + parameterRestrict f a + parameterConj F _ (y + parameterRestrict f b) - (2 : ℂ) • ρ) H₁ =
    complexParameterPairing F ((fam).P R) (x + parameterConj F _ y - (2 : ℂ) • ρ) H₁
  rw [map_add, ← parameterRestrict_parameterConj,
    show x + parameterRestrict f a + (parameterConj F _ y + parameterRestrict f (parameterConj F _ b)) -
      (2 : ℂ) • ρ =
      (x + parameterConj F _ y - (2 : ℂ) • ρ) + parameterRestrict f a +
        parameterRestrict f (parameterConj F _ b) by abel]
  simp only [map_add, LinearMap.add_apply, show ∀ c : Λ(J),
    complexParameterPairing F ((fam).P R) (parameterRestrict f c) H₁ = 0 from hZero, add_zero]

variable {K : Subgroup (AdelicGroupPoints F G)}
  (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hK : ∀ S : ArthurTruncation.StandardIndex hG hi ν,
    IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "K∞" => K.comap (ofInfinite F G).toMonoidHom
local notation "QIdx" => ArthurTruncation.StandardIndex hG hi ν
private abbrev pairingIndex (S : QIdx) : Idx :=
  ⟨S.roots, fun _ hα => (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp S.2 hα)⟩

local notation "J(" S ")" => pairingIndex hG hi S

set_option maxHeartbeats 4000000 in
/-- The central-character condition over the Levi of the family, restated over the standard
Levi scheme, which is the same group scheme. -/
private theorem centralCharacter_standardLevi (SQ : QIdx)
    [IsAffine (Standard.leviScheme i ν SQ.roots).X.left] (φ : A → ℂ) (x : Λ(J(SQ)))
    (h : ∀ m ∈ RestrictionSplitCentre.canonicalSubgroup F ((fam).M J(SQ)), ∀ g : A,
        φ (map F ((fam).P J(SQ)) G ((fam).p J(SQ))
          (map F ((fam).M J(SQ)) ((fam).P J(SQ)) ((fam).l J(SQ)) m) * g) =
          parameterPower F _ x (map F ((fam).M J(SQ)) _ ((fam).l J(SQ)) m) * φ g) :
    ∀ m ∈ RestrictionSplitCentre.canonicalSubgroup F (Standard.leviScheme i ν SQ.roots), ∀ g : A,
        φ (map F _ G (Standard.parabolicHom i ν SQ.roots)
          (map F _ _ (Standard.leviToParabolic i ν SQ.roots) m) * g) =
          parameterPower F (Standard.parabolicScheme i ν SQ.roots) x
            (map F _ _ (Standard.leviToParabolic i ν SQ.roots) m) * φ g := h

open scoped Classical in
/-- Regularized pairing values vanish when one of the mutually adjoint operators
annihilates its twisted input and the other fixes its twisted input. -/
def LeviRegularizedPairingSpectralCriterionStatement : Prop :=
  LeviRegularizedPairingCentreAdjointStatement →
  IsMaximalCompactSubgroup F G K →
  (∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
    AdelicSiegelFactors.IsSiegelAlgebraicSetup F G T i ν T₀ j →
      AdelicSiegelFactors.IsPositiveTorusCompatible F G T i ν T₀ j K) →
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hs : SmoothOfRelativeDimension d G.X.hom), IsClosedSubgroup rho →
  ∃ c₀ : ℝ, ∀ (SQ : QIdx),
    let J := J(SQ)
    let M := (fam).M J
    let l := (fam).l J
    let hM := (fam).leviSmooth J
    let act := plotSmoothCenterAction F M hM (adelicDifferentialCommutator_of_smooth F M hM)
    let lev := map F M G (l ≫ (fam).p J)
    ∀ (muM : Measure (AdelicGroupPoints F M)), muM.IsHaarMeasure →
    ∀ (n : ℕ) (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F ((fam).P J))
      (β : (Fin n → ℝ) → ℝ), Continuous β → HasCompactSupport β →
    ∀ (φ ψ : A → ℂ), (fam).IsAutomorphicOn hs K∞ rho J φ → (fam).IsAutomorphicOn hs K∞ rho J ψ →
    ∀ (x y a b : Λ(J)),
      (a + x) + parameterConj F _ (b + y) = 0 →
      (∀ m ∈ RestrictionSplitCentre.canonicalSubgroup F M, ∀ g : A,
        φ (lev m * g) = parameterPower F _ x (map F M _ l m) * φ g) →
      (∀ m ∈ RestrictionSplitCentre.canonicalSubgroup F M, ∀ g : A,
        ψ (lev m * g) = parameterPower F _ y (map F M _ l m) * ψ g) →
    ∀ (k k' : Idx → ℕ) (degree : ℕ)
      (s : ∀ R, Fin (k R) → Λ(R)) (t : ∀ R, Fin (k' R) → Λ(R))
      (f : ∀ R, Fin (k R) → A → ℂ) (g : ∀ R, Fin (k' R) → A → ℂ),
      (∀ R, R ≤ J → ∀ j, (fam).HasPolynomialOrbit R (s R j) degree (f R j)) →
      (∀ R, R ≤ J → ∀ j, (fam).HasPolynomialOrbit R (t R j) degree (g R j)) →
      (∀ R, R ≤ J → (fam).constantTerm R φ = ∑ j, f R j) →
      (∀ R, R ≤ J → (fam).constantTerm R ψ = ∑ j, g R j) →
      (∀ R, R ≤ J → ∀ (j : Fin (k R)) (j' : Fin (k' R)) (α : characterLattice T),
        α ∈ SQ.1 → α ∉ R.val → ∀ H : V T,
        (∀ root ∈ R.val, eval T root H = 0) →
        ArthurRelative.levelProjection hG hi ν D SQ.1 H = 0 →
        (∀ root ∈ SQ.1, root ∉ R.val → eval T root H = if root = α then 1 else 0) →
        relativeTruncatedInnerProductExponent F i ν hG hi hν D SQ.1 R (s R j) (t R j') H ≠ 0) →
      let φ₀ := (hK SQ).parameterTwist φ a
      let ψ₀ := (hK SQ).parameterTwist ψ b
      ∀ (z : AdelicEnvelopingCenter F M hM) (s₁ s₂ : ℂ),
        (s₁ = 0 ∧ s₂ = 1 ∨ s₁ = 1 ∧ s₂ = 0) →
        (∀ g : A, ∃ hb : (fun m => φ₀ (lev (ofInfinite F M m) * g)) ∈ InfinitePlotSmoothFunctions F M,
          (act z ⟨_, hb⟩).val 1 = s₁ * φ₀ g) →
        (∀ g : A, ∃ hb : (fun m => ψ₀ (lev (ofInfinite F M m) * g)) ∈ InfinitePlotSmoothFunctions F M,
          (act (adelicCenterAdjoint hM z) ⟨_, hb⟩).val 1 = s₂ * ψ₀ g) →
      ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) → ∀ v : ℂ,
        HasRegularizedLeviTruncatedInnerProduct hG hi D hK₀ hρ SQ.1 muM Tp e β x y φ ψ 0 v →
        v = 0

set_option maxHeartbeats 4000000 in
theorem leviRegularizedPairingSpectralCriterion :
    LeviRegularizedPairingSpectralCriterionStatement hG hi hν D hK₀ hK hρ := by
  classical
  intro hAdj hMax hKpos N d rho hs hClosed
  obtain ⟨c₀, hAdj'⟩ := hAdj F G T i ν hG hi hν D hρ _ hMax hK₀ hK hKpos rho hs hClosed
  refine ⟨c₀, ?_⟩
  intro SQ J M l hM act lev muM hμ n e β hβc hβs φ ψ hφ hψ x y a b hxy hx hy
    k k' degree s t f g hf hg hct hct' hGood φ₀ ψ₀ z s₁ s₂ hs₁₂ hZ₁ hZ₂ Tp hTp v hv
  let x₀ := a + x
  let y₀ := b + y
  let hcalc := adelicDifferentialCommutator_of_smooth F M hM
  let s₀ (R : Idx) (j : Fin (k R)) :=
    if h : R ≤ J then s R j + parameterRestrict ((fam).nestedParabolicHom h) a else s R j
  let t₀ (R : Idx) (j : Fin (k' R)) :=
    if h : R ≤ J then t R j + parameterRestrict ((fam).nestedParabolicHom h) b else t R j
  let f₀ (R : Idx) (j : Fin (k R)) := (hK SQ).parameterTwist (f R j) a
  let g₀ (R : Idx) (j : Fin (k' R)) := (hK SQ).parameterTwist (g R j) b
  have hf₀ (R : Idx) (hR : R ≤ J) (j : Fin (k R)) :
      (fam).HasPolynomialOrbit R (s₀ R j) degree (f₀ R j) := by
    simpa only [s₀, dite_eq_left hR, f₀] using
      StandardParabolicFamily.HasPolynomialOrbit.parameterTwist (fam) hR (hK SQ) a (hf R hR j)
  have hg₀ (R : Idx) (hR : R ≤ J) (j : Fin (k' R)) :
      (fam).HasPolynomialOrbit R (t₀ R j) degree (g₀ R j) := by
    simpa only [t₀, dite_eq_left hR, g₀] using
      StandardParabolicFamily.HasPolynomialOrbit.parameterTwist (fam) hR (hK SQ) b (hg R hR j)
  have hct₀ (R : Idx) (hR : R ≤ J) : (fam).constantTerm R φ₀ = ∑ j, f₀ R j := by
    change (fam).constantTerm R ((hK SQ).parameterTwist φ a) = _
    rw [(fam).constantTerm_parameterTwist J R (hK SQ) hR, hct R hR]
    funext g'
    simp only [IsIwasawaCompact.parameterTwist, Finset.sum_apply, f₀, Finset.sum_mul]
  have hct₀' (R : Idx) (hR : R ≤ J) : (fam).constantTerm R ψ₀ = ∑ j, g₀ R j := by
    change (fam).constantTerm R ((hK SQ).parameterTwist ψ b) = _
    rw [(fam).constantTerm_parameterTwist J R (hK SQ) hR, hct' R hR]
    funext g'
    simp only [IsIwasawaCompact.parameterTwist, Finset.sum_apply, g₀, Finset.sum_mul]
  have hGood₀ (R : Idx) (hR : R ≤ J) (j : Fin (k R)) (j' : Fin (k' R))
      (α : characterLattice T) (hα : α ∈ SQ.1) (hα' : α ∉ R.val) (H : V T)
      (hR₀ : ∀ root ∈ R.val, eval T root H = 0)
      (hPr : ArthurRelative.levelProjection hG hi ν D SQ.1 H = 0)
      (hC : ∀ root ∈ SQ.1, root ∉ R.val → eval T root H = if root = α then 1 else 0) :
      relativeTruncatedInnerProductExponent F i ν hG hi hν D SQ.1 R (s₀ R j) (t₀ R j') H ≠ 0 := by
    simp only [s₀, t₀, dite_eq_left hR]
    rw [show (SQ.1 : Set (characterLattice T)) = J.val from rfl,
      relativeTruncatedInnerProductExponent_parameterTwists hG hi hν D hR]
    exact hGood R hR j j' α hα hα' H hR₀ hPr hC
  have hCov (φ : A → ℂ) (x lam : Λ(J))
      (hφ : ∀ m ∈ RestrictionSplitCentre.canonicalSubgroup F M, ∀ g : A,
        φ (lev m * g) = parameterPower F _ x (map F M _ l m) * φ g) :
      ∀ m ∈ RestrictionSplitCentre.canonicalSubgroup F M, ∀ g : A,
        (hK SQ).parameterTwist φ lam (lev m * g) =
          parameterPower F _ (lam + x) (map F M _ l m) * (hK SQ).parameterTwist φ lam g := by
    intro m hm g
    rw [IsIwasawaCompact.parameterTwist, IsIwasawaCompact.parameterTwist, hφ m hm]
    change _ * (hK SQ).heightPower lam (map F M G (l ≫ (fam).p J) m * g) = _
    have h₁ : (hK SQ).heightPower lam (map F ((fam).P J) G ((fam).p J) (map F M _ l m) * g) =
        parameterPower F _ lam (map F M _ l m) * (hK SQ).heightPower lam g :=
      (hK SQ).heightPower_map_mul lam _ g
    rw [map_comp_apply_of_hom, h₁, InducedInnerProductIntegrable.parameterPower_add]
    ring
  have hφ₀ : (fam).IsAutomorphicOn hs (K.comap (ofInfinite F G).toMonoidHom) rho J φ₀ :=
    isAutomorphicOn_parameterTwist_family (fam) J (hK SQ) hMax rho hs hClosed hφ a
  have hψ₀ : (fam).IsAutomorphicOn hs (K.comap (ofInfinite F G).toMonoidHom) rho J ψ₀ :=
    isAutomorphicOn_parameterTwist_family (fam) J (hK SQ) hMax rho hs hClosed hψ b
  have hSQ : (SQ.1 : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν :=
    fun _ hα => (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp SQ.2 hα)
  have hJ : (fam).finsetIndex SQ.1 = J := Subtype.ext (inter_eq_left.mpr hSQ)
  have hv₀ := (hasRegularizedLeviTruncatedInnerProduct_parameterTwist_iff hG hi hν D hK₀ hρ SQ.1
    hSQ (hK SQ) muM Tp e β x y a b φ ψ 0 v).mpr hv
  have hφJ : (fam).IsAutomorphicOn hs (K.comap (ofInfinite F G).toMonoidHom) rho ((fam).finsetIndex SQ.1) φ₀ := by
    rw [hJ]; exact hφ₀
  have hψJ : (fam).IsAutomorphicOn hs (K.comap (ofInfinite F G).toMonoidHom) rho ((fam).finsetIndex SQ.1) ψ₀ := by
    rw [hJ]; exact hψ₀
  have hfJ : ∀ R, R ≤ (fam).finsetIndex SQ.1 → ∀ j,
      (fam).HasPolynomialOrbit R (s₀ R j) degree (f₀ R j) :=
    fun R hR => hf₀ R (hR.trans_eq hJ)
  have hgJ : ∀ R, R ≤ (fam).finsetIndex SQ.1 → ∀ j,
      (fam).HasPolynomialOrbit R (t₀ R j) degree (g₀ R j) :=
    fun R hR => hg₀ R (hR.trans_eq hJ)
  have hctφJ : ∀ R, R ≤ (fam).finsetIndex SQ.1 → (fam).constantTerm R φ₀ = ∑ j, f₀ R j :=
    fun R hR => hct₀ R (hR.trans_eq hJ)
  have hctψJ : ∀ R, R ≤ (fam).finsetIndex SQ.1 → (fam).constantTerm R ψ₀ = ∑ j, g₀ R j :=
    fun R hR => hct₀' R (hR.trans_eq hJ)
  have hGoodJ : ∀ R, R ≤ (fam).finsetIndex SQ.1 → ∀ (j : Fin (k R)) (j' : Fin (k' R))
      (α : characterLattice T), α ∈ SQ.1 → α ∉ R.val → ∀ H : V T,
      (∀ root ∈ R.val, eval T root H = 0) →
      ArthurRelative.levelProjection hG hi ν D SQ.1 H = 0 →
      (∀ root ∈ SQ.1, root ∉ R.val → eval T root H = if root = α then 1 else 0) →
      relativeTruncatedInnerProductExponent F i ν hG hi hν D SQ.1 R (s₀ R j) (t₀ R j') H ≠ 0 :=
    fun R hR => hGood₀ R (hR.trans_eq hJ)
  have hlev (m : AdelicGroupPoints F M) :
      lev m = map F ((fam).P J) G ((fam).p J) (map F M ((fam).P J) l m) :=
    map_comp_apply_of_hom _ m
  have hact (u : InfinitePlotSmoothFunctions F M) :
      act z u = plotSmoothEnvelopingAction F M hM hcalc (z : _) u := rfl
  have hact' (u : InfinitePlotSmoothFunctions F M) :
      act (adelicCenterAdjoint hM z) u =
        plotSmoothEnvelopingAction F M hM hcalc (adelicCenterAdjoint hM z : _) u := rfl
  have hCovφ := hCov φ x a hx
  have hCovψ := hCov ψ y b hy
  simp only [hlev] at hCovφ hCovψ
  have hCompare (φ₁ ψ₁ : A → ℂ)
      (h₁ : ∀ g : A, ∃ hb : (fun m => φ₀ (lev (ofInfinite F M m) * g)) ∈ InfinitePlotSmoothFunctions F M,
        φ₁ g = (act z ⟨_, hb⟩).val 1)
      (h₂ : ∀ g : A, ∃ hb : (fun m => ψ₀ (lev (ofInfinite F M m) * g)) ∈ InfinitePlotSmoothFunctions F M,
        ψ₁ g = (act (adelicCenterAdjoint hM z) ⟨_, hb⟩).val 1) :
      ∀ w w', HasRegularizedLeviTruncatedInnerProduct hG hi D hK₀ hρ SQ.1 muM Tp e β x₀ y₀ φ₁ ψ₀ 0 w →
        HasRegularizedLeviTruncatedInnerProduct hG hi D hK₀ hρ SQ.1 muM Tp e β x₀ y₀ φ₀ ψ₁ 0 w' →
        w = w' := by
    have h₁' (g : A) := h₁ g
    have h₂' (g : A) := h₂ g
    simp only [hact, hact'] at h₁' h₂'
    have iStd : IsAffine (Standard.leviScheme i ν SQ.roots).X.left := (fam).affineM J
    have hS : SmoothOfRelativeDimension _ (Standard.leviScheme i ν SQ.roots).X.hom := hM
    have cS := adelicDifferentialCommutator_of_smooth F (Standard.leviScheme i ν SQ.roots) hS
    obtain ⟨z', hz'⟩ := exists_envelopingCenter_transport (X := M)
      (Y := Standard.leviScheme i ν SQ.roots) rfl (iY := iStd) hM hS hcalc cS z
    have hA1 := @hAdj' SQ muM hμ n e β hβc hβs x₀ y₀ hxy Tp hTp iStd _ hS cS z'
    have hA2 := hA1 φ₀ ψ₀ φ₁ ψ₁ hφJ hψJ
    have hCovφS := centralCharacter_standardLevi hG hi hν SQ φ₀ x₀ hCovφ
    have hCovψS := centralCharacter_standardLevi hG hi hν SQ ψ₀ y₀ hCovψ
    have hA3 := hA2 hCovφS
    have hA4 := hA3 hCovψS k k' degree s₀ t₀ f₀ g₀ hfJ hgJ
    have hA5 := hA4 hctφJ hctψJ
    have hA := hA5 hGoodJ
    refine hA (fun g => ?_) (fun g => ?_)
    · obtain ⟨hb, hb'⟩ := h₁' g
      obtain ⟨hf', h1, -⟩ := hz' _ hb _
        (fun m => (congrArg (fun u => φ₀ (u * g)) (hlev (ofInfinite F M m))).symm)
      exact ⟨hf', hb'.trans h1⟩
    · obtain ⟨hb, hb'⟩ := h₂' g
      obtain ⟨hf', -, h2⟩ := hz' _ hb _
        (fun m => (congrArg (fun u => ψ₀ (u * g)) (hlev (ofInfinite F M m))).symm)
      exact ⟨hf', hb'.trans h2⟩
  rcases hs₁₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hz := (leviRegularizedPairingZeroFactor hG hi D hK₀ hρ SQ.1 muM Tp e β x₀ y₀
      0 ψ₀ (Or.inl rfl) 0 0).mpr rfl
    refine (hCompare 0 ψ₀ ?_ ?_ 0 v hz hv₀).symm
    · intro g
      obtain ⟨hg, he⟩ := hZ₁ g
      exact ⟨hg, by simpa only [zero_mul, Pi.zero_apply] using he.symm⟩
    · intro g
      obtain ⟨hg, he⟩ := hZ₂ g
      exact ⟨hg, by simpa only [one_mul] using he.symm⟩
  · have hz := (leviRegularizedPairingZeroFactor hG hi D hK₀ hρ SQ.1 muM Tp e β x₀ y₀
      φ₀ 0 (Or.inr rfl) 0 0).mpr rfl
    refine hCompare φ₀ 0 ?_ ?_ v 0 hv₀ hz
    · intro g
      obtain ⟨hg, he⟩ := hZ₁ g
      exact ⟨hg, by simpa only [one_mul] using he.symm⟩
    · intro g
      obtain ⟨hg, he⟩ := hZ₂ g
      exact ⟨hg, by simpa only [zero_mul, Pi.zero_apply] using he.symm⟩

end Langlands.Global
