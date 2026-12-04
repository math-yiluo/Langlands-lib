import Langlands.Global.AdelicStandardFamilyRadicalAverage
import Langlands.Global.AdelicLeviQuotientFibreIntegral
import Langlands.Global.AdelicRelativeTruncationSplitOrbit
import Langlands.Global.AdelicRelativeTruncationGammaTermUnfolding
import Langlands.Global.AdelicTwistedPairingCone
import Langlands.Global.AdelicRelativeParabolicDensity
import Langlands.Global.AdelicRelativeTruncationProjectionPairingProof
import Langlands.Global.AdelicConstantTermAutomorphyProof

/-! # The mixed and doubly truncated pairings over a rational parabolic quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Global.ArthurTruncation

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints ParabolicIwasawaMeasure
  ArthurParabolicSpaces Langlands.Automorphic.GroupSchemeFunctions PositiveRealTorus

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Pts" => AdelicGroupPoints F G
local notation "Fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "J[" S "]" => (Fam).finsetIndex S
local notation "M[" S "]" => (Fam).M J[S]
local notation "ι[" S "]" => map F M[S] G ((Fam).l J[S] ≫ (Fam).p J[S])
local notation "Γ[" S "]" => rationalImage F ((Fam).p J[S])
local notation "Γ₀[" S "]" =>
  parabolicQuotientSubgroup F ((Fam).p J[S]) ((Fam).iU J[S]) ((Fam).l J[S])
local notation "U[" S "]" =>
  AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range ((Fam).iU J[S] ≫ (Fam).p J[S]))
local notation "μ[" S "]" => LeftCosetSpace.discreteQuotientMeasure Γ[S]
  (IsDiscrete.mono (isDiscrete_rationalSubgroup F G)
    (rationalImage_le_rationalSubgroup ((Fam).p J[S]))) (Measure.haar : Measure Pts)
local notation "Λ[" S "," t "]" => relativeTruncation hG hi D hK hρ S t

/-- Relative truncation of a continuous form on the `Q` quotient is measurable and
invariant under the rational parabolic and adelic radical of `R ⊆ Q`. -/
theorem measurable_invariant_relativeTruncation {SR SQ : Finset (characterLattice T)}
    (hRQ : SR ⊆ SQ) (hSQ : SQ ⊆ simpleFinset ν hG hi) (Tp : V T)
    {φ : Pts → ℂ} (hφc : Continuous φ) (hφ : IsLeftInvariantUnder F G Γ₀[SQ] φ) :
    Measurable (Λ[SR,Tp] φ) ∧ (∀ a ∈ Γ[SR], ∀ x, Λ[SR,Tp] φ (a * x) = Λ[SR,Tp] φ x) ∧
      (∀ (u : U[SR]) (x : Pts), Λ[SR,Tp] φ (u.val * x) = Λ[SR,Tp] φ x) := by
  have hSR := hRQ.trans hSQ
  have hSRΔ : (SR : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν :=
    fun _ h => (mem_simpleFinset hG hi).mp (hSR h)
  have hinv := rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ hRQ hφ
  refine ⟨measurable_relativeTruncation hG hi hν D hK hρ hSR Tp hφc.measurable
    (fun S hS => (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ
      (hS.trans hRQ) hφ).2), ?_, relativeTruncation_familyRadical_mul hG hi hν D hK hρ hRQ hSQ Tp hφc hφ⟩
  intro a ha x
  have har : a ∈ rationalSubgroup F G := rationalImage_le_rationalSubgroup _ ha
  let b : rationalSubgroup F G := ⟨a, har⟩
  have hb : b ∈ parabolicRationalSubgroup F (Standard.parabolicHom i ν (SR : Set (characterLattice T))) :=
    (mem_parabolicRationalSubgroup_iff b).mpr ((rationalImage_familyParabolic hG hi hν hSR) ▸ ha)
  exact relativeTruncation_rationalParabolic_mul hG hi hν D hK hρ Tp hSRΔ
    (fun d hd y => hinv.1 d.val ((mem_parabolicRationalSubgroup_iff d).mp hd) y) ⟨b, hb⟩ x

set_option maxHeartbeats 2400000 in
/-- The norm-one projection pairing for `R` gives a pairing identity on `R(F) \ G(𝔸)`.
A weight invariant under the adelic radical and the norm-one Levi can be included in both
integrals. Radical averaging replaces `ψ` by its constant term before applying the projection. -/
theorem integral_weight_mul_relativeTruncation_conj_eq
    {SR SQ : Finset (characterLattice T)} (hRQ : SR ⊆ SQ)
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (Tp : V T)
    (μM : Measure (AdelicGroupPoints F M[SR])) [μM.IsHaarMeasure]
    (hμM : IsIwasawaCompatibleMeasure K hK.isCompact ((Fam).p J[SR]) ((Fam).iU J[SR])
      ((Fam).l J[SR]) μM)
    {φ ψ W : Pts → ℂ} (hφc : Continuous φ) (hψc : Continuous ψ)
    (hφ : IsLeftInvariantUnder F G Γ₀[SQ] φ) (hψ : IsLeftInvariantUnder F G Γ₀[SQ] ψ)
    (hWm : Measurable W) (hWΓ : ∀ a ∈ Γ[SR], ∀ x, W (a * x) = W x)
    (hWU : ∀ (u : U[SR]) (x : Pts), W (u.val * x) = W x)
    (hW₁ : ∀ (m : normOneSubgroup F M[SR]) (x : Pts), W (ι[SR] m.val * x) = W x)
    (hproj : ∀ x : Pts,
      ∫ q : NormOneRationalQuotient F M[SR],
        Λ[SR,Tp] φ (ι[SR] q.out.val * x) *
          starRingEnd ℂ ((Fam).constantTerm J[SR] ψ (ι[SR] q.out.val * x))
          ∂normOneRationalQuotientHaarMeasure F M[SR] =
        ∫ q : NormOneRationalQuotient F M[SR],
          Λ[SR,Tp] φ (ι[SR] q.out.val * x) *
            starRingEnd ℂ (Λ[SR,Tp] ψ (ι[SR] q.out.val * x))
            ∂normOneRationalQuotientHaarMeasure F M[SR])
    (hMix : Integrable (fun q : LeftCosetSpace Γ[SR] =>
      W q.out * Λ[SR,Tp] φ q.out * starRingEnd ℂ (ψ q.out)) μ[SR])
    (hBoth : Integrable (fun q : LeftCosetSpace Γ[SR] =>
      W q.out * Λ[SR,Tp] φ q.out * starRingEnd ℂ (Λ[SR,Tp] ψ q.out)) μ[SR]) :
    ∫ q : LeftCosetSpace Γ[SR], W q.out * Λ[SR,Tp] φ q.out * starRingEnd ℂ (ψ q.out) ∂μ[SR] =
      ∫ q : LeftCosetSpace Γ[SR],
        W q.out * Λ[SR,Tp] φ q.out * starRingEnd ℂ (Λ[SR,Tp] ψ q.out) ∂μ[SR] := by
  have hSR := hRQ.trans hSQ
  have hle : J[SR] ≤ J[SQ] := by
    change (SR : Set (characterLattice T)) ∩ simpleRelativeRoots i ν ⊆
      (SQ : Set (characterLattice T)) ∩ simpleRelativeRoots i ν
    exact inter_subset_inter_left _ (Finset.coe_subset.mpr hRQ)
  have hΛ {f : Pts → ℂ} (hfc : Continuous f) (hf : IsLeftInvariantUnder F G Γ₀[SQ] f) :=
    measurable_invariant_relativeTruncation hG hi hν D hK hρ hRQ hSQ Tp hfc hf
  obtain ⟨hΛφm, hΛφΓ, hΛφU⟩ := hΛ hφc hφ
  obtain ⟨hΛψm, hΛψΓ, hΛψU⟩ := hΛ hψc hψ
  let f : Pts → ℂ := fun x => W x * Λ[SR,Tp] φ x
  have hfm : Measurable f := hWm.mul hΛφm
  have hfΓ : ∀ a ∈ Γ[SR], ∀ x, f (a * x) = f x :=
    fun a ha x => congrArg₂ (· * ·) (hWΓ a ha x) (hΛφΓ a ha x)
  have hfU : ∀ (u : U[SR]) (x : Pts), f (u.val * x) = f x :=
    fun u x => congrArg₂ (· * ·) (hWU u x) (hΛφU u x)
  let ψR := (Fam).constantTerm J[SR] ψ
  have hAvg := (Fam).integrable_and_integral_mul_conj_constantTerm hle hK.isCompact μM hμM
    hfm hψc hfΓ hfU hψ hMix
  obtain ⟨hψRc, hψRinv⟩ := (Fam).constantTerm_continuous_and_invariant hle hψc hψ
  have hψRΓ : ∀ a ∈ Γ[SR], ∀ x, ψR (a * x) = ψR x :=
    fun a ha x => hψRinv a ((Fam).rationalImage_le_parabolicQuotientSubgroup_of_le le_rfl ha) x
  have hψRU (u : U[SR]) (x : Pts) : ψR (u.val * x) = ψR x :=
    hψRinv u.val ((le_sup_left : U[SR] ≤ _) u.2) x
  let L (v : Pts → ℂ) (k : K) (m : AdelicGroupPoints F M[SR]) : ℂ :=
    (inverseModulus ((Fam).l J[SR]) m : ℂ) * (f (ι[SR] m * k.val) * starRingEnd ℂ (v (ι[SR] m * k.val)))
  have hIwa {v : Pts → ℂ} (hvm : Measurable v) (hvΓ : ∀ a ∈ Γ[SR], ∀ x, v (a * x) = v x)
      (hvU : ∀ (u : U[SR]) (x : Pts), v (u.val * x) = v x) :=
    (Fam).integrable_integral_rationalImage_iff_levi (R := J[SR]) hK.isCompact μM hμM
      (f := fun x => f x * starRingEnd ℂ (v x))
      (hfm.mul (Complex.continuous_conj.measurable.comp hvm))
      (fun a ha x => by rw [hfΓ a ha, hvΓ a ha])
      (fun u x => by rw [hfU u, hvU u])
  have hOne := hIwa hψRc.measurable hψRΓ hψRU
  have hTwo := hIwa hΛψm hΛψΓ hΛψU
  have hLΓ {v : Pts → ℂ} (hvΓ : ∀ a ∈ Γ[SR], ∀ x, v (a * x) = v x) :
      ∀ (k : K) m, m ∈ rationalSubgroup F M[SR] → ∀ y, L v k (m * y) = L v k y := by
    intro k m hm y
    have hm' : ι[SR] m ∈ Γ[SR] := by
      obtain ⟨d, rfl⟩ := hm
      exact rationalImage_comp_le ((Fam).l J[SR]) ((Fam).p J[SR]) ⟨d, rfl⟩
    have hδ : inverseModulus ((Fam).l J[SR]) (m * y) = inverseModulus ((Fam).l J[SR]) y := by
      obtain ⟨d, rfl⟩ := hm
      exact inverseModulus_rational_mul _ d y
    simp only [L, hδ, map_mul, mul_assoc, hfΓ _ hm', hvΓ _ hm']
  let R := J[SR]
  let A := (Fam).A R
  let a := (Fam).a R
  have hM := ((Fam).isCompatible R).levi.isConnectedReductive
  have hs := ((Fam).isCompatible R).splitComponent
  have hres := characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter hM hs
  let : (characterRestrict a).range.FiniteIndex := hs.finiteIndex_range_characterRestrict hM
  obtain ⟨I, _, ⟨eA⟩⟩ := hs.1.1.1
  let : Fintype I := Fintype.ofFinite I
  let pos := positivePointMap F M[SR] A a
  have hFibre (k : K) (b : intrinsicSubgroup F A) (v : Pts → ℂ) (m : normOneSubgroup F M[SR]) :
      L v k (pos b * m.val) =
        ((inverseModulus ((Fam).l J[SR]) (pos b) : ℂ) * W (ι[SR] (pos b) * k.val)) *
          (Λ[SR,Tp] φ (ι[SR] m.val * (ι[SR] (pos b) * k.val)) *
            starRingEnd ℂ (v (ι[SR] m.val * (ι[SR] (pos b) * k.val)))) := by
    have hpoint : ι[SR] (pos b * m.val) * k.val = ι[SR] m.val * (ι[SR] (pos b) * k.val) := by
      rw [(positivePointMap_commute F M[SR] A a hs.1.2 b m.val).eq, map_mul, mul_assoc]
    simp only [L, f, inverseModulus_mul_normOneLevi, hpoint, hW₁]
    ring
  rw [← hAvg.2, hOne.2, hTwo.2]
  exact integral_prod_rationalQuotient_eq_of_fibres a hres I eA hs.1.2
    (compactHaarProbability F G K hK.isCompact) μM
    (f := L ψR) (g := L (Λ[SR,Tp] ψ)) (hLΓ hψRΓ) (hLΓ hΛψΓ)
    (hOne.1.mp hAvg.1) (hTwo.1.mp hBoth) (fun k b => by
      change (∫ q : NormOneRationalQuotient F M[SR], L ψR k (pos b * q.out.val)
          ∂normOneRationalQuotientHaarMeasure F M[SR]) =
        ∫ q : NormOneRationalQuotient F M[SR], L (Λ[SR,Tp] ψ) k (pos b * q.out.val)
          ∂normOneRationalQuotientHaarMeasure F M[SR]
      simp only [hFibre, integral_const_mul, hproj, ψR])

/-- On every standard Levi norm-one fibre the projection pairing applies to the constant
terms of the original forms. A single truncation threshold works for all the fibres. -/
theorem exists_relativeTruncation_constantTerm_projectionPairing
    (hmax : IsMaximalCompactSubgroup F G K)
    (hKall : ∀ S : ArthurTruncation.StandardIndex hG hi ν,
      IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K)
    (hpos : ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      AdelicSiegelFactors.IsSiegelAlgebraicSetup F G T i ν T₀ j →
        AdelicSiegelFactors.IsPositiveTorusCompatible F G T i ν T₀ j K)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hs : SmoothOfRelativeDimension d G.X.hom) (hClosed : IsClosedSubgroup rho) :
    ∃ c : ℝ, ∀ {SR SQ : Finset (characterLattice T)}, SR ⊆ SQ → SQ ⊆ simpleFinset ν hG hi →
    ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c < eval T α Tp) →
    ∀ {φ ψ : Pts → ℂ},
      (Fam).IsAutomorphicOn hs (K.comap (ofInfinite F G).toMonoidHom) rho J[SQ] φ →
      (Fam).IsAutomorphicOn hs (K.comap (ofInfinite F G).toMonoidHom) rho J[SQ] ψ →
    ∀ x : Pts,
      ∫ q : NormOneRationalQuotient F M[SR],
        Λ[SR,Tp] φ (ι[SR] q.out.val * x) *
          starRingEnd ℂ ((Fam).constantTerm J[SR] ψ (ι[SR] q.out.val * x))
          ∂normOneRationalQuotientHaarMeasure F M[SR] =
        ∫ q : NormOneRationalQuotient F M[SR],
          Λ[SR,Tp] φ (ι[SR] q.out.val * x) *
            starRingEnd ℂ (Λ[SR,Tp] ψ (ι[SR] q.out.val * x))
            ∂normOneRationalQuotientHaarMeasure F M[SR] := by
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  obtain ⟨c, hc⟩ := relativeTruncationProjectionPairing F G T i ν hG hi hν D hρ K
    hmax hK hKall hpos rho hs hClosed
  refine ⟨c, fun {SR SQ} hRQ hSQ Tp hTp {φ ψ} hφ hψ x => ?_⟩
  have hle : J[SR] ≤ J[SQ] := by
    change (SR : Set (characterLattice T)) ∩ simpleRelativeRoots i ν ⊆
      (SQ : Set (characterLattice T)) ∩ simpleRelativeRoots i ν
    exact inter_subset_inter_left _ (Finset.coe_subset.mpr hRQ)
  have hφR := constantTermAutomorphy F G (Fam) Kinf rho hs hClosed J[SQ] J[SR] hle φ hφ
  have hψR := constantTermAutomorphy F G (Fam) Kinf rho hs hClosed J[SQ] J[SR] hle ψ hψ
  let : LocallyCompactSpace (normOneSubgroup F M[SR]) :=
    (isClosed_normOneSubgroup F M[SR]).locallyCompactSpace
  have heq := (hc SR (hRQ.trans hSQ) Measure.haar inferInstance _ _ hφR hψR x Tp hTp).2.2.symm
  rw [relativeTruncation_familyConstantTerm hG hi hν D hK hρ hRQ hSQ Tp hφ.2.1.1 hφ.1,
    relativeTruncation_familyConstantTerm hG hi hν D hK hρ hRQ hSQ Tp hψ.2.1.1 hψ.1] at heq
  exact heq

end Langlands.Global.ArthurTruncation
