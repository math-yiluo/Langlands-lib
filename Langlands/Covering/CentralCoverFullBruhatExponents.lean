import Langlands.Covering.CentralCoverIntertwiningExponentExpansion
import Langlands.Covering.CentralCoverConstantTermSplitFiniteness
import Langlands.Covering.CentralCoverConstantTermContinuity
import Langlands.Global.AdelicNormOneDecomposition
import Langlands.Global.CuspidalTestExpansion.PieceProperties
import Langlands.Global.AdelicGoodPositionIwasawaCompactProof

/-!
# Exponents of a full-target covering Bruhat piece
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints RepresentationGrowth
open StandardParabolicFamily EisensteinConstantTerm PositiveRealTorus Multiplicative
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint AdelicDifferentialCommutator)

universe u v

section Congr

variable {F : Type u} [Field F] [NumberField F]
  {G P U V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine U.X.left] [IsAffine V.X.left]
  {p₀ p₁ : P ⟶ G} {j₀ j₁ : V ⟶ G} (iU : U ⟶ P)
  [IsClosedImmersion (iU ≫ p₀).hom.hom.left] [IsClosedImmersion (iU ≫ p₁).hom.hom.left]
  [IsClosedImmersion j₀.hom.hom.left] [IsClosedImmersion j₁.hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK₀ : IsIwasawaCompact p₀ K) (hK₁ : IsIwasawaCompact p₁ K)
  {E : Type v} [Group E] [TopologicalSpace E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)

/-- Equal inclusion morphisms transport the radical lifts and the inner
integral, including integrability of its actual integrand. -/
theorem exists_coverIntertwiningConstantTerm_congr (hp : p₀ = p₁) (hj : j₀ = j₁)
    (u₀ : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iU ≫ p₀)) →* E)
    (v₀ : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j₀) →* E)
    (hu₀ : IsUnipotentLift π σ _ u₀) (hv₀ : IsUnipotentLift π σ _ v₀) :
    ∃ (u₁ : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iU ≫ p₁)) →* E)
      (v₁ : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j₁) →* E),
      IsUnipotentLift π σ _ u₁ ∧ IsUnipotentLift π σ _ v₁ ∧
      ∀ φ : E → ℂ, ∀ lam : ComplexCharacterParameter F P,
      let g₀ := coverSubgroupConstantTerm (iU ≫ p₀) u₀ φ
      let g₁ := coverSubgroupConstantTerm (iU ≫ p₁) u₁ φ
      intertwiningIntegral hK₀ π σ iU j₀ v₀ w g₀ lam = intertwiningIntegral hK₁ π σ iU j₁ v₁ w g₁ lam ∧
      ∀ e : E, Integrable (intertwiningIntegrand hK₀ π σ iU j₀ v₀ w g₀ lam e)
          (intertwiningMeasure F p₀ iU j₀ (innerAdelicPoint F G w)) ↔
        Integrable (intertwiningIntegrand hK₁ π σ iU j₁ v₁ w g₁ lam e)
          (intertwiningMeasure F p₁ iU j₁ (innerAdelicPoint F G w)) := by
  subst p₁
  subst j₁
  exact ⟨u₀, v₀, hu₀, hv₀, fun _ _ => ⟨rfl, fun _ => Iff.rfl⟩⟩

end Congr

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I I₁ J : StandardIndex F G fam.i fam.ν}
  {w : normalizerPoints fam.i} (pc : StandardBruhatPiece fam I J I₁ J w)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (pc.source.inclusion ≫ fam.p I) K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

local notation "p′" => (pc.source.inclusion ≫ fam.p I)
local notation "u′" => (fam.iU I₁ ≫ pc.source.inclusion ≫ fam.p I)
local notation "v′" => (fam.iU J ≫ pc.target.inclusion ≫ fam.p J)
local notation "u₁" => (fam.iU I₁ ≫ fam.p I₁)
local notation "v₁" => (fam.iU J ≫ fam.p J)

variable [IsClosedImmersion (fam.iU I₁ ≫ pc.source.inclusion ≫ fam.p I).hom.hom.left]
  [IsClosedImmersion (fam.iU J ≫ pc.target.inclusion ≫ fam.p J).hom.hom.left]
  {jI : parabolicUnipotentImage F (fam.p I) (fam.iU I) →* E}
  (hjI : IsUnipotentLift π σ _ jI)
  {jS : AdelicSubgroupPoints.adelicPoints F G
    (SubgroupFunctor.range (fam.iU I₁ ≫ pc.source.inclusion ≫ fam.p I)) →* E}
  {jT : AdelicSubgroupPoints.adelicPoints F G
    (SubgroupFunctor.range (fam.iU J ≫ pc.target.inclusion ≫ fam.p J)) →* E}
  (hjS : IsUnipotentLift π σ _ jS) (hjT : IsUnipotentLift π σ _ jT)
  (sJ₀ : Multiplicative (RealCharacterDual F (fam.P J)) →ₜ* AdelicGroupPoints F (fam.P J))
  (sJ : Multiplicative (RealCharacterDual F (fam.P J)) →* E)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "Weyl" => weylParameter (fam.l I₁) pc.conjugation pc.target.projection
local notation "Inner" => intertwiningIntegrand hK π σ (fam.iU I₁) v′ jT w.val
local notation "Pint" => intertwiningIntegral hK π σ (fam.iU I₁) v′ jT w.val
local notation "μ" => intertwiningMeasure F p′ (fam.iU I₁) v′ (innerAdelicPoint F G w.val)

set_option maxHeartbeats 1500000 in
/-- A full-target standard Bruhat piece of a covering Eisenstein constant
term has a parameter-independent finite set of source exponent labels. -/
def CoverFullBruhatExponentsStatement : Prop :=
  have := hπ
  have := hσ
  have := hjI
  have := hjS
  have := hjT
  have := ‹IsTopologicalGroup E›
  IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
    (∀ a, sJ₀ a ∈ fam.positiveSplitComponent J) →
    (∀ a, characterLog F (fam.P J) (sJ₀ a) = a.toAdd) →
    (∀ a, π (sJ a) = map F (fam.P J) G (fam.p J) (sJ₀ a)) →
    ∀ φ : E → ℂ,
      IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ (fam.iU I) (fam.l I) jI)
        (K.comap (ofInfinite F G).toMonoidHom) rho φ →
      ∃ S : Finset (ComplexCharacterParameter F (fam.P I₁)),
        ∀ lam : ComplexCharacterParameter F (fam.P I),
          let f := coverSubgroupConstantTerm u′ jS φ
          let lam₁ := parameterRestrict pc.source.inclusion lam
          (∀ e, Integrable (Inner f lam₁ e) μ) →
          ∃ T : ComplexCharacterParameter F (fam.P I₁) → E → ℂ,
            Pint f lam₁ = ∑ ν ∈ S, T ν ∧
            ∀ ν ∈ S, T ν ∈ coverSplitTranslateSpan fam π J (Pint f lam₁) ∧
              HasCoverSplitExponent sJ (halfModulusParameter F (fam.P J) +
                Weyl (ν + (lam₁ - halfModulusParameter F (fam.P I₁)))) (T ν)

set_option maxHeartbeats 1500000 in
/-- The source labels and the polynomial degree bound for a full-target
piece can both be fixed independently of the spectral parameter. -/
def CoverFullBruhatExponentsOfDegreeStatement : Prop :=
  have := hπ
  have := hσ
  have := hjI
  have := hjS
  have := hjT
  have := ‹IsTopologicalGroup E›
  IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
    (∀ a, sJ₀ a ∈ fam.positiveSplitComponent J) →
    (∀ a, characterLog F (fam.P J) (sJ₀ a) = a.toAdd) →
    (∀ a, π (sJ a) = map F (fam.P J) G (fam.p J) (sJ₀ a)) →
    ∀ φ : E → ℂ,
      IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ (fam.iU I) (fam.l I) jI)
        (K.comap (ofInfinite F G).toMonoidHom) rho φ →
      ∃ (S : Finset (ComplexCharacterParameter F (fam.P I₁))) (k : ℕ),
        ∀ lam : ComplexCharacterParameter F (fam.P I),
          let f := coverSubgroupConstantTerm u′ jS φ
          let lam₁ := parameterRestrict pc.source.inclusion lam
          (∀ e, Integrable (Inner f lam₁ e) μ) →
          ∃ T : ComplexCharacterParameter F (fam.P I₁) → E → ℂ,
            Pint f lam₁ = ∑ ν ∈ S, T ν ∧
            ∀ ν ∈ S, T ν ∈ coverSplitTranslateSpan fam π J (Pint f lam₁) ∧
              HasCoverSplitExponentOfDegree sJ (halfModulusParameter F (fam.P J) +
                Weyl (ν + (lam₁ - halfModulusParameter F (fam.P I₁)))) k (T ν)

set_option maxHeartbeats 3200000 in
theorem coverFullBruhatExponentsOfDegree :
    CoverFullBruhatExponentsOfDegreeStatement pc hK hπ hσ hjI hjS hjT sJ₀ sJ rho hsmooth hcalc := by
  intro hKmax hrho hJMem hJLog hJProj φ hφ
  have hp := pc.source.inclusion_comp
  have hv : v′ = v₁ := by rw [pc.target.inclusion_comp]
  let hKI₁ : IsIwasawaCompact (fam.p I₁) K := hK.of_range_eq (by rw [hp])
  obtain ⟨jS₁, jT₁, hjS₁, hjT₁, hEq⟩ := exists_coverIntertwiningConstantTerm_congr (fam.iU I₁)
    hK hKI₁ w.val hp hv jS jT hjS hjT
  let f₁ := coverSubgroupConstantTerm (F := F) (G := G) (H := fam.U I₁) (E := E) u₁ jS₁ φ
  let hParI := (fam.isCompatible I).parabolic
  let hPar := (fam.isCompatible I₁).parabolic
  let hUI := fam.isUnipotentRadical I
  let hU := fam.isUnipotentRadical I₁
  let hl := (fam.isCompatible I).levi
  let hl₁ := (fam.isCompatible I₁).levi
  have hLe : SubgroupFunctor.range (fam.p I₁) ≤ SubgroupFunctor.range (fam.p I) :=
    SubgroupFunctor.range_le_of_factor pc.source.inclusion hp
  have hR (a : AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range u₁)) (e : E) :
      φ (jS₁ a.val * e) = φ e := by
    have ha := (mem_rationalSubgroup_range_iff u₁ a.val).mp a.property
    have haP := rationalImage_le_of_range_le (fam.p I₁) (fam.p I) hLe
      (rationalImage_comp_le (fam.iU I₁) (fam.p I₁) ha)
    have haG := rationalImage_le_rationalSubgroup (fam.p I) haP
    rw [hjS₁.rational a.val haG]
    exact hφ.1 _ (rationalLift_mem_parabolicCoverSubgroup hjI hl hUI ⟨_, haG⟩ haP) e
  have hcompact := AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F u₁
    hU.1.smooth hU.1.connectedSpace hU.1.isUnipotent
  obtain ⟨hfC, hfU⟩ := coverConstantTermContinuity F G (fam.U I₁) u₁
    hcompact E jS₁ hjS₁.continuous φ hφ.2.1.1 hR
  let span₀ := Submodule.span ℂ (Set.range fun x :
      (positiveCentralTorusPoints fam.T fam.i (fam.l I₁ ≫ fam.p I₁)).comap π =>
    fun e : E => f₁ (x.val * e))
  have hfin : FiniteDimensional ℂ span₀ := coverConstantTermSplitComponentFiniteness
    F G (fam.P I) (fam.M I) (fam.U I)
    (fam.P I₁) (fam.M I₁) (fam.U I₁) fam.T (fam.p I) (fam.iU I) (fam.l I)
    (fam.p I₁) (fam.iU I₁) (fam.l I₁) fam.i (fam.torus I₁)
    fam.connectedReductive hParI hUI hl hPar hU hl₁ fam.maximalSplit (fam.torus_comp I₁) hLe
    E π σ hπ hσ jI jS₁ hjI hjS₁ K hKmax hKI₁ rho hsmooth hcalc φ hrho hφ
  have hSpan : FiniteDimensional ℂ (coverSplitTranslateSpan fam π I₁ f₁) := by
    let := hfin
    refine Submodule.finiteDimensional_of_le (S₂ := span₀) ?_
    apply Submodule.span_mono
    rintro g ⟨b, rfl⟩
    have hb : π b.val ∈ positiveCentralTorusPoints fam.T fam.i (fam.l I₁ ≫ fam.p I₁) := by
      obtain ⟨a, ha, hab⟩ := b.property
      obtain ⟨t, ht, rfl⟩ := ha
      rw [← hab]
      change map F (fam.P I₁) G (fam.p I₁)
        (map F (fam.A I₁).toGrp (fam.P I₁) (fam.a I₁ ≫ fam.l I₁) t) ∈ _
      rw [← map_comp_apply_of_hom, Category.assoc, map_comp_apply_of_hom (p := fam.l I₁ ≫ fam.p I₁)]
      let a : intrinsicSubgroup F (fam.A I₁) := ⟨t, ht⟩
      let factor := CommGroupScheme.groupHom (fam.f I₁)
      refine ⟨⟨map F (fam.A I₁).toGrp fam.T.toGrp factor t,
        map_intrinsicSubgroup_le F (fam.A I₁) fam.T (fam.f I₁) ⟨t, ht, rfl⟩, ?_⟩, ?_⟩
      · change map F fam.T.toGrp G fam.i (map F (fam.A I₁).toGrp fam.T.toGrp factor t) = _
        rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom]
        exact congrArg (fun q => map F (fam.A I₁).toGrp G q t) (fam.isCompatible I₁).factor_comp
      · rintro _ ⟨m, rfl⟩
        have hcentral := hl₁.isConnectedReductive
        let : IsAffineHom (fam.M I₁).X.hom := hcentral.isAffineHom
        have hc : IsCentral (fam.a I₁) := (fam.isCompatible I₁).splitComponent.isCentralSplitTorus.isCentral
        rw [← map_mul, ← map_mul]
        exact congrArg (map F (fam.M I₁) G (fam.l I₁ ≫ fam.p I₁))
          (positivePointMap_commute F (fam.M I₁) (fam.A I₁) (fam.a I₁) hc a m).eq.symm
    exact ⟨⟨b.val, hb⟩, rfl⟩
  obtain ⟨sI₀, sI, hIMem, _, hIInv, hsI, hIProj⟩ := exists_coverPositiveSplitSection hπ fam I₁
  obtain ⟨S, k, hS⟩ := coverIntertwiningExponentExpansionOfDegree pc.weylLevi pc.target.section_projection
    hπ hσ hjS₁ hjT₁ hKI₁ sI₀ sJ₀ sI sJ hIMem hIInv hJMem hJLog hsI hIProj hJProj
    f₁ hfC hfU hSpan
  refine ⟨S, k, ?_⟩
  intro lam f lam₁ hint
  obtain ⟨heq, hInt⟩ := hEq φ lam₁
  obtain ⟨T, hsum, hT⟩ := hS lam₁ (fun e => (hInt e).mp (hint e))
  dsimp only [f]
  rw [heq]
  exact ⟨T, hsum, hT⟩

theorem coverFullBruhatExponents :
    CoverFullBruhatExponentsStatement pc hK hπ hσ hjI hjS hjT sJ₀ sJ rho hsmooth hcalc := by
  intro hKmax hrho hJMem hJLog hJProj φ hφ
  obtain ⟨S, k, hS⟩ := coverFullBruhatExponentsOfDegree pc hK hπ hσ hjI hjS hjT sJ₀ sJ rho hsmooth hcalc
    hKmax hrho hJMem hJLog hJProj φ hφ
  refine ⟨S, ?_⟩
  intro lam f lam₁ hint
  obtain ⟨T, hsum, hT⟩ := hS lam hint
  exact ⟨T, hsum, fun ν hν => ⟨(hT ν hν).1, k, (hT ν hν).2⟩⟩

end Langlands.Covering.CentralCover
