import Langlands.Covering.CentralCoverIntertwiningExponentTransport
import Langlands.Covering.CentralCoverIntertwiningTranslateSpan

/-!
# A fixed finite set of labels for covering intertwining exponents
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints EisensteinConstantTerm Multiplicative
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X}
  {c : fam.M J ⟶ fam.M I} {pr : fam.P J ⟶ fam.M J}
  (hW : IsWeylConjugation (fam.p I) (fam.l I) (fam.p J) (fam.l J) w c)
  (hpr : fam.l J ≫ pr = 𝟙 (fam.M J))
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  {jI : parabolicUnipotentImage F (fam.p I) (fam.iU I) →* E}
  {jJ : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J)) →* E}
  (hjI : IsUnipotentLift π σ _ jI) (hjJ : IsUnipotentLift π σ _ jJ)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p I) K)
  (sI₀ : Multiplicative (RealCharacterDual F (fam.P I)) →ₜ* AdelicGroupPoints F (fam.P I))
  (sJ₀ : Multiplicative (RealCharacterDual F (fam.P J)) →ₜ* AdelicGroupPoints F (fam.P J))
  (sI : Multiplicative (RealCharacterDual F (fam.P I)) →* E)
  (sJ : Multiplicative (RealCharacterDual F (fam.P J)) →* E)

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

local notation "radJ" => (fam.iU J ≫ fam.p J)
local notation "Γ" => intertwiningRationalSubgroup F (fam.p I) (fam.iU I) radJ (innerAdelicPoint F G w)
local notation "μ" => intertwiningMeasure F (fam.p I) (fam.iU I) radJ (innerAdelicPoint F G w)
local notation "inner" => intertwiningIntegrand hK π σ (fam.iU I) radJ jJ w
local notation "term" => intertwiningIntegral hK π σ (fam.iU I) radJ jJ w

/-- For a function finite under the lifted positive split action, the
convergent covering intertwining integrals have a finite set of affine
exponent labels independent of the spectral parameter. -/
def CoverIntertwiningExponentExpansionStatement : Prop :=
  have := hW
  have := hpr
  have := hπ
  have := hσ
  have := hjI
  have := hjJ
  have := ‹IsTopologicalGroup E›
  (∀ a, sI₀ a ∈ fam.positiveSplitComponent I) →
    (∀ x ∈ fam.positiveSplitComponent I, sI₀ (ofAdd (characterLog F (fam.P I) x)) = x) →
    (∀ a, sJ₀ a ∈ fam.positiveSplitComponent J) →
    (∀ a, characterLog F (fam.P J) (sJ₀ a) = a.toAdd) →
    Continuous sI →
    (∀ a, π (sI a) = map F (fam.P I) G (fam.p I) (sI₀ a)) →
    (∀ a, π (sJ a) = map F (fam.P J) G (fam.p J) (sJ₀ a)) →
    ∀ f : E → ℂ, Continuous f → (∀ n e, f (jI n * e) = f e) →
      FiniteDimensional ℂ (coverSplitTranslateSpan fam π I f) →
      ∃ S : Finset (ComplexCharacterParameter F (fam.P I)),
        ∀ lam, (∀ e, Integrable (inner f lam e) μ) →
          ∃ T : ComplexCharacterParameter F (fam.P I) → E → ℂ,
            term f lam = ∑ ν ∈ S, T ν ∧
            ∀ ν ∈ S, T ν ∈ coverSplitTranslateSpan fam π J (term f lam) ∧
              HasCoverSplitExponent sJ (halfModulusParameter F (fam.P J) +
                weylParameter (fam.l I) c pr (ν + (lam - halfModulusParameter F (fam.P I)))) (T ν)

/-- The labels and a common bound for the polynomial degrees can both
be chosen before the spectral parameter. -/
def CoverIntertwiningExponentExpansionOfDegreeStatement : Prop :=
  have := hW
  have := hpr
  have := hπ
  have := hσ
  have := hjI
  have := hjJ
  have := ‹IsTopologicalGroup E›
  (∀ a, sI₀ a ∈ fam.positiveSplitComponent I) →
    (∀ x ∈ fam.positiveSplitComponent I, sI₀ (ofAdd (characterLog F (fam.P I) x)) = x) →
    (∀ a, sJ₀ a ∈ fam.positiveSplitComponent J) →
    (∀ a, characterLog F (fam.P J) (sJ₀ a) = a.toAdd) →
    Continuous sI →
    (∀ a, π (sI a) = map F (fam.P I) G (fam.p I) (sI₀ a)) →
    (∀ a, π (sJ a) = map F (fam.P J) G (fam.p J) (sJ₀ a)) →
    ∀ f : E → ℂ, Continuous f → (∀ n e, f (jI n * e) = f e) →
      FiniteDimensional ℂ (coverSplitTranslateSpan fam π I f) →
      ∃ (S : Finset (ComplexCharacterParameter F (fam.P I))) (k : ℕ),
        ∀ lam, (∀ e, Integrable (inner f lam e) μ) →
          ∃ T : ComplexCharacterParameter F (fam.P I) → E → ℂ,
            term f lam = ∑ ν ∈ S, T ν ∧
            ∀ ν ∈ S, T ν ∈ coverSplitTranslateSpan fam π J (term f lam) ∧
              HasCoverSplitExponentOfDegree sJ (halfModulusParameter F (fam.P J) +
                weylParameter (fam.l I) c pr (ν + (lam - halfModulusParameter F (fam.P I)))) k (T ν)

set_option maxHeartbeats 2300000 in
theorem coverIntertwiningExponentExpansionOfDegree :
    CoverIntertwiningExponentExpansionOfDegreeStatement hW hpr hπ hσ hjI hjJ hK sI₀ sJ₀ sI sJ := by
  intro hIMem hIInv hJMem hJLog hsI hIProj hJProj f hf hfU hfin
  classical
  let r : ParabolicRootPresentation (fam.p I) (fam.l I) (fam.a I) :=
    ⟨⟨fam.T, fam.i, fam.ν, I.val, fam.f I⟩, fam.isCompatible I⟩
  obtain ⟨hFree, hFinite⟩ := r.rationalCharacters_free_finite fam.connectedReductive
  let W := Submodule.span ℂ (Set.range fun a : Multiplicative (RealCharacterDual F (fam.P I)) =>
    fun e : E => f (sI a * e))
  have hWle : W ≤ coverSplitTranslateSpan fam π I f := by
    apply Submodule.span_mono
    rintro g ⟨a, rfl⟩
    exact ⟨⟨sI a, ⟨sI₀ a, hIMem a, (hIProj a).symm⟩⟩, rfl⟩
  have hWfin : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hWle
  obtain ⟨S, parts, hsum, hParts⟩ := coverSplitExponentDecomposition sI f hFree hFinite hsI hf hWfin
  have hBound (ν) (hν : ν ∈ S) : ∃ k, HasCoverSplitExponentOfDegree sI ν k (parts ν) :=
    (hParts ν hν).2
  choose! degree hDegree using hBound
  let k := S.sup degree
  refine ⟨S, k, fun lam hint => ?_⟩
  have hTrans := coverIntertwiningTranslateSpan hW hπ hσ hjI hjJ hK f hf hfU lam hint
  have hProperties (ν) (hν : ν ∈ S) := hTrans (parts ν) (hWle ((hParts ν hν).1))
  refine ⟨fun ν => term (parts ν) lam, ?_, ?_⟩
  · funext e
    have hsplit : inner f lam e = fun x : LeftCosetSpace Γ => ∑ ν ∈ S, inner (parts ν) lam e x := by
      funext x
      simp only [intertwiningIntegrand, parameterTwist, hsum, Finset.sum_apply, Finset.sum_mul]
    simp only [intertwiningIntegral, Finset.sum_apply, hsplit]
    exact integral_finsetSum S fun ν hν => (hProperties ν hν).2.2.1 e
  · intro ν hν
    obtain ⟨hCont, hRad, hInt, hSpan⟩ := hProperties ν hν
    exact ⟨hSpan, coverIntertwiningExponentTransportOfDegree hW hpr hπ hσ hjI hjJ hK sI₀ sJ₀ sI sJ
      hIInv hJMem hJLog hIProj hJProj (parts ν) hCont hRad ν lam k
      (HasCoverSplitExponentOfDegree.mono sI (hDegree ν hν) (Finset.le_sup hν)) hInt⟩

theorem coverIntertwiningExponentExpansion :
    CoverIntertwiningExponentExpansionStatement hW hpr hπ hσ hjI hjJ hK sI₀ sJ₀ sI sJ := by
  intro hIMem hIInv hJMem hJLog hsI hIProj hJProj f hf hfU hfin
  obtain ⟨S, k, hS⟩ := coverIntertwiningExponentExpansionOfDegree hW hpr hπ hσ hjI hjJ hK sI₀ sJ₀ sI sJ
    hIMem hIInv hJMem hJLog hsI hIProj hJProj f hf hfU hfin
  refine ⟨S, fun lam hint => ?_⟩
  obtain ⟨T, hsum, hT⟩ := hS lam hint
  exact ⟨T, hsum, fun ν hν => ⟨(hT ν hν).1, k, (hT ν hν).2⟩⟩

end Langlands.Covering.CentralCover
