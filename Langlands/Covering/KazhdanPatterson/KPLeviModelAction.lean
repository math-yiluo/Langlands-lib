import Langlands.Covering.KazhdanPatterson.LocalSplitSecondCountable
import Langlands.Covering.KazhdanPatterson.KPLeviSectionIntegral
import Langlands.Covering.KazhdanPatterson.KPLeviTensorOccurrence
import Langlands.Covering.KazhdanPatterson.CoverNormalizedInductionUnitarity
import Langlands.Covering.KazhdanPatterson.KPLeviInducedLine
import Langlands.Covering.KazhdanPatterson.CoverModularCharacter
import Langlands.Analysis.Local.ModularCharacterTriviality
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.SchwartzCharacterSymmetry

/-! # Standard Hecke operators on fixed sections of a covered Levi model -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
namespace Langlands.KazhdanPatterson
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open _root_.MeasureTheory Correspondence Langlands.Unramified ClosedSemidirect
attribute [local instance] trivialCoefficientAction

variable {R : Type} [NormedAddCommGroup R] [InnerProductSpace ℂ R]
  {Z : Submodule ℂ R}

section Model
variable {H U : Type} [Group H] [TopologicalSpace H] [AddCommGroup U] [Module ℂ U]
  {π : Representation ℂ H U} {ξ : Representation ℂ H R}

theorem HasUnitaryLocalModel.unitarizable (h : HasUnitaryLocalModel π ξ Z) [Nontrivial Z] :
    IsUnitarizable π := by
  obtain ⟨x,hx⟩ := exists_ne (0 : Z)
  have h0 : innerSL ℂ x.val x.val ≠ 0 := fun e => hx (Subtype.ext (inner_self_eq_zero.mp e))
  obtain ⟨f,_,v,hv⟩ := h.2.2.1.test (innerSL ℂ x.val) x.property h0
  let := h.1
  have hf : Function.Injective f := by
    apply (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right
    intro e
    apply hv
    rw [e]
    exact map_zero _
  let a : InvariantPositiveForm ξ := ⟨InnerProductSpace.toCore,h.2.2.2⟩
  exact ⟨a.comap f hf⟩

variable [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]

theorem HasUnitaryLocalModel.separating (h : HasUnitaryLocalModel π ξ Z)
    (ρ : Representation ℂ H Z) (he : ∀ g x, (ρ g x).val = ξ g x.val) :
    HasSeparatingIntertwiners (smoothPart ρ) π := by
  let s : (smoothPart ρ).IntertwiningMap (ξ.comp (MonoidHom.id H)) :=
    ⟨Z.subtype.comp (smoothVectors ρ).subtype,fun g => LinearMap.ext fun x => he g x.val⟩
  intro x hx
  by_contra hn
  have h0 : s x ≠ 0 := fun e => hn (Subtype.ext (Subtype.ext e))
  obtain ⟨f,hf⟩ := h.2.2.1.compress (j := MonoidHom.id H) h.1 h.2.1 (isSmooth_smoothPart ρ)
    h.2.2.2 s x x.val.property h0
  exact hf (hx f)
end Model

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F)}
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (B : BlockShape (r+1))

/-- A section of normalized induction on a local cover, invariant under the
lift of the splitting subgroup on the right. -/
def IsKPLeviFixedSection {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (leviPreimage B σ) V) (f : σ.Extension → V) : Prop :=
  letI := D.topology
  haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  haveI := LocalFieldTopology.generalLinear_nonarchimedean F (r+1)
  haveI := D.locallyCompactSpace
  haveI := D.nonarchimedeanGroup
  IsFixedSection (trivialRadicalCharacter (kpParabolicTriple σ D hn B)) (kpLiftOpenSubgroup σ D) ρ f

variable {D hn B} (hD : IsKPNormalizedIntegralSplitData σ D hn)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p)

/-- Both standard tests and their adjoints act by the induced spherical
scalars after applying any algebraic linear functional to section values. -/
theorem IsKPLeviFixedSection.letters [Nontrivial Z]
    {ξ : Representation ℂ (leviPreimage B σ) R} {ρ : Representation ℂ (leviPreimage B σ) Z}
    (he : ∀ g x, (ρ g x).val = ξ g x.val) {f : σ.Extension → Z}
    (hf : IsKPLeviFixedSection D hn B ρ f) (ϖ : Fˣ) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F (r+1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    ∀ [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
      (μ : Measure σ.Extension) [μ.IsHaarMeasure]
      (Y : GenuineSmoothRep.{0,0,0} (leviPreimageCoefficientInclusion B σ) ε)
      (hY : HasUnitaryLocalModel Y.obj.representation ξ Z),
      let I := ((kpNormalizedInduction σ D hn ε B).obj Y).obj
      let K := kpLiftOpenSubgroup σ D
      let hK := isCompact_kpLiftOpenSubgroup hD
      ∀ (hd : Module.finrank ℂ (fixedVectors I.representation D.lift.range) = 1)
        (i : Fin (r+2)) (b : Bool) (x : σ.Extension) (L : Z →ₗ[ℂ] ℂ),
        let u := kpCoverStandardParameter σ μ K hK ϖ I.representation
          (isAdmissible_kpNormalizedInduction σ D hn B ε Y hY.2.1) hd E
        let a := kpCoverStandardTest σ μ K hK ϖ i
        let c := standardHeckeScalar E u i
        (∫ g, (if b then star a else a) g * L (f (x * g)) ∂μ) =
          (if b then starRingEnd ℂ c else c) * L (f x) := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
  have := LocalFieldTopology.generalLinear_nonarchimedean F (r+1)
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  have := D.nonarchimedeanGroup
  let : NeZero n := ⟨fun e => hn (by rw [e,Nat.cast_zero])⟩
  have := localSplit_secondCountableTopology σ D
  intro _ _ μ _ Y hY I K hK hd i b x L u a c
  have : μ.IsMulRightInvariant := ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
    (kpCover_modularCharacter σ D hn) μ
  have : μ.IsInvInvariant :=
    HarishChandraSchwartz.isInvInvariant_of_isMulLeftInvariant_of_isMulRightInvariant μ
  let T := kpParabolicTriple σ D hn B
  have : LocallyCompactSpace (leviPreimage B σ) := T.closed_M.locallyCompactSpace
  have hsep : HasSeparatingIntertwiners (smoothPart ρ) Y.obj.representation :=
    hY.separating ρ he
  have hu : IsUnitarizable I.representation :=
    ⟨kpNormalizedInductionPositiveForm σ D hn B ε Y hY.unitarizable.some⟩
  have hs := (kpCoverStandardParameter_letters σ μ K hK ϖ I.representation
    (isAdmissible_kpNormalizedInduction σ D hn B ε Y hY.2.1) hd E hu i).2 b
  exact IsFixedSection.integral (χ := trivialRadicalCharacter T) (ρ := ρ) (K := K) hf hK
    (exists_kpParabolic_mul_lift B hD) μ (if b then star a else a)
    (if b then starRingEnd ℂ c else c) hsep hs x L

end Langlands.KazhdanPatterson
