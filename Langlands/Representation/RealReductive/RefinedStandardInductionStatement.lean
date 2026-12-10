import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.BasicRepresentation
import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.LeviGroup
import Langlands.Representation.RealReductive.ParabolicLanglands
import Langlands.Representation.RealReductive.Tempered
import Langlands.Representation.RealReductive.Vogan.RefinedStandard

/-!
# Induction in stages for refined standard representations

The refining parabolic is defined by the negative of the real exponent.
The intermediate tempered induction takes place on its full Levi group.
-/

namespace Langlands.RealReductive

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
  Langlands.LinearLieGroup MeasureTheory
open scoped InnerProductSpace Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- Vogan's parabolic defined by `−Re ν` in the conventions of normalized right
covariance. Its nilradical consists of the root spaces for negative pairings
with `Re ν` on the original split part. -/
def ParabolicPair.IsDefinedByNegRealExponent (P Q : ParabolicPair R)
    (ν : P.ComplexDual) : Prop :=
  Q.splitPart ≤ P.splitPart ∧ P.leviSubgroup ≤ Q.leviSubgroup ∧
  Q.nilradical = ⨆ (α : Module.Dual ℝ P.splitPart)
    (_ : P.IsRoot α ∧ ∃ H, P.IsTraceDual α H ∧ (ν H).re < 0), P.rootSpace α

/-- Restriction of a representation of `Z_G(A)` to its zero Levi `M`. -/
def HilbertRepresentation.restrictToZeroLevi (P : ParabolicPair R)
    (π : HilbertRepresentation.{v, w} P.leviSubgroup) :
    HilbertRepresentation.{v, w} P.zeroLeviSubgroup :=
  let i : P.zeroLeviSubgroup →* P.leviSubgroup := Subgroup.inclusion fun _ hm => hm.1
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  { Space := π.Space
    action := π.action.comp i
    continuous_action := π.continuous_action.comp ((hi.comp continuous_fst).prodMk continuous_snd) }

/-- The intersection of the original split Lie algebra with the zero Levi Lie
algebra of the refining parabolic, both viewed in the ambient algebra. -/
noncomputable def ParabolicPair.splitPartInZeroLevi (P Q : ParabolicPair R) : Submodule ℝ 𝔸 :=
  P.splitPart ⊓ Q.zeroLeviLieAlgebra.toSubmodule.map R.lieAlgebra.toSubmodule.subtype

/-- Discrete-series inducing data for a cuspidal parabolic, with the Haar
measure on the zero slice of its zero Levi. -/
def IsVoganCuspidalRepresentation
    (P : ParabolicPair R) (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) : Prop :=
  P.IsCuspidal ∧ δ.IsIrreducible ∧ IsAdmissibleLC δ.action P.zeroLevi.maximalCompact ∧
    (letI : MeasurableSpace P.zeroLevi.zeroGroup := borel _
     letI : BorelSpace P.zeroLevi.zeroGroup := ⟨rfl⟩
     ∃ μ : Measure P.zeroLevi.zeroGroup, μ.IsHaarMeasure ∧ IsDiscreteSeries P.zeroLevi δ μ)

/-- Conjugacy of the cuspidal data by `K`. The pair specifies the split component
and its zero Levi. The choice of nilradical on these groups can vary. -/
def IsKConjugateCuspidalData
    (P : ParabolicPair R) (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (P' : ParabolicPair R) (δ' : HilbertRepresentation.{v, w} P'.zeroLeviSubgroup)
    (ν' : P'.ComplexDual) : Prop :=
  ∃ k : R.maximalCompact,
    let c := (MulAut.conj (k : G)).toMonoidHom
    P'.leviSubgroup = P.leviSubgroup.map c ∧
    P'.zeroLeviSubgroup = P.zeroLeviSubgroup.map c ∧
    Submodule.map (R.ad (k : G)) P.splitPart = P'.splitPart ∧
    (∀ (H : P.splitPart) (H' : P'.splitPart), (H' : 𝔸) = R.ad (k : G) H → ν' H' = ν H) ∧
    ∃ e : δ.Space ≃L[ℂ] δ'.Space,
      ∀ (m : P.zeroLeviSubgroup) (m' : P'.zeroLeviSubgroup), (m' : G) = c m →
        ∀ x, e (δ.action m x) = δ'.action m' (e x)

/-- A subspace that is the isometric image of an irreducible Hilbert representation
under a group intertwiner. -/
def HilbertRepresentation.IsIrreducibleSubrepresentation
    (π : HilbertRepresentation.{v, w} G) (U : Submodule ℂ π.Space) : Prop :=
  ∃ (τ : HilbertRepresentation.{v, w} G) (i : τ.Space →ₗᵢ[ℂ] π.Space),
    τ.IsIrreducible ∧ LinearMap.range i.toLinearMap = U ∧
    ∀ (g : G) (x : τ.Space), i (τ.action g x) = π.action g (i x)

/-- The inner induction on the full Levi and the corresponding parabolic for
induction in one stage on `G`. The choices include the parabolic inside the Levi
and the inducing representation transported to each model of `M`. -/
structure CuspidalInductionStages
    (P : ParabolicPair R) (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
    (ν : P.ComplexDual) where
  refiningParabolic : ParabolicPair R
  negRealExponent : P.IsDefinedByNegRealExponent refiningParabolic ν
  splitPartSum :
    P.splitPartInZeroLevi refiningParabolic ⊔ refiningParabolic.splitPart = P.splitPart
  splitPartDisjoint : Disjoint (P.splitPartInZeroLevi refiningParabolic) refiningParabolic.splitPart
  leviZeroGroup : refiningParabolic.leviGroup.zeroGroup.map refiningParabolic.leviSubgroup.subtype =
    refiningParabolic.zeroLeviSubgroup
  leviParabolic : ParabolicPair refiningParabolic.leviGroup
  leviSplitPart : leviParabolic.splitPart = P.splitPart
  leviZeroLevi :
    leviParabolic.zeroLeviSubgroup.map refiningParabolic.leviSubgroup.subtype = P.zeroLeviSubgroup
  fullParabolic : ParabolicPair R
  fullSplitPart : fullParabolic.splitPart = P.splitPart
  fullZeroLevi : fullParabolic.zeroLeviSubgroup = P.zeroLeviSubgroup
  fullNilradical :
    (fullParabolic.nilradicalSubgroup : Set G) =
      (leviParabolic.nilradicalSubgroup.map refiningParabolic.leviSubgroup.subtype : Set G) *
        (refiningParabolic.nilradicalSubgroup : Set G)
  onLevi : HilbertRepresentation.{v, w} leviParabolic.zeroLeviSubgroup
  onFull : HilbertRepresentation.{v, w} fullParabolic.zeroLeviSubgroup
  sameActionOnLevi : ∃ e : δ.Space ≃ₗᵢ[ℂ] onLevi.Space,
    ∀ (m : P.zeroLeviSubgroup) (m' : leviParabolic.zeroLeviSubgroup),
      (m' : refiningParabolic.leviSubgroup).val = (m : G) →
      ∀ x, e (δ.action m x) = onLevi.action m' (e x)
  sameActionOnFull : ∃ e : δ.Space ≃ₗᵢ[ℂ] onFull.Space,
    ∀ (m : P.zeroLeviSubgroup) (m' : fullParabolic.zeroLeviSubgroup), (m' : G) = (m : G) →
      ∀ x, e (δ.action m x) = onFull.action m' (e x)
  leviExponent : leviParabolic.ComplexDual
  imaginary : ∀ H, (leviExponent H).re = 0
  leviExponentOnSplit : ∀ (H : leviParabolic.splitPart),
    (H : 𝔸) ∈ refiningParabolic.splitPart → leviExponent H = 0
  leviExponentOnZeroLevi : ∀ (H : leviParabolic.splitPart) (H' : P.splitPart),
    (H : 𝔸) = (H' : 𝔸) → (H : 𝔸) ∈ P.splitPartInZeroLevi refiningParabolic → leviExponent H = ν H'
  refiningExponent : refiningParabolic.ComplexDual
  refiningExponentRestriction : ∀ (H : refiningParabolic.splitPart) (H' : P.splitPart),
    (H : 𝔸) = (H' : 𝔸) → refiningExponent H = ν H'
  negativeChamber : ∀ α ∈ refiningParabolic.positiveRoots, ∀ H,
    refiningParabolic.IsTraceDual α H → (refiningExponent H).re < 0
  fullExponent : fullParabolic.ComplexDual
  fullExponentRestriction : ∀ (H : fullParabolic.splitPart) (H' : P.splitPart),
    (H : 𝔸) = (H' : 𝔸) → fullExponent H = ν H'

/-- Irreducible tempered summands of the inner induction on the full Levi group. -/
structure CuspidalInductionSummands
    {P : ParabolicPair R} {δ : HilbertRepresentation.{v, max v w} P.zeroLeviSubgroup}
    {ν : P.ComplexDual} (d : CuspidalInductionStages P δ ν) where
  count : ℕ
  representation : Fin count → HilbertRepresentation.{v, max v w} d.refiningParabolic.leviSubgroup
  embedding : ∀ i, (representation i).Space →ₗᵢ[ℂ]
    (d.leviParabolic.normalizedInduction d.onLevi d.leviExponent).Space
  intertwines : ∀ i g x, embedding i ((representation i).action g x) =
    (d.leviParabolic.normalizedInduction d.onLevi d.leviExponent).action g (embedding i x)
  orthogonal : ∀ i j, i ≠ j →
    ∀ (x : (representation i).Space) (y : (representation j).Space),
      ⟪embedding i x, embedding j y⟫_ℂ = 0
  spans : (⨆ i, LinearMap.range (embedding i).toLinearMap) = ⊤
  irreducible : ∀ i, (representation i).IsIrreducible
  tempered : ∀ i,
    let L := d.refiningParabolic.leviGroup
    letI : MeasurableSpace L.zeroGroup := borel _
    letI : BorelSpace L.zeroGroup := ⟨rfl⟩
    ∃ μ : Measure L.zeroGroup, μ.IsHaarMeasure ∧ IsTempered L (representation i) μ
  trivialSplitAction : ∀ (i : Fin count) (H : d.refiningParabolic.splitPart) (x : (representation i).Space),
    (representation i).action (d.refiningParabolic.splitPartExp H) x = x
  leviHasConnectedRealPoints : d.refiningParabolic.leviGroup.IsConnectedRealPoints

namespace CuspidalInductionSummands

variable {P : ParabolicPair R} {δ : HilbertRepresentation.{v, max v w} P.zeroLeviSubgroup}
  {ν : P.ComplexDual} {d : CuspidalInductionStages P δ ν}

/-- Inducing an irreducible summand of the intermediate representation to `G`. -/
noncomputable def induce (S : CuspidalInductionSummands d) (i : Fin S.count) :
    HilbertRepresentation.{v, max v w} G :=
  d.refiningParabolic.normalizedInduction
    ((S.representation i).restrictToZeroLevi d.refiningParabolic) d.refiningExponent

end CuspidalInductionSummands

/-- The negative-chamber induction from each irreducible Levi summand has a
unique irreducible subrepresentation. Induction in stages gives the direct-sum
decomposition of the original principal series, identifies Vogan's refined
standard modules, and realizes each summand by fine basic data. -/
def RefinedStandardInductionStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsConnectedRealPoints →
  (∀ (P : ParabolicPair R) (δ : HilbertRepresentation.{v, max v w} P.zeroLeviSubgroup)
      (ν : P.ComplexDual), IsVoganCuspidalRepresentation P δ →
    Nonempty (CuspidalInductionStages P δ ν) ∧
    ∀ d : CuspidalInductionStages P δ ν,
    let principal := d.fullParabolic.normalizedInduction d.onFull d.fullExponent
    let innerInduction := d.leviParabolic.normalizedInduction d.onLevi d.leviExponent
    let inStages := d.refiningParabolic.normalizedInduction
      (innerInduction.restrictToZeroLevi d.refiningParabolic) d.refiningExponent
    ∃ S : CuspidalInductionSummands d,
      (∀ i, ∃! U, (S.induce i).IsIrreducibleSubrepresentation U) ∧
      inStages.IsEquivalent principal ∧
      (∃ e : ∀ i, (S.induce i).Space →ₗᵢ[ℂ] principal.Space,
        (∀ i g x, e i ((S.induce i).action g x) = principal.action g (e i x)) ∧
        (∀ i j, i ≠ j → ∀ (x : (S.induce i).Space)
          (y : (S.induce j).Space), ⟪e i x, e j y⟫_ℂ = 0) ∧
        (⨆ i, LinearMap.range (e i).toLinearMap) = ⊤) ∧
      (∀ γ : VoganCharacterData R, γ.HasCuspidalData P δ ν →
        ∃ (n : ℕ) (X : ModuleRep.{v, u, max v w} R.harishChandraPair)
          (Y : Fin n → ModuleRep.{v, u, max v w} R.harishChandraPair)
          (e : Fin n ≃ Fin S.count),
          γ.IsRefinedStandardDecomposition X Y ∧
          R.IsHarishChandraModel principal.toFrechet X ∧
          ∀ i, R.IsHarishChandraModel (S.induce (e i)).toFrechet (Y i)) ∧
      ∀ i, ∃ (P' : ParabolicPair R) (δ' : HilbertRepresentation.{v, max v w} P'.zeroLeviSubgroup)
        (η : P'.ComplexDual),
        P'.parabolicSubgroup ≤ d.refiningParabolic.parabolicSubgroup ∧
        d.refiningParabolic.splitPart ≤ P'.splitPart ∧
        P'.IsFineBasicData δ' η ∧
        (∀ (H : P'.splitPart), (H : 𝔸) ∈ P'.splitPartInZeroLevi d.refiningParabolic → (η H).re = 0) ∧
        (∀ (H : P'.splitPart) (H' : d.refiningParabolic.splitPart), (H : 𝔸) = (H' : 𝔸) →
          η H = d.refiningExponent H') ∧
        (S.induce i).IsEquivalent (P'.normalizedInduction δ' η)) ∧
  ∀ (P P' : ParabolicPair R)
    (δ : HilbertRepresentation.{v, max v w} P.zeroLeviSubgroup)
    (δ' : HilbertRepresentation.{v, max v w} P'.zeroLeviSubgroup)
    (ν : P.ComplexDual) (ν' : P'.ComplexDual),
    IsVoganCuspidalRepresentation P δ → IsVoganCuspidalRepresentation P' δ' →
    ∀ (d : CuspidalInductionStages P δ ν) (d' : CuspidalInductionStages P' δ' ν')
      (S : CuspidalInductionSummands d) (S' : CuspidalInductionSummands d')
      (i : Fin S.count) (j : Fin S'.count) (τ : HilbertRepresentation.{v, max v w} G),
      τ.IsIrreducible →
      (∃ f : τ.Space →L[ℂ] (S.induce i).Space, Function.Injective f ∧
        ∀ g x, f (τ.action g x) = (S.induce i).action g (f x)) →
      (∃ f : τ.Space →L[ℂ] (S'.induce j).Space, Function.Injective f ∧
        ∀ g x, f (τ.action g x) = (S'.induce j).action g (f x)) →
      IsKConjugateCuspidalData P δ ν P' δ' ν'

end Langlands.RealReductive
