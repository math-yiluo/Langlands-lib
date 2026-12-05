import Langlands.Global.AdeleQuotientCompactProof
import Langlands.Automorphic.SupercuspidalComponentRepresentation
import Langlands.Automorphic.SquareIntegrableComponent
import Langlands.Global.FiniteAdelicGL.PadicComparison
import Langlands.Automorphic.GeneralLinearCuspidalSummandPresentation
import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalTransferRelations
import Langlands.Shimura.Unitary.HarrisClozelGlobalJLCharts
import Langlands.Shimura.Unitary.HarrisClozelInfiniteTransfer
import Langlands.Shimura.Unitary.HarrisClozelGlobalJLSummand
import Langlands.TraceFormula.SummandArchimedeanComponent
import Langlands.TraceFormula.DivisionArchimedeanChart
import Langlands.TraceFormula.DivisionSplitLocalComparison
import Langlands.TraceFormula.TwoPlaceGlobalChoices

/-! # The transfer relation from a matching cuspidal summand of `L²([GL_n])`

Let `T` be a closed irreducible subrepresentation of the canonical quotient `L²` of the unit
group of a central division algebra `A` with the two-place datum, with factorization data
`D₁`, and let `P₂` be an irreducible cuspidal summand of `L²([GL_{r+1}])` with factorization
data `D₂`. If the local components of `D₁` and `D₂` correspond (Jacquet–Langlands partners at
the two division places, equivalent through matrix charts at the other finite places, unitarily
equivalent archimedean components), then `T` is in the global transfer relation with a
presentation of a cuspidal realization of `GL_{r+1}` whose closure is `P₂`
(`exists_globalTransfer_of_matchingSummand`). See the paired Markdown. -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open Langlands.Global Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.JacquetLanglands Langlands.Shimura.FiniteUnitary OperatorDeterminantSlice

namespace Langlands.Shimura.HarrisClozel

section Equivalences

variable {G H : Type} [Group G] [Group H] {V W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- A representation composed with `φ⁻¹` and then with `φ` is the representation itself. -/
def compSymmCompEquiv (φ : G ≃* H) (σ : Representation ℂ G W) :
    Representation.Equiv ((σ.comp φ.symm.toMonoidHom).comp φ.toMonoidHom) σ :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ W) fun g => LinearMap.ext fun x => by
    change σ (φ.symm (φ g)) x = σ g x
    rw [MulEquiv.symm_apply_apply]

/-- A representation composed with `φ` and then with `φ⁻¹` is the representation itself. -/
def compCompSymmEquiv (φ : G ≃* H) (π : Representation ℂ H V) :
    Representation.Equiv π ((π.comp φ.toMonoidHom).comp φ.symm.toMonoidHom) :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ V) fun g => LinearMap.ext fun x => by
    change π g x = π (φ (φ.symm g)) x
    rw [MulEquiv.apply_symm_apply]

/-- `ρ ≃ σ ∘ φ⁻¹` gives `ρ ∘ φ ≃ σ`. -/
theorem nonempty_comp_equiv_of_equiv_comp_symm (φ : G ≃* H) {ρ : Representation ℂ H V}
    {σ : Representation ℂ G W} (h : Nonempty (ρ.Equiv (σ.comp φ.symm.toMonoidHom))) :
    Nonempty (Representation.Equiv (ρ.comp φ.toMonoidHom) σ) :=
  h.map fun e => (CuspidalSupport.equivComp e φ.toMonoidHom).trans (compSymmCompEquiv φ σ)

/-- `π ∘ φ ≃ σ` gives `π ≃ σ ∘ φ⁻¹`. -/
theorem nonempty_equiv_comp_symm_of_comp_equiv (φ : G ≃* H) {π : Representation ℂ H V}
    {σ : Representation ℂ G W} (h : Nonempty (Representation.Equiv (π.comp φ.toMonoidHom) σ)) :
    Nonempty (π.Equiv (σ.comp φ.symm.toMonoidHom)) :=
  h.map fun e => (compCompSymmEquiv φ π).trans (CuspidalSupport.equivComp e φ.symm.toMonoidHom)

/-- Two representations with the same operators are equivalent. -/
def equivOfApplyEq {ρ σ : Representation ℂ G V} (h : ∀ g, ρ g = σ g) : ρ.Equiv σ :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ V) fun g => LinearMap.ext fun x => by
    change ρ g x = σ g x
    rw [h g]

end Equivalences

section LocalTransfer

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A] (p : Langlands.Global.FinitePlace E) (r : ℕ)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)
local notation "Gₐ" => divisionGroup (E := E) (A := A)

local instance inverseTransferRationalGroup : AddCommGroup (RationalInvariantFunctions E (r + 1)) :=
  Submodule.addCommGroup _
local instance inverseTransferContinuousGroup :
    AddCommGroup (ContinuousRationalFunctions E (r + 1)) :=
  Submodule.addCommGroup _
local instance inverseTransferFiniteSmoothGroup :
    AddCommGroup (FiniteSmoothRationalFunctions E (r + 1)) :=
  Submodule.addCommGroup _
local instance inverseTransferAutomorphicGroup : AddCommGroup (AutomorphicForms E (r + 1)) :=
  Submodule.addCommGroup _
local instance inverseTransferLocalAddCommGroup (X : LocalRealization E (r + 1) p) :
    AddCommGroup X.Space := Submodule.addCommGroup _

/-- **Split local transfer from the summands.** If the component `X` of a presentation is, in
the chart of the local points, equivalent to `ρ`, and `ρ` is equivalent to `τ` transported
through the chart `s`, then `τ` is a split local transfer of `X`. -/
theorem isSplitLocalTransfer_of_summands
    (s : FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p))
    (X : LocalRealization E (r + 1) p) {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (PlaceGroupPoints E GLG (.inr p)) V)
    (τ : Representation ℂ (PlaceGroupPoints E Gₐ (.inr p)) W)
    (e : Nonempty ((Langlands.TraceFormula.localRealizationPlaceRepresentation X).Equiv ρ))
    (f : Nonempty (ρ.Equiv (τ.comp
      (Langlands.TraceFormula.divisionSplitLocalEquiv E A (r + 1) p s).symm.toMonoidHom))) :
    IsSplitLocalTransfer (A := A) p (ModuleCat.of ℂ X.Space) X.representation
      (ModuleCat.of ℂ W) τ := by
  obtain ⟨e'⟩ := nonempty_equiv_comp_symm_of_comp_equiv
    (Langlands.TraceFormula.localGLHomeomorph E (r + 1) (.inr p)).toMulEquiv e
  obtain ⟨f'⟩ := nonempty_comp_equiv_of_equiv_comp_symm
    (Langlands.TraceFormula.divisionSplitLocalEquiv E A (r + 1) p s).toMulEquiv f
  exact isSplitLocalTransfer_of_equiv p r s (X := ModuleCat.of ℂ X.Space) (Y := ModuleCat.of ℂ W)
    X.representation ρ τ e'
    (f'.symm.trans (equivOfApplyEq
      (σ := ρ.comp (Langlands.TraceFormula.splitLocalTraceChart p s).toMonoidHom) fun g => rfl))

/-- **Division local transfer from the summands.** If the component `X` of a presentation is, in
the chart of the local points, equivalent to `ρ`, if `ρ` read on the matrix group is a
Jacquet–Langlands partner of `σ` on `Δˣ`, and `τ` transported to `Δˣ` by the chart `t` is
equivalent to `σ`, then `τ` is a division local transfer of `X`. -/
theorem isDivisionLocalTransfer_of_summands
    {Δ : Type} [DivisionRing Δ] [Algebra (FiniteCompletion E p) Δ]
    [FiniteDimensional (FiniteCompletion E p) Δ] [Algebra.IsCentral (FiniteCompletion E p) Δ]
    [TopologicalSpace Δ] [IsModuleTopology (FiniteCompletion E p) Δ]
    (t : FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p] Δ)
    (X : LocalRealization E (r + 1) p) {V W Z : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
    (ρ : Representation ℂ (PlaceGroupPoints E GLG (.inr p)) V)
    (τ : Representation ℂ (PlaceGroupPoints E Gₐ (.inr p)) W) (σ : Representation ℂ Δˣ Z)
    (e : Nonempty ((Langlands.TraceFormula.localRealizationPlaceRepresentation X).Equiv ρ))
    (hσ : completionJacquetLanglandsPair p (r + 1) Δ (ModuleCat.of ℂ V) (ModuleCat.of ℂ Z)
      (ρ.comp (Langlands.TraceFormula.localGLHomeomorph E (r + 1) (.inr p)).symm.toMonoidHom) σ)
    (f : Nonempty (Representation.Equiv (τ.comp
      (Langlands.TraceFormula.finiteAlgebraLocalChartContinuousEquiv E A p t).symm.toMonoidHom)
      σ)) :
    IsDivisionLocalTransfer (A := A) p (ModuleCat.of ℂ X.Space) X.representation
      (ModuleCat.of ℂ W) τ := by
  obtain ⟨e'⟩ := nonempty_equiv_comp_symm_of_comp_equiv
    (Langlands.TraceFormula.localGLHomeomorph E (r + 1) (.inr p)).toMulEquiv e
  obtain ⟨f'⟩ := nonempty_equiv_comp_symm_of_comp_equiv
    (Langlands.TraceFormula.finiteAlgebraLocalChartContinuousEquiv E A p t).symm.toMulEquiv f
  have h := completionJacquetLanglandsPair_of_equiv_left p r (X := ModuleCat.of ℂ V)
    (X' := ModuleCat.of ℂ X.Space) (Y := ModuleCat.of ℂ Z) σ hσ e'.symm
  exact isDivisionLocalTransfer_of_equiv p r t (X := ModuleCat.of ℂ X.Space)
    (Y := ModuleCat.of ℂ W) (Z := ModuleCat.of ℂ Z) X.representation σ τ h
    ((equivOfApplyEq (σ := σ.comp
      (Langlands.TraceFormula.finiteAlgebraLocalChartContinuousEquiv E A p t).toMonoidHom)
      fun g => rfl).trans f'.symm)

/-- The square-integrability predicate modulo the centre for a supplied group topology. -/
private abbrev squareIntegrableForTopology {G V : Type} [Group G]
    [AddCommGroup V] [Module ℂ V] (t : TopologicalSpace G) (ht : @IsTopologicalGroup G t _)
    (ρ : Representation ℂ G V) : Prop :=
  letI := t
  letI := ht
  letI : MeasurableSpace (G ⧸ Subgroup.center G) := borel _
  haveI : BorelSpace (G ⧸ Subgroup.center G) := ⟨rfl⟩
  ∀ (measure : MeasureTheory.Measure (G ⧸ Subgroup.center G)) [measure.IsHaarMeasure],
    IsSquareIntegrableModCenter ρ measure

private theorem squareIntegrableForTopology_congr {G V : Type} [Group G]
    [AddCommGroup V] [Module ℂ V] {t t' : TopologicalSpace G}
    (e : t = t') (ht : @IsTopologicalGroup G t _) (ht' : @IsTopologicalGroup G t' _)
    (ρ : Representation ℂ G V) :
    squareIntegrableForTopology t ht ρ → squareIntegrableForTopology t' ht' ρ := by
  cases e
  exact id

/-- **Supercuspidality of a presented component from the summand.** -/
theorem isSupercuspidal_of_summand (X : LocalRealization E (r + 1) p) (hX : X.IsIrreducible)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (PlaceGroupPoints E GLG (.inr p)) V)
    (e : Nonempty ((Langlands.TraceFormula.localRealizationPlaceRepresentation X).Equiv ρ))
    (hρ : GeneralLinear.IsSupercuspidal
      (ρ.comp (Langlands.TraceFormula.splitLocalChart E (r + 1) p).symm.toMonoidHom)) :
    X.IsSupercuspidal := by
  obtain ⟨e'⟩ := nonempty_equiv_comp_symm_of_comp_equiv
    (Langlands.TraceFormula.splitLocalChart E (r + 1) p).toMulEquiv e
  exact (LocalRealization.isSupercuspidal_iff_representation X).mpr
    ⟨hX, GeneralLinear.isSupercuspidal_of_equiv e'.symm hρ⟩

/-- **Square-integrability of a presented component from the summand.** -/
theorem isSquareIntegrable_of_summand (X : LocalRealization E (r + 1) p) (hX : X.IsIrreducible)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (PlaceGroupPoints E GLG (.inr p)) V)
    (e : Nonempty ((Langlands.TraceFormula.localRealizationPlaceRepresentation X).Equiv ρ))
    (hρ : letI : ValuativeRel (FiniteCompletion E p) :=
        (CompletionPadic.topologicalData p).valuativeRel
      haveI : IsNonarchimedeanLocalField (FiniteCompletion E p) :=
        (CompletionPadic.topologicalData p).localField
      IsSquareIntegrable
        (ρ.comp (Langlands.TraceFormula.splitLocalChart E (r + 1) p).symm.toMonoidHom)) :
    X.IsSquareIntegrable := by
  obtain ⟨e'⟩ := nonempty_equiv_comp_symm_of_comp_equiv
    (Langlands.TraceFormula.splitLocalChart E (r + 1) p).toMulEquiv e
  let : ValuativeRel (FiniteCompletion E p) := (CompletionPadic.topologicalData p).valuativeRel
  have : IsNonarchimedeanLocalField (FiniteCompletion E p) :=
    (CompletionPadic.topologicalData p).localField
  have h : IsSquareIntegrable X.representation := (isSquareIntegrable_iff_of_equiv e').mpr hρ
  exact ⟨hX, squareIntegrableForTopology_congr
    (FiniteAdelicGL.localGL_topology_eq E p (r + 1)) _ _ X.representation h⟩

end LocalTransfer

section InfiniteTransfer

variable {E : Type} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
  {A : Type} [Ring A] [Algebra E A] [FiniteDimensional E A] {r : ℕ}

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)
local notation "Gₐ" => divisionGroup (E := E) (A := A)

local instance inverseTransferInfiniteAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance inverseTransferInfiniteSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

local instance inverseTransferInfiniteRationalGroup :
    AddCommGroup (RationalInvariantFunctions E (r + 1)) := Submodule.addCommGroup _
local instance inverseTransferInfiniteContinuousGroup :
    AddCommGroup (ContinuousRationalFunctions E (r + 1)) := Submodule.addCommGroup _
local instance inverseTransferInfiniteFiniteSmoothGroup :
    AddCommGroup (FiniteSmoothRationalFunctions E (r + 1)) := Submodule.addCommGroup _
local instance inverseTransferInfiniteAutomorphicGroup :
    AddCommGroup (AutomorphicForms E (r + 1)) := Submodule.addCommGroup _
local instance inverseTransferInfiniteStableGroup :
    AddCommGroup (StableAutomorphicFunctions E (r + 1)) := Submodule.addCommGroup _
local instance inverseTransferInfiniteRealizationGroup (R : OperatorRealization E (r + 1)) :
    AddCommGroup R.Space := Submodule.addCommGroup _

omit [NumberField E] [CompactSpace (AdeleQuotient E)] in
/-- The two matrix charts of the infinite points of the unit group agree. -/
theorem infiniteDivisionChart_symm_apply
    (sInf : InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing E))
    (g : InfiniteAdelicGL E (r + 1)) :
    (infiniteDivisionChart sInf).symm g =
      (Langlands.TraceFormula.divisionInfiniteChart E A (r + 1) sInf).symm g := by
  apply (infiniteDivisionChart sInf).injective
  rw [MulEquiv.apply_symm_apply]
  exact ((Langlands.TraceFormula.divisionInfiniteChart E A (r + 1) sInf).apply_symm_apply g).symm

set_option maxHeartbeats 400000 in
/-- **Infinite transfer from the summands.** If the canonical closure of `R` is the summand `P₂`
and the archimedean components of `D₂` and of the factorization data `D₁` of `T` are unitarily
equivalent through the matrix charts, then `T` is in the infinite transfer relation with the
band completion of `R`. -/
theorem isInfiniteTransfer_of_summands
    [∀ v : Langlands.Global.FinitePlace E, TotallyDisconnectedSpace (PlaceGroupPoints E Gₐ (.inr v))]
    [∀ v : Langlands.Global.FinitePlace E,
      TotallyDisconnectedSpace (PlaceGroupPoints E GLG (.inr v))]
    {R : CuspidalOperatorRealization E r}
    {χ : IdeleClassGroup (𝓞 E) E →ₜ* ℂˣ} {hχ : ∀ z, ‖(χ z : ℂ)‖ = 1}
    {hRχ : R.realization.HasCentralCharacter χ} {b : R.realization.UnitaryForm}
    {hb : ComputesBandInnerProduct R.realization b}
    (hcomp : HasCanonicalRealizationCompletion E r R χ hχ hRχ b hb)
    {P₂ : Submodule ℂ (Lp ℂ 2 (canonicalMeasure E GLG))} [CompleteSpace P₂]
    (hclos : cuspidalRealizationClosure E r R = P₂)
    (sInf : InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing E))
    (hCST : CentralSplitTorusCharacterStatement.{0}) (hD : IsConnectedReductive Gₐ)
    (T : Subrepresentation (canonicalL2RightAction E Gₐ hCST hD)) [CompleteSpace T.toSubmodule]
    {U₁ : ∀ v : Langlands.Global.FinitePlace E, OpenSubgroup (PlaceGroupPoints E Gₐ (.inr v))}
    {hU₁ : ∀ v, IsCompact (U₁ v : Set (PlaceGroupPoints E Gₐ (.inr v)))}
    {μ₁ : ∀ v : Langlands.Global.FinitePlace E, Measure (PlaceGroupPoints E Gₐ (.inr v))}
    [∀ v, (μ₁ v).IsHaarMeasure] {μinf₁ : Measure (InfiniteAdelicGroupPoints E Gₐ)}
    [μinf₁.IsHaarMeasure]
    (D₁ : Langlands.TraceFormula.SummandFactorization hD U₁ hU₁ μ₁ μinf₁ T.toSubmodule)
    {U₂ : ∀ v : Langlands.Global.FinitePlace E, OpenSubgroup (PlaceGroupPoints E GLG (.inr v))}
    {hU₂ : ∀ v, IsCompact (U₂ v : Set (PlaceGroupPoints E GLG (.inr v)))}
    {μ₂ : ∀ v : Langlands.Global.FinitePlace E, Measure (PlaceGroupPoints E GLG (.inr v))}
    [∀ v, (μ₂ v).IsHaarMeasure] {μinf₂ : Measure (InfiniteAdelicGroupPoints E GLG)}
    [μinf₂.IsHaarMeasure]
    (D₂ : Langlands.TraceFormula.SummandFactorization (isConnectedReductive_generalLinear E
      (Fin (r + 1))) U₂ hU₂ μ₂ μinf₂ P₂)
    (harch : Langlands.TraceFormula.ArchimedeanUnitary.UnitarilyEquivalent
      (D₂.archimedeanTransport (GeneralLinearGroupPoints.infiniteHomeomorph E (r + 1)))
      (D₁.archimedeanTransport (Langlands.TraceFormula.divisionInfiniteChart E A (r + 1) sInf))) :
    IsInfiniteTransfer (A := A) (adelicCompletion R χ hχ hRχ b hb).action T.toRepresentation := by
  let σ := D₂.archimedeanTransport (GeneralLinearGroupPoints.infiniteHomeomorph E (r + 1))
  have hσ : Langlands.Archimedean.IsTopologicallyIrreducible σ :=
    (D₂.isIrreducibleUnitaryRepresentation_archimedeanTransport
      (GeneralLinearGroupPoints.infiniteHomeomorph E (r + 1))).2
  refine D₂.embedding_σ.elim fun j₂ hj₂ => D₁.embedding_σ.elim fun j₁ hj₁ =>
    harch.elim fun u hu => ?_
  have ha₀ : ∀ x, j₂ x ∈ cuspidalRealizationClosure E r R := fun x => hclos ▸ hj₂.1 x
  have ha : ∀ g x, j₂ (σ g x) = canonicalL2RightAction E GLG centralSplitTorusCharacter
      (isConnectedReductive_generalLinear E (Fin (r + 1))) (AdelicGroupPoints.ofInfinite E GLG
        ((GeneralLinearGroupPoints.infiniteHomeomorph E (r + 1)).symm g)) (j₂ x) :=
    fun g x => hj₂.2 _ x
  let b₀ := j₁.comp u.toLinearIsometry
  have hb₀ : ∀ x, b₀ x ∈ T.toSubmodule := fun x => hj₁.1 (u x)
  have hact : ∀ g x, b₀ (σ g x) = canonicalL2RightAction E Gₐ hCST hD
      (AdelicGroupPoints.ofInfinite E Gₐ ((infiniteDivisionChart sInf).symm g)) (b₀ x) := by
    intro g x
    have h1 : u (σ g x) = D₁.σ
        ((Langlands.TraceFormula.divisionInfiniteChart E A (r + 1) sInf).symm g) (u x) :=
      hu g x
    have h2 := hj₁.2 ((Langlands.TraceFormula.divisionInfiniteChart E A (r + 1) sInf).symm g)
      (u x)
    exact (congrArg j₁ h1).trans (h2.trans (congrArg (fun y =>
      canonicalL2RightAction E Gₐ hCST hD (AdelicGroupPoints.ofInfinite E Gₐ y) (b₀ x))
      (infiniteDivisionChart_symm_apply sInf g).symm))
  exact isInfiniteTransfer_of_canonicalConstituent hcomp sInf T σ hσ j₂ ha₀ ha b₀ hb₀ hact

end InfiniteTransfer

section Assembly

variable {E : Type} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
  {A : Type} [Ring A] [Algebra E A] [FiniteDimensional E A] {r : ℕ}

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)
local notation "Gₐ" => divisionGroup (E := E) (A := A)

local instance inverseTransferAssemblyAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance inverseTransferAssemblySmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

local instance inverseTransferAssemblyRationalGroup :
    AddCommGroup (RationalInvariantFunctions E (r + 1)) := Submodule.addCommGroup _
local instance inverseTransferAssemblyContinuousGroup :
    AddCommGroup (ContinuousRationalFunctions E (r + 1)) := Submodule.addCommGroup _
local instance inverseTransferAssemblyFiniteSmoothGroup :
    AddCommGroup (FiniteSmoothRationalFunctions E (r + 1)) := Submodule.addCommGroup _
local instance inverseTransferAssemblyAutomorphicGroup :
    AddCommGroup (AutomorphicForms E (r + 1)) := Submodule.addCommGroup _
local instance inverseTransferAssemblyStableGroup :
    AddCommGroup (StableAutomorphicFunctions E (r + 1)) := Submodule.addCommGroup _
local instance inverseTransferAssemblyRealizationGroup (R : OperatorRealization E (r + 1)) :
    AddCommGroup R.Space := Submodule.addCommGroup _
local instance inverseTransferAssemblyLocalGroup {p : Langlands.Global.FinitePlace E}
    (X : LocalRealization E (r + 1) p) : AddCommGroup X.Space := Submodule.addCommGroup _

set_option maxHeartbeats 1600000 in
/-- **The transfer relation from a matching cuspidal summand.** Let `T` be a closed
subrepresentation of the canonical quotient `L²` of the unit group of `A`, with factorization
data `D₁`, and let `P₂` be an irreducible cuspidal summand of `L²([GL_{r+1}])` with factorization
data `D₂`. Suppose that at `p₁` the component of `D₂` is equivalent to a supercuspidal `ρ₀` with
Jacquet–Langlands partner `σ₀`, equivalent through the chart `t₁` to the component of `D₁`; that
at `p₂` the component of `D₂` is square-integrable with a partner `B`, equivalent through `t₂` to
the component of `D₁`; that at every other finite place the components are equivalent through
the chart `s p`; and that the archimedean components are unitarily equivalent through the charts.
Then `T` is in the global transfer relation with a presentation of the source class of a
cuspidal realization of `GL_{r+1}` with unitary central character and band unitary form. -/
theorem exists_globalTransfer_of_matchingSummand
    [∀ v : Langlands.Global.FinitePlace E, TotallyDisconnectedSpace (PlaceGroupPoints E Gₐ (.inr v))]
    [∀ v : Langlands.Global.FinitePlace E,
      TotallyDisconnectedSpace (PlaceGroupPoints E GLG (.inr v))]
    {p₁ p₂ : Langlands.Global.FinitePlace E}
    (hCST : CentralSplitTorusCharacterStatement.{0}) (hD : IsConnectedReductive Gₐ)
    (T : Subrepresentation (canonicalL2RightAction E Gₐ hCST hD)) [CompleteSpace T.toSubmodule]
    {U₁ : ∀ v : Langlands.Global.FinitePlace E, OpenSubgroup (PlaceGroupPoints E Gₐ (.inr v))}
    {hU₁ : ∀ v, IsCompact (U₁ v : Set (PlaceGroupPoints E Gₐ (.inr v)))}
    {μ₁ : ∀ v : Langlands.Global.FinitePlace E, Measure (PlaceGroupPoints E Gₐ (.inr v))}
    [∀ v, (μ₁ v).IsHaarMeasure] {μinf₁ : Measure (InfiniteAdelicGroupPoints E Gₐ)}
    [μinf₁.IsHaarMeasure]
    (D₁ : Langlands.TraceFormula.SummandFactorization hD U₁ hU₁ μ₁ μinf₁ T.toSubmodule)
    (P₂ : Submodule ℂ (Lp ℂ 2 (canonicalMeasure E GLG))) [CompleteSpace P₂]
    (hirr₂ : Langlands.Analysis.IsIrreducibleSubrepresentation (canonicalL2RightAction E GLG
      centralSplitTorusCharacter (isConnectedReductive_generalLinear E (Fin (r + 1)))) P₂)
    (hcusp₂ : P₂ ≤ canonicalFullAEL2CuspidalSubmodule E GLG centralSplitTorusCharacter
      parabolicDynamic (isConnectedReductive_generalLinear E (Fin (r + 1))))
    {U₂ : ∀ v : Langlands.Global.FinitePlace E, OpenSubgroup (PlaceGroupPoints E GLG (.inr v))}
    {hU₂ : ∀ v, IsCompact (U₂ v : Set (PlaceGroupPoints E GLG (.inr v)))}
    {μ₂ : ∀ v : Langlands.Global.FinitePlace E, Measure (PlaceGroupPoints E GLG (.inr v))}
    [∀ v, (μ₂ v).IsHaarMeasure] {μinf₂ : Measure (InfiniteAdelicGroupPoints E GLG)}
    [μinf₂.IsHaarMeasure]
    (D₂ : Langlands.TraceFormula.SummandFactorization (isConnectedReductive_generalLinear E
      (Fin (r + 1))) U₂ hU₂ μ₂ μinf₂ P₂)
    {Δ₁ : Type} [DivisionRing Δ₁] [Algebra (FiniteCompletion E p₁) Δ₁]
    [FiniteDimensional (FiniteCompletion E p₁) Δ₁] [Algebra.IsCentral (FiniteCompletion E p₁) Δ₁]
    [TopologicalSpace Δ₁] [IsModuleTopology (FiniteCompletion E p₁) Δ₁]
    (t₁ : FiniteCompletion E p₁ ⊗[E] A ≃ₐ[FiniteCompletion E p₁] Δ₁)
    {Δ₂ : Type} [DivisionRing Δ₂] [Algebra (FiniteCompletion E p₂) Δ₂]
    [FiniteDimensional (FiniteCompletion E p₂) Δ₂] [Algebra.IsCentral (FiniteCompletion E p₂) Δ₂]
    [TopologicalSpace Δ₂] [IsModuleTopology (FiniteCompletion E p₂) Δ₂]
    (t₂ : FiniteCompletion E p₂ ⊗[E] A ≃ₐ[FiniteCompletion E p₂] Δ₂)
    (s : ∀ p : Langlands.Global.FinitePlace E, p ≠ p₁ → p ≠ p₂ →
      (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
        Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)))
    (sInf : InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing E))
    {V₀ Z₀ : Type} [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup Z₀] [Module ℂ Z₀]
    (ρ₀ : Representation ℂ (GeneralLinear (r + 1) (FiniteCompletion E p₁)) V₀)
    (σ₀ : Representation ℂ Δ₁ˣ Z₀)
    (h₀ρ : Nonempty (Representation.Equiv ((D₂.ρ p₁).comp
      (Langlands.TraceFormula.splitLocalChart E (r + 1) p₁).symm.toMonoidHom) ρ₀))
    (h₀sc : GeneralLinear.IsSupercuspidal ρ₀)
    (h₀JL : completionJacquetLanglandsPair p₁ (r + 1) Δ₁ (ModuleCat.of ℂ V₀)
      (ModuleCat.of ℂ Z₀) ρ₀ σ₀)
    (h₀τ : Nonempty (Representation.Equiv ((D₁.ρ p₁).comp
      (Langlands.TraceFormula.finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁).symm.toMonoidHom)
      σ₀))
    (h₁sq : letI : ValuativeRel (FiniteCompletion E p₂) :=
        (CompletionPadic.topologicalData p₂).valuativeRel
      haveI : IsNonarchimedeanLocalField (FiniteCompletion E p₂) :=
        (CompletionPadic.topologicalData p₂).localField
      IsSquareIntegrable
        ((D₂.ρ p₂).comp (Langlands.TraceFormula.splitLocalChart E (r + 1) p₂).symm.toMonoidHom))
    (B : SmoothRep.{0, 0, 0} ℂ Δ₂ˣ)
    (h₁JL : completionJacquetLanglandsPair p₂ (r + 1) Δ₂ (ModuleCat.of ℂ (D₂.V p₂))
      (ModuleCat.of ℂ B)
      ((D₂.ρ p₂).comp (Langlands.TraceFormula.splitLocalChart E (r + 1) p₂).symm.toMonoidHom)
      B.representation)
    (h₁τ : Nonempty (Representation.Equiv ((D₁.ρ p₂).comp
      (Langlands.TraceFormula.finiteAlgebraLocalChartContinuousEquiv E A p₂ t₂).symm.toMonoidHom)
      B.representation))
    (hsplit : ∀ (p : Langlands.Global.FinitePlace E) (h₁ : p ≠ p₁) (h₂ : p ≠ p₂),
      Nonempty ((D₂.ρ p).Equiv ((D₁.ρ p).comp
        (Langlands.TraceFormula.divisionSplitLocalEquiv E A (r + 1) p (s p h₁ h₂)).symm.toMonoidHom)))
    (harch : Langlands.TraceFormula.ArchimedeanUnitary.UnitarilyEquivalent
      (D₂.archimedeanTransport (GeneralLinearGroupPoints.infiniteHomeomorph E (r + 1)))
      (D₁.archimedeanTransport (Langlands.TraceFormula.divisionInfiniteChart E A (r + 1) sInf))) :
    ∃ (S : CuspidalOperatorRealization E r) (Q : CuspidalSpectralPresentation.{0, 0} S)
      (χ : IdeleClassGroup (𝓞 E) E →ₜ* ℂˣ) (hχ : ∀ z, ‖(χ z : ℂ)‖ = 1)
      (hSχ : S.realization.HasCentralCharacter χ) (b : S.realization.UnitaryForm)
      (hb : ComputesBandInnerProduct S.realization b),
      IsSupercuspidalTransferSource Q p₁ p₂ ∧
        IsDivisionAlgebraGlobalTransfer A Q p₁ p₂ χ hχ hSχ b hb hCST hD T := by
  classical
  refine (exists_presentedRealization_of_summand E r P₂ hirr₂ hcusp₂ D₂).elim
    fun S hS => hS.elim fun Q hQ => hQ.elim fun χ hχ' => hχ'.elim fun hχ h => h.elim
      fun hSχ h => h.elim fun b h => h.elim fun hb h => ?_
  obtain ⟨hsplitc, hcomp, hclos, hirr, e⟩ := h
  refine ⟨S, Q, χ, hχ, hSχ, b, hb, ⟨hsplitc, hirr, ?_, ?_⟩, fun p => ?_,
    isInfiniteTransfer_of_summands hcomp hclos sInf hCST hD T D₁ D₂ harch⟩
  · exact isSupercuspidal_of_summand p₁ r (Q.localComponent p₁) (hirr p₁).1 (D₂.ρ p₁) (e p₁)
      (h₀ρ.elim fun f => GeneralLinear.isSupercuspidal_of_equiv f.symm h₀sc)
  · exact isSquareIntegrable_of_summand p₂ r (Q.localComponent p₂) (hirr p₂).1 (D₂.ρ p₂) (e p₂)
      h₁sq
  · refine (D₁.embedding p).elim fun j₀ hj₀ => ?_
    obtain ⟨f, hf⟩ := exists_localIntertwiningMap_of_range_le T
      (AdelicGroupPoints.ofPlace E Gₐ (.inr p)) (D₁.irreducible p) j₀ hj₀.1 hj₀.2.1 hj₀.2.2
    refine ⟨ModuleCat.of ℂ (D₁.V p), D₁.ρ p, D₁.irreducible p, D₁.admissible p, ⟨f, hf⟩,
      ?_, fun h₁ h₂ => isSplitLocalTransfer_of_summands p r (s p h₁ h₂) (Q.localComponent p)
        (D₂.ρ p) (D₁.ρ p) (e p) (hsplit p h₁ h₂)⟩
    rintro (rfl | rfl)
    · exact isDivisionLocalTransfer_of_summands p r t₁ (Q.localComponent p) (D₂.ρ p) (D₁.ρ p)
        σ₀ (e p) (h₀ρ.elim fun f => completionJacquetLanglandsPair_of_equiv_left p r
          (X := ModuleCat.of ℂ V₀) (X' := ModuleCat.of ℂ (D₂.V p)) (Y := ModuleCat.of ℂ Z₀) σ₀
          h₀JL f.symm) h₀τ
    · exact isDivisionLocalTransfer_of_summands p r t₂ (Q.localComponent p) (D₂.ρ p) (D₁.ρ p)
        B.representation (e p) h₁JL h₁τ

omit [CompactSpace (AdeleQuotient E)] in
set_option maxHeartbeats 1600000 in
/-- The assembly `exists_globalTransfer_of_matchingSummand` for the member `P₁ i₀` of a Hilbert
sum, regarded as a subrepresentation. -/
theorem exists_globalTransfer_of_member
    [∀ v : Langlands.Global.FinitePlace E,
      TotallyDisconnectedSpace (PlaceGroupPoints E Gₐ (.inr v))]
    [∀ v : Langlands.Global.FinitePlace E, TotallyDisconnectedSpace (PlaceGroupPoints E
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)) (.inr v))] {p₁ p₂ : Langlands.Global.FinitePlace E}
    (hCST : CentralSplitTorusCharacterStatement.{0})
    (hD : IsConnectedReductive Gₐ)
    {I : Type} {P₁ : I → Submodule ℂ (Lp ℂ 2 (canonicalMeasure E Gₐ))} [∀ i, CompleteSpace (P₁ i)]
    {hirr₁ : ∀ i, Langlands.Analysis.IsIrreducibleSubrepresentation
      (canonicalL2RightAction E Gₐ centralSplitTorusCharacter hD) (P₁ i)} {i₀ : I}
    {U₁ : ∀ v : Langlands.Global.FinitePlace E, OpenSubgroup (PlaceGroupPoints E Gₐ (.inr v))}
    {hU₁ : ∀ v, IsCompact (U₁ v : Set (PlaceGroupPoints E Gₐ (.inr v)))}
    {μ₁ : ∀ v : Langlands.Global.FinitePlace E, Measure (PlaceGroupPoints E Gₐ (.inr v))}
    [∀ v, (μ₁ v).IsHaarMeasure] {μinf₁ : Measure (InfiniteAdelicGroupPoints E Gₐ)}
    [μinf₁.IsHaarMeasure]
    (D₁ : Langlands.TraceFormula.SummandFactorization hD U₁ hU₁ μ₁ μinf₁ (P₁ i₀))
    (P₂ : Submodule ℂ (Lp ℂ 2 (canonicalMeasure E
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)))))
    [CompleteSpace P₂]
    (hirr₂ : Langlands.Analysis.IsIrreducibleSubrepresentation (canonicalL2RightAction E
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E))
      centralSplitTorusCharacter (isConnectedReductive_generalLinear E (Fin (r + 1)))) P₂)
    (hcusp₂ : P₂ ≤ canonicalFullAEL2CuspidalSubmodule E
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E))
      centralSplitTorusCharacter parabolicDynamic (isConnectedReductive_generalLinear E (Fin (r + 1))))
    {U₂ : ∀ v : Langlands.Global.FinitePlace E, OpenSubgroup (PlaceGroupPoints E
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)) (.inr v))}
    {hU₂ : ∀ v, IsCompact (U₂ v : Set (PlaceGroupPoints E
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)) (.inr v)))}
    {μ₂ : ∀ v : Langlands.Global.FinitePlace E, Measure (PlaceGroupPoints E
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)) (.inr v))}
    [∀ v, (μ₂ v).IsHaarMeasure] {μinf₂ : Measure (InfiniteAdelicGroupPoints E
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)))}
    [μinf₂.IsHaarMeasure]
    (D₂ : Langlands.TraceFormula.SummandFactorization (isConnectedReductive_generalLinear E (Fin (r + 1))) U₂ hU₂ μ₂
      μinf₂ P₂)
    {Δ₁ : Type} [DivisionRing Δ₁] [Algebra (FiniteCompletion E p₁) Δ₁]
    [FiniteDimensional (FiniteCompletion E p₁) Δ₁] [Algebra.IsCentral (FiniteCompletion E p₁) Δ₁]
    [TopologicalSpace Δ₁] [IsModuleTopology (FiniteCompletion E p₁) Δ₁]
    (t₁ : FiniteCompletion E p₁ ⊗[E] A ≃ₐ[FiniteCompletion E p₁] Δ₁)
    {Δ₂ : Type} [DivisionRing Δ₂] [Algebra (FiniteCompletion E p₂) Δ₂]
    [FiniteDimensional (FiniteCompletion E p₂) Δ₂] [Algebra.IsCentral (FiniteCompletion E p₂) Δ₂]
    [TopologicalSpace Δ₂] [IsModuleTopology (FiniteCompletion E p₂) Δ₂]
    (t₂ : FiniteCompletion E p₂ ⊗[E] A ≃ₐ[FiniteCompletion E p₂] Δ₂)
    (s : ∀ p : Langlands.Global.FinitePlace E, p ≠ p₁ → p ≠ p₂ →
      (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
        Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)))
    (sInf : InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing E))
    {X₀ Y₀ : ModuleCat.{0} ℂ}
    (ρ₀ : Representation ℂ (GeneralLinear (r + 1) (FiniteCompletion E p₁)) X₀)
    (σ₀ : Representation ℂ Δ₁ˣ Y₀)
    (h₀ρ : Nonempty (Representation.Equiv ((D₂.ρ p₁).comp
      (Langlands.TraceFormula.splitLocalChart E (r + 1) p₁).symm.toMonoidHom) ρ₀))
    (h₀sc : GeneralLinear.IsSupercuspidal ρ₀)
    (h₀JL : completionJacquetLanglandsPair p₁ (r + 1) Δ₁ X₀ Y₀ ρ₀ σ₀)
    (h₀τ : Nonempty (Representation.Equiv ((D₁.ρ p₁).comp
      (Langlands.TraceFormula.finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁).symm.toMonoidHom) σ₀))
    (h₁sq : letI : ValuativeRel (FiniteCompletion E p₂) :=
        (CompletionPadic.topologicalData p₂).valuativeRel
      haveI : IsNonarchimedeanLocalField (FiniteCompletion E p₂) :=
        (CompletionPadic.topologicalData p₂).localField
      IsSquareIntegrable ((D₂.ρ p₂).comp (Langlands.TraceFormula.splitLocalChart E (r + 1) p₂).symm.toMonoidHom))
    (B : SmoothRep.{0, 0, 0} ℂ Δ₂ˣ)
    (h₁JL : letI : ValuativeRel (FiniteCompletion E p₂) :=
        (CompletionPadic.topologicalData p₂).valuativeRel
      haveI : IsNonarchimedeanLocalField (FiniteCompletion E p₂) :=
        (CompletionPadic.topologicalData p₂).localField
      IsJacquetLanglandsPair (FiniteCompletion E p₂) Δ₂ (r + 1)
        ((D₂.ρ p₂).comp (Langlands.TraceFormula.splitLocalChart E (r + 1) p₂).symm.toMonoidHom) B.representation)
    (h₁τ : Nonempty (Representation.Equiv ((D₁.ρ p₂).comp
      (Langlands.TraceFormula.finiteAlgebraLocalChartContinuousEquiv E A p₂ t₂).symm.toMonoidHom) B.representation))
    (hsplit : ∀ (p : Langlands.Global.FinitePlace E) (h₁ : p ≠ p₁) (h₂ : p ≠ p₂),
      Nonempty (Representation.Equiv (D₂.ρ p) ((D₁.ρ p).comp
        (Langlands.TraceFormula.divisionSplitLocalEquiv E A (r + 1) p (s p h₁ h₂)).symm.toMonoidHom)))
    (harch : Langlands.TraceFormula.ArchimedeanUnitary.UnitarilyEquivalent
      (D₂.archimedeanTransport (GeneralLinearGroupPoints.infiniteHomeomorph E (r + 1)))
      (D₁.archimedeanTransport (Langlands.TraceFormula.divisionInfiniteChart E A (r + 1) sInf))) :
    letI : CompactSpace (AdeleQuotient E) := compactSpace_adeleQuotient E
    ∃ (S : Langlands.Automorphic.CuspidalOperatorRealization E r)
      (Q : Langlands.Automorphic.CuspidalSpectralPresentation.{0, 0} S)
      (χ : IdeleClassGroup (𝓞 E) E →ₜ* ℂˣ) (hχ : ∀ z, ‖(χ z : ℂ)‖ = 1)
      (hSχ : S.realization.HasCentralCharacter χ) (b : S.realization.UnitaryForm)
      (hb : ComputesBandInnerProduct
        S.realization b),
      IsSupercuspidalTransferSource Q p₁ p₂ ∧
        IsDivisionAlgebraGlobalTransfer A Q p₁ p₂ χ hχ hSχ b hb
          hCST hD (subrepresentationOfIrreducible (hirr₁ i₀)) := by
  let : CompactSpace (AdeleQuotient E) := compactSpace_adeleQuotient E
  have : CompleteSpace
      (subrepresentationOfIrreducible (hirr₁ i₀)).toSubmodule :=
    inferInstanceAs (CompleteSpace (P₁ i₀))
  exact exists_globalTransfer_of_matchingSummand hCST hD
    (subrepresentationOfIrreducible (hirr₁ i₀)) D₁ P₂ hirr₂ hcusp₂
    D₂ t₁ t₂ s sInf ρ₀ σ₀ h₀ρ h₀sc h₀JL h₀τ h₁sq B h₁JL h₁τ hsplit harch


end Assembly

end Langlands.Shimura.HarrisClozel
