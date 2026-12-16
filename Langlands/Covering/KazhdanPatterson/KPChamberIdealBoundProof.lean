import Langlands.Covering.KazhdanPatterson.KPChamberIdealBoundStatement
import Langlands.Covering.KazhdanPatterson.KPChamberRadialSpanProof
import Langlands.Covering.RadialRemainderSetProof
import Langlands.Covering.StandardRadialFamilyProof
import Langlands.Global.GeneralLinearStandardParabolicFamily

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open KPTraceCoverData

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open Langlands.Covering.CentralCover Langlands.Global.ArchimedeanGL
open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
open Langlands.QuotientIntegration Langlands.Analysis Langlands.TraceFormula
open GlobalClassFieldTheory.Reciprocity Filter _root_.Topology
open NormalizedTwoCocycle.Extension (projection)
open AdelicGroupPoints InfiniteAdelicGroupPoints RepresentationGrowth
open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped NNReal Classical CategoryTheory.MonObj
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

private theorem finite_tagged_pullback {X A B Y : Type} (a : X → A) (s : X → Option Y)
    (f : B → A → ℂ) (g : B → X → ℂ)
    (hf : FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)))
    (he : ∀ b x, g b x = (s x).elim 0 (fun _ => f b (a x))) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range g)) := by
  let L : (A → ℂ) →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun h x => (s x).elim 0 (fun _ => h (a x))
      map_add' := by intro h k; ext x; cases e : s x <;> simp [e]
      map_smul' := by intro c h; ext x; cases e : s x <;> simp [e] }
  rw [show g = L ∘ f from funext fun b => funext (he b), Set.range_comp, ← Submodule.map_span]
  infer_instance

open GeneralLinearStandardFamily

private theorem constantTerm_factored {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {P : StandardParabolicFamily F G}
    {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {π : E →* AdelicGroupPoints F G} {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
    (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
    (L : CoverStandardRadicalLifts P π σ) (J : StandardIndex F G P.i P.ν)
    (f g : E → ℂ) (hf : Continuous f) (hi : IsLeftInvariantUnder σ.range f)
    (x a t y : E) (ha : ∃ u, L.lift J u * a * t = x)
    (hg : ∀ z, g z = f (z * (t⁻¹ * y))) : L.constantTerm J g x = L.constantTerm J f (a * y) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hleft := (L.constantTerm_invariant hπ hσ J (f := f) hf.measurable (by
    rintro _ ⟨w, rfl⟩ z
    exact hi _ ⟨_, rfl⟩ z)).2
  obtain ⟨u, hu⟩ := ha
  calc
    _ = L.constantTerm J f (x * (t⁻¹ * y)) := by
      simp only [CoverStandardRadicalLifts.constantTerm, coverQuotientConstantTerm, hg, mul_assoc]
    _ = _ := by
      rw [← hu, mul_assoc _ t, mul_inv_cancel_left, mul_assoc]
      exact hleft _ ⟨u, rfl⟩ _

private theorem elim_single_index {X Y : Type} (s : Option X) (p : X → Y) (j : Y)
    (hp : ∀ x, p x = j) (v : Y → ℂ) (w : ℂ) (hv : v j = w) :
    s.elim 0 (fun x => v (p x)) = s.elim 0 (fun _ => w) := by
  cases s with
  | none => rfl
  | some x => exact (congrArg v (hp x)).trans hv

set_option maxHeartbeats 250000 in
private theorem quotient_tag_eq {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {P : StandardParabolicFamily F G}
    {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {π : E →* AdelicGroupPoints F G} {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
    (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
    (L : CoverStandardRadicalLifts P π σ) (J : StandardIndex F G P.i P.ν)
    (hJ : ∀ α : P.top.val, P.omitSimpleRoot α.val = J)
    (Δ : Subgroup E) (x a t y : E) (root : Option P.top.val)
    (ha : ∃ u, L.lift J u * a * t = x)
    (f : LeftCosetSpace Δ → ℂ) (hf : Continuous (f ∘ LeftCosetSpace.mk Δ))
    (hi : IsLeftInvariantUnder σ.range (f ∘ LeftCosetSpace.mk Δ)) :
    root.elim 0 (fun α => L.constantTerm (P.omitSimpleRoot α.val)
      ((f ∘ LeftCosetSpace.rightTranslate Δ (t⁻¹ * y)) ∘ LeftCosetSpace.mk Δ) x) =
    root.elim 0 (fun _ => L.constantTerm J (f ∘ LeftCosetSpace.mk Δ) (a * y)) := by
  let g := (f ∘ LeftCosetSpace.rightTranslate Δ (t⁻¹ * y)) ∘ LeftCosetSpace.mk Δ
  have hg : ∀ z, g z = (f ∘ LeftCosetSpace.mk Δ) (z * (t⁻¹ * y)) := by
    intro z
    simp only [g, Function.comp_apply, LeftCosetSpace.rightTranslate_mk]
  exact elim_single_index root (fun α => P.omitSimpleRoot α.val) J hJ
    (fun j => L.constantTerm j g x) _
    (constantTerm_factored hπ hσ L J (f ∘ LeftCosetSpace.mk Δ) g hf hi x a t y ha hg)

set_option maxHeartbeats 250000 in
private theorem quotient_radial_span {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {P : StandardParabolicFamily F G}
    {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {π : E →* AdelicGroupPoints F G} {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
    (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
    (L : CoverStandardRadicalLifts P π σ) (J : StandardIndex F G P.i P.ν)
    (hJ : ∀ α : P.top.val, P.omitSimpleRoot α.val = J)
    (Δ : Subgroup E) (hΔ : σ.range ≤ Δ)
    (rep : LeftCosetSpace Δ → E) (root : LeftCosetSpace Δ → Option P.top.val)
    (t : LeftCosetSpace Δ → E)
    (a : LeftCosetSpace Δ → (positiveCentralTorusPoints P.T P.i (P.l J ≫ P.p J)).comap π)
    (ha : ∀ x, ∃ u, L.lift J u * (a x).val * t x = rep x)
    {d : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom) (hc : AdelicDifferentialCommutator F G hs)
    (B : Type) (f : B → LeftCosetSpace Δ → ℂ)
    (hf : ∀ b, IsSmoothFunction π (f b ∘ LeftCosetSpace.mk Δ))
    (I : Ideal (AdelicEnvelopingCenter F G hs))
    (hI : Module.Finite ℂ (AdelicEnvelopingCenter F G hs ⧸ I.restrictScalars ℂ))
    (hAnn : ∀ b, ∀ z ∈ I, coverEnvelopingValue hc (hf b) z.val = 0) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range (fun p : B × E => fun x =>
      (root x).elim 0 (fun α => L.constantTerm (P.omitSimpleRoot α.val)
        ((f p.1 ∘ LeftCosetSpace.rightTranslate Δ ((t x)⁻¹ * p.2)) ∘ LeftCosetSpace.mk Δ) (rep x))))) := by
  have hi (b : B) : IsLeftInvariantUnder σ.range (f b ∘ LeftCosetSpace.mk Δ) := by
    intro y hy z
    exact congrArg (f b) (LeftCosetSpace.mk_subgroup_mul Δ ⟨y, hΔ hy⟩ z)
  have hd := standardRadialFamily F G P J _ hs hc E π σ hπ L B
    (fun b => f b ∘ LeftCosetSpace.mk Δ) hf hi I hI hAnn
  refine finite_tagged_pullback a root _ _ hd ?_
  rintro ⟨b, y⟩ x
  exact quotient_tag_eq hπ hσ L J hJ Δ (rep x) (a x).val (t x) y (root x) (ha x) (f b) (hf b).1 (hi b)

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ 2 c)

local notation "E" => C.datum.cocycle.Extension
local notation "π" => kpCoverProjection C.datum
local notation "S" => kpLinearScheme K 2
local notation "Δ" => kpAutomorphicSubgroup C.datum C.rationalLift
local notation "q" => LeftCosetSpace.mk Δ
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
local notation "hs" => (isConnectedReductive_generalLinear K (Fin 2)).smoothDimension_spec
local notation "hc" => adelicDifferentialCommutator_of_smooth K S hs
local notation "ρ" => (𝟙 S : MatrixRepresentation S (Fin 2))

private local instance (m : ℕ) : LocallyOfFiniteType (kpLinearScheme K m).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin m)).smooth
  inferInstance

local notation "σ" => kpCoverRationalLift C.datum C.rationalLift
open AdelicSubgroupPoints AdelicSiegelFactors

private theorem factored_chamber :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    ∃ (H : C.TraceChamber) (J : StandardIndex K S H.P.i H.P.ν) (B : Set E),
      (∀ α : H.P.top.val, H.P.omitSimpleRoot α.val = J) ∧ IsCompact B ∧
      ∀ x, ∃ u, ∃ a : (positiveCentralTorusPoints H.P.T H.P.i (H.P.l J ≫ H.P.p J)).comap π,
        ∃ k ∈ B, H.lifts.lift J u * a.val * k = H.rep x := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  let cov := isFiniteCentralCovering_kpCoverProjection C.datum C.levels C.proj
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ C.s C.hs
    C.hcoeff C.hTor
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := fun a => Subtype.ext a.property
  let P := family K 2
  let J : StandardIndex K S P.i P.ν := ⟨∅, Set.empty_subset _⟩
  obtain ⟨lifts, T, B, hT, hB, hfac⟩ := radialRemainderSet K S _ P.i P.ν P.connectedReductive
    P.maximalSplit P.generic E π σ _ 2 hs hc ρ cov
    (isRationalLift_kpCoverRationalLift C.datum C.rationalLift hσ) (Nat.succ_pos 1)
  have hh (u : Q) : ∃ y : E, ∃ s, q y = u ∧ (y,s) ∈ T := by
    obtain ⟨y, hy, rfl⟩ := kpTrace_normOne_surjective C.datum C.levels C.proj C.rationalLift
      (Nat.succ_ne_zero 1) hA u
    obtain ⟨a,s,ha⟩ := hT.2.1 y hy
    have ham : σ a ∈ C.rationalLift.range := by
      rw [← range_kpCoverRationalLift C.datum C.rationalLift]
      exact ⟨a,rfl⟩
    exact ⟨_, s, LeftCosetSpace.mk_subgroup_mul Δ
      ⟨_, (le_sup_right : C.rationalLift.range ≤ Δ) ham⟩ y, ha⟩
  choose rep root hrep hroot using hh
  let H : C.TraceChamber := ⟨P,lifts,rep,root,hrep,T,hT,hroot⟩
  refine ⟨H, J, B, ?_, hB, fun x => hfac _ _ (hroot x)⟩
  have hsing : simpleRelativeRoots P.i P.ν =
      {GroupScheme.GeneralLinear.simpleRootCharacter K (N := 2) 0} := by
    refine (simpleRelativeRoots_eq K 2).trans ?_
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      rw [show i = 0 by omega]
      exact Set.mem_singleton _
    · rintro rfl
      exact ⟨0, rfl⟩
  intro α
  have hα : α.val ∈ simpleRelativeRoots P.i P.ν := α.property
  apply Subtype.ext
  change simpleRelativeRoots P.i P.ν \ {α.val} = ∅
  apply Set.eq_empty_of_forall_notMem
  rintro β ⟨hβ, hn⟩
  exact hn ((Set.mem_singleton_iff.mp (hsing.le hβ)).trans
    (Set.mem_singleton_iff.mp (hsing.le hα)).symm)

set_option maxHeartbeats 1900000 in
private theorem radial_span (H : C.TraceChamber) (J : StandardIndex K S H.P.i H.P.ν)
    (hJ : ∀ α : H.P.top.val, H.P.omitSimpleRoot α.val = J) :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    ∀ (t : Q → E)
      (a : Q → (positiveCentralTorusPoints H.P.T H.P.i (H.P.l J ≫ H.P.p J)).comap π),
      (∀ x, ∃ u, H.lifts.lift J u * (a x).val * t x = H.rep x) →
      ∀ (B : Type) (f : B → Q → ℂ) (hf : ∀ b, IsSmoothFunction π (f b ∘ q))
      (I : Ideal (AdelicEnvelopingCenter K S hs)),
      Module.Finite ℂ (AdelicEnvelopingCenter K S hs ⧸ I.restrictScalars ℂ) →
      (∀ b, ∀ z ∈ I, coverEnvelopingValue hc (hf b) z.val = 0) →
      FiniteDimensional ℂ (Submodule.span ℂ (Set.range (fun p : B × E => fun x =>
        H.mainTerm (f p.1 ∘ LeftCosetSpace.rightTranslate Δ ((t x)⁻¹ * p.2)) x))) := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  intro t a ha B f hf I hI hAnn
  let cov := isFiniteCentralCovering_kpCoverProjection C.datum C.levels C.proj
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ C.s C.hs
    C.hcoeff C.hTor
  have hl := isRationalLift_kpCoverRationalLift C.datum C.rationalLift hσ
  have hi : (σ).range ≤ Δ := by
    rw [range_kpCoverRationalLift C.datum C.rationalLift]
    exact le_sup_right
  exact quotient_radial_span cov hl H.lifts J hJ Δ hi H.rep H.root t a ha hs hc B f hf I hI hAnn

theorem kpChamberIdealBound : KPChamberIdealBoundStatement := by
  intro K _ _ n _ hζ c C
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  intro Q₀ q₀ G₀ h₀ d₀
  obtain ⟨H, J, B, hJ, hB, hfac⟩ := factored_chamber C
  choose u a t ht he using hfac
  refine ⟨H, ?_⟩
  intro ν hν _ I hI
  let A := {f : Q₀ → ℂ // MemLp f 2 ν ∧ (∃ N, C.TraceSmooth N f) ∧
    ∃ hf : IsSmoothFunction (kpCoverProjection C.datum) (f ∘ q₀),
      ∀ z ∈ I, coverEnvelopingValue d₀ hf z.val = 0}
  have hd := radial_span C H J hJ t a (fun x => ⟨u x, he x⟩) A (fun b => b.val)
    (fun b => b.property.2.2.choose) I hI (fun b => b.property.2.2.choose_spec)
  obtain ⟨g, hg, hg₂, hg₁, hb⟩ := kpChamberRadialSpan K n hζ 1 c C ν hν H A (fun b => b.val)
    t B hB ht (fun b => ⟨b.property.1, b.property.2.1⟩) hd
  exact ⟨g, hg, hg₂, hg₁, fun f hf hf' hsm hz => hb ⟨f, hf, hf', hsm, hz⟩⟩

end Langlands.KazhdanPatterson
