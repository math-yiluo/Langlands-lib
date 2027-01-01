import Langlands.Covering.KazhdanPatterson.KPLeviCoinducedSections
import Langlands.Covering.KazhdanPatterson.KPSectionCoverMoments
import Langlands.Representation.Archimedean.ContinuousCoinducedHilbertCompletion

/-! # Hilbert coinduction for the adelic cover -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson.KPTraceCoverData
open Langlands.Archimedean _root_.MeasureTheory _root_.MeasureTheory.Measure
open private KPArchRadial.coverHaar_right from Langlands.Covering.KazhdanPatterson.KPSectionCoverMoments
open Global KTheory GlobalClassFieldTheory.Reciprocity ClosedSemidirect
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
section General
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
  {P : Subgroup G} (σ : ContRepresentation ℂ P Z)
local notation "F" => σ.coindV (subgroupSubtypeHom P)
local notation "A" => σ.coind (subgroupSubtypeHom P)

/-- A Hilbert realization of coinduction with its dense injection of continuous sections. -/
structure HilbertCoinduction where
  space : Type
  [normed : NormedAddCommGroup space]
  [inner : InnerProductSpace ℂ space]
  [complete : CompleteSpace space]
  action : G →* (space →L[ℂ] space)
  isometry : ∀ g x, ‖action g x‖ = ‖x‖
  continuous : ∀ x, Continuous fun g => action g x
  embed : F →L[ℂ] space
  injective : Function.Injective embed
  dense : DenseRange embed
  equivariant : ∀ g f, action g (embed f) = embed (A g f)

attribute [instance] HilbertCoinduction.normed HilbertCoinduction.inner HilbertCoinduction.complete

private theorem of_inner {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : G →* (H →L[ℂ] H)) (J : F →L[ℂ] H)
    (hi : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y)
    (hc : IsContinuousRepresentation π)
    (hj : Function.Injective J) (hd : DenseRange J)
    (he : ∀ g f, π g (J f) = J (A g f)) : Nonempty (HilbertCoinduction σ) := by
  unfold IsContinuousRepresentation at hc
  exact ⟨{ space := H
           normed := inferInstance
           inner := inferInstance
           complete := inferInstance
           action := π
           isometry := fun g => (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (π g)).mpr (hi g)
           continuous := fun x => hc.comp (continuous_id.prodMk (continuous_const (y := x)))
           embed := J
           injective := hj
           dense := hd
           equivariant := he }⟩

theorem nonempty_hilbertCoinduction [LocallyCompactSpace G] [SecondCountableTopology G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] [LocallyCompactSpace P] (hP : IsClosed (P : Set G))
    {U : Subgroup G} (hU : IsCompact (U : Set G))
    (hPU : Function.Surjective fun a : P × U => (a.1 : G) * (a.2 : G))
    (hmod : ∀ (p : P) (z : Z), ‖σ p z‖ ^ 2 = (modularCharacter p : ℝ) * ‖z‖ ^ 2) :
    Nonempty (HilbertCoinduction σ) := by
  let : MeasurableSpace P := borel _
  have : BorelSpace P := ⟨rfl⟩
  let ν : Measure P := Measure.haar
  have : ν.IsHaarMeasure := inferInstanceAs (IsHaarMeasure (Measure.haar : Measure P))
  obtain ⟨b,hb,hn⟩ := exists_hasCompactSupport_normalizingWeight hP hU hPU ν
  exact of_inner σ (coinducedHilbertAction σ b hb μ ν hn hmod)
    (coinducedHilbertEmbedding σ b hb μ ν hn hmod)
    (inner_coinducedHilbertAction σ b hb μ ν hn hmod)
    (isContinuousRepresentation_coinducedHilbertAction σ b hb μ ν hn hmod)
    (coinducedHilbertEmbedding_injective σ b hb μ ν hn hmod)
    (coinducedHilbertEmbedding_denseRange σ b hb μ ν hn hmod)
    (coinducedHilbertAction_embedding σ b hb μ ν hn hmod)

end General
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} {r : ℕ} (C : KPTraceCoverData hζ (r+1) c)
local notation "G" => C.datum.cocycle.Extension
local notation "cov" => isFiniteCentralCovering_kpCoverProjection C.datum C.levels C.proj
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace G := C.datum.adelicTopology
private local instance : IsTopologicalGroup G := C.datum.adelic_isTopologicalGroup C.levels
private local instance : AlgebraicGeometry.LocallyOfFiniteType (kpLinearScheme K (r+1)).X.hom := by
  have := (Langlands.GroupScheme.isConnectedReductive_generalLinear K (Fin (r+1))).smooth
  infer_instance
private local instance : LocallyCompactSpace G := (cov).locallyCompactSpace
private local instance : T2Space G := (cov).t2Space
private local instance : SecondCountableTopology G := (cov).secondCountableTopology
private local instance : MeasurableSpace G := borel _
private local instance : BorelSpace G := ⟨rfl⟩
private local instance : (coverHaarMeasure cov).IsHaarMeasure := isHaarMeasure_coverHaarMeasure cov
private local instance : (coverHaarMeasure cov).IsMulRightInvariant :=
  KPArchRadial.coverHaar_right C.datum C.levels C.proj

variable {C} {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
  {P : Subgroup C.datum.cocycle.Extension} (σ : ContRepresentation ℂ P Z)

/-- Choose a Hilbert realization using the two-sided Haar measure of the KP cover. -/
def hilbertCoinduction [LocallyCompactSpace P] (hP : IsClosed (P : Set G))
    {U : Subgroup G} (hU : IsCompact (U : Set G))
    (hPU : Function.Surjective fun a : P × U => (a.1 : G) * (a.2 : G))
    (hmod : ∀ (p : P) (z : Z), ‖σ p z‖ ^ 2 = (modularCharacter p : ℝ) * ‖z‖ ^ 2) :
    HilbertCoinduction σ :=
  (nonempty_hilbertCoinduction σ (coverHaarMeasure cov) hP hU hPU hmod).some

namespace HilbertCoinduction
variable {σ} (I : HilbertCoinduction σ)

/-- The adelic unitary action underlying the Hilbert realization. -/
def unitary : C.AdelicUnitaryAction I.space := ⟨I.action,I.isometry,I.continuous⟩

theorem hasDenseSections [CompleteSpace Z] {V : Finset (FinitePlace K)}
    {hV : C.IsUniformOutside V} {D : C.LeviSectionFamily} {e : Z ≃ₗ[ℂ] D.space}
    (hm : MatchesLocalInduction hV D σ e) : I.unitary.HasDenseSections hV D :=
  I.unitary.hasDenseSections_of_coind hm I.embed I.dense I.equivariant

/-- A central inducing scalar acts by the same scalar on the completion. -/
theorem central_scalar (p : P) (hp : p.val ∈ Subgroup.center G) (a : ℂ)
    (ha : ∀ z, σ p z = a • z) (x : I.space) : I.action p.val x = a • x := by
  refine congrFun (I.dense.equalizer (I.action p.val).continuous
    (continuous_const.smul continuous_id) ?_) x
  funext f
  change I.action p.val (I.embed f) = a • I.embed f
  rw [I.equivariant, ← map_smul]
  apply congrArg I.embed
  apply Subtype.ext
  apply ContinuousMap.ext
  intro g
  change f.val (g * p.val) = a • f.val g
  rw [Subgroup.mem_center_iff.mp hp g, ← ha]
  exact f.property p g

end HilbertCoinduction
end Langlands.KazhdanPatterson.KPTraceCoverData
