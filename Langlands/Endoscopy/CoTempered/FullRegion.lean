import Langlands.Endoscopy.CoTempered.FullIntegral
import Langlands.Representation.Plancherel.NormKernelTopologyProof

/-! # Restricting rational standard integrals to a list of norms -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Plancherel Plancherel.UnramifiedOperatorFamily
open Plancherel.StandardIntertwining MeasureTheory MeasureTheory.Measure Mixed
open Aubert.General Induction _root_.Topology
open scoped NNReal

universe g r i j v w
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

namespace NormList
variable {M : Type g} [Group M] [TopologicalSpace M]
  {I : Type i} {J : Type j} {ν : I → (M →* ℝ≥0ˣ)} {η : J → (M →* ℝ≥0ˣ)}
  (h : commonNormKernel ν ≤ commonNormKernel η)

def includeChar (z : unramifiedCharacters η) : unramifiedCharacters ν :=
  ⟨z.val, h.trans (show commonNormKernel η ≤ z.val.toMonoidHom.ker from z.property)⟩

theorem continuous_includeChar : Continuous (includeChar h) :=
  continuous_subtype_val.subtype_mk _

def pull (f : unramifiedRegularFunctions ν) : unramifiedRegularFunctions η :=
  ⟨fun z => f.val (includeChar h z), by
    refine Algebra.adjoin_induction
      (p := fun a _ => (fun z => a (includeChar h z)) ∈ unramifiedRegularFunctions η)
      ?_ ?_ ?_ ?_ f.property
    · rintro _ ⟨m, rfl⟩
      exact (unramifiedEvaluationRegular η m).property
    · exact fun c => (unramifiedRegularFunctions η).algebraMap_mem c
    · exact fun _ _ _ _ ha hb => (unramifiedRegularFunctions η).add_mem ha hb
    · exact fun _ _ _ _ ha hb => (unramifiedRegularFunctions η).mul_mem ha hb⟩

variable {V : Type v} [AddCommGroup V] [Module ℂ V] {W : Type w} [AddCommGroup W] [Module ℂ W]
  {Ω : Set (unramifiedCharacters ν)} {Δ : Set (unramifiedCharacters η)}
  (sub : Set.MapsTo (includeChar h) Δ Ω)

theorem rational {T : Ω → V →ₗ[ℂ] W} (rat : IsRationalOperatorOn Ω T) :
    IsRationalOperatorOn Δ (fun z => T ⟨_, sub z.property⟩) := by
  obtain ⟨d, hd, poly⟩ := rat
  refine ⟨pull h d, fun z => hd ⟨_, sub z.property⟩, fun v => ?_⟩
  obtain ⟨n, b, w, hw⟩ := poly v
  exact ⟨n, fun i => pull h (b i), w, fun z => hw ⟨_, sub z.property⟩⟩

end NormList

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [T2Space G]

section
variable {P Q M U V : Subgroup G} (d : IsSemidirectDecomposition P M U)
  (c : IsClosed (U : Set G)) (d' : IsSemidirectDecomposition Q M V)
  (c' : IsClosed (V : Set G)) (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
  (hP : IsClosed (P : Set G)) (hQ : IsClosed (Q : Set G))
  (hPK : ∀ g : G, ∃ p : P, ∃ k : K, g = (p : G) * (k : G))
  (hQK : ∀ g : G, ∃ q : Q, ∃ k : K, g = (q : G) * (k : G))
  (hr : Continuous d.projection) (hr' : Continuous d'.projection)
  [MeasurableSpace V] [BorelSpace V]
  [MeasurableSpace (U.subgroupOf V)] [BorelSpace (U.subgroupOf V)]
  [MeasurableSpace (QuotientSpace (U := U) V)] [BorelSpace (QuotientSpace (U := U) V)]
  (ρ : Measure (QuotientSpace (U := U) V)) (μ : Measure V) (ι : Measure (U.subgroupOf V))
  [IsHaarMeasure μ] [μ.Regular] [IsMulRightInvariant μ]
  [IsHaarMeasure ι] [ι.Regular] [IsMulRightInvariant ι]
  (compat : QuotientIntegration.IsCompatible (U.subgroupOf V) μ ι ρ)
  (closed : IsClosed (M : Set G)) (π : SmoothRep.{0,g,r} ℂ M)
  {I : Type i} {J : Type j} (ν : I → (M →* ℝ≥0ˣ)) (hν : ∀ i, Continuous (ν i))
  (η : J → (M →* ℝ≥0ˣ)) (hη : ∀ j, Continuous (η j))

/-- A region of full convergence with one rational compact operator
family, for the specified pair of radicals and quotient measure. -/
structure FullRegion (Ω : Set (unramifiedCharacters ν)) where
  src : IsUnimodularModulus U c
  tgt : IsUnimodularModulus V c'
  sq : SquaredModulusCompatibility d c d' c'
  full : ∀ z : Ω, domain d c V
    (π.twist z.val.val.toMonoidHom (unramifiedCharacter_isOpen_ker ν z.val)) ρ = ⊤
  rat : StandardCompactRationalOn d c src K hP hK hPK ν hν hr d' c' tgt hQ hQK hr'
    ρ μ ι compat closed sq Ω π full

namespace FullRegion
variable {d c d' c' K hK hP hQ hPK hQK hr hr' ρ μ ι compat closed π ν hν}
  {Ω : Set (unramifiedCharacters ν)}
  (R : FullRegion d c d' c' K hK hP hQ hPK hQK hr hr' ρ μ ι compat closed π ν hν Ω)

include R in
/-- Only the parameter space changes. The twists, integration measures
and values of the compact operators are unchanged. -/
theorem restrict (h : commonNormKernel ν ≤ commonNormKernel η)
    {Δ : Set (unramifiedCharacters η)} (sub : Set.MapsTo (NormList.includeChar h) Δ Ω) :
    FullRegion d c d' c' K hK hP hQ hPK hQK hr hr' ρ μ ι compat closed π η hη Δ where
  src := R.src
  tgt := R.tgt
  sq := R.sq
  full z := R.full ⟨_, sub z.property⟩
  rat := NormList.rational h sub R.rat

end FullRegion
end

namespace Series
variable {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
  {A B : Series.{g,r,0} (Parameters b k) K}

omit [T2Space G] in
theorem EntireTwists.continuous (hA : A.EntireTwists) (closed : IsClosed (A.D.M : Set G)) :
    Continuous A.χ := by
  let := closed.locallyCompactSpace
  have hopen := (commonNormKernelTopology _ _ A.ν A.continuous).1
  have hval (m : A.D.M) : Continuous (fun p => (A.χ p).val m) := by
    apply Units.continuous_iff.mpr
    refine ⟨continuous_iff_continuousAt.mpr (fun p => (hA m p (Set.mem_univ p)).continuousAt), ?_⟩
    simpa only [map_inv] using
      (show Continuous (fun p => ((A.χ p).val m⁻¹ : ℂ)) from
        continuous_iff_continuousAt.mpr (fun p => (hA _ p (Set.mem_univ p)).continuousAt))
  apply continuous_induced_rng.mpr
  apply (ContinuousMonoidHom.isInducing_toContinuousMap _ _).continuous_iff.mpr
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_iff_continuousAt.mpr
  rintro ⟨p,m⟩
  have hm : m⁻¹ * m ∈ commonNormKernel A.ν := by simp
  have he : ∀ᶠ z : Parameters b k × A.D.M in 𝓝 (p,m), m⁻¹ * z.2 ∈ commonNormKernel A.ν :=
    (continuous_const.mul continuous_snd).continuousAt (hopen.mem_nhds hm)
  apply ((hval m).comp continuous_fst).continuousAt.congr
  filter_upwards [he] with z hz
  have h : (A.χ z.1).val (m⁻¹ * z.2) = 1 := (A.χ z.1).property hz
  rw [map_mul, map_inv, inv_mul_eq_one] at h
  exact h

namespace WeylChange
variable (D : A.WeylChange B)
  [MeasurableSpace D.w.pullback.N] [BorelSpace D.w.pullback.N]
  [MeasurableSpace (A.D.N.subgroupOf D.w.pullback.N)]
  [BorelSpace (A.D.N.subgroupOf D.w.pullback.N)]
  [MeasurableSpace (QuotientSpace (U := A.D.N) D.w.pullback.N)]
  [BorelSpace (QuotientSpace (U := A.D.N) D.w.pullback.N)]
  (ρ : Measure (QuotientSpace (U := A.D.N) D.w.pullback.N))
  [IsLocallyFiniteMeasure ρ] [ρ.IsOpenPosMeasure]
  (μ : Measure D.w.pullback.N) (ι : Measure (A.D.N.subgroupOf D.w.pullback.N))
  [IsHaarMeasure μ] [μ.Regular] [IsMulRightInvariant μ]
  [IsHaarMeasure ι] [ι.Regular] [IsMulRightInvariant ι]
  (compat : QuotientIntegration.IsCompatible (A.D.N.subgroupOf D.w.pullback.N) μ ι ρ)
  (closed : IsClosed (A.D.M : Set G))
  {I : Type i} (ν : I → (A.D.M →* ℝ≥0ˣ)) (hν : ∀ i, Continuous (ν i))
  (h : commonNormKernel ν ≤ commonNormKernel A.ν)
  {Ω : Set (unramifiedCharacters ν)}
  (R : FullRegion A.D.split A.D.closed D.w.pullback.split D.w.pullback.closed
    K A.compact A.closed D.closed A.iwasawa D.iwasawa A.projection D.projection
    ρ μ ι compat closed A.A ν hν Ω)

/-- An entire mixed family meeting the open region at a single point
has an initial neighborhood for the continued integral. -/
def ofRegion (hA : A.EntireTwists) (ho : IsOpen Ω) (x : Parameters b k)
    (hx : NormList.includeChar h (A.χ x) ∈ Ω)
    (a d : unramifiedRegularFunctions A.ν)
    (hd : ∀ z : unramifiedCharacters A.ν, NormList.includeChar h z ∈ Ω → d.val z ≠ 0) :
    A.IntegralData B := by
  let Δ := NormList.includeChar h ⁻¹' Ω
  have hx' : ∀ᶠ p in 𝓝 x, A.χ p ∈ Δ :=
    (hA.continuous closed).continuousAt
      ((ho.preimage (NormList.continuous_includeChar h)).mem_nhds hx)
  have S := FullRegion.restrict A.ν A.continuous R h (Δ := Δ) (fun _ hz => hz)
  exact IntegralData.ofFull D hA x hx' S.src S.tgt ρ μ ι compat closed S.sq
    S.full S.rat a d (fun z => hd _ z.property)

end WeylChange
end Series
end Langlands.Endoscopy.CoTempered.MainDiagram
