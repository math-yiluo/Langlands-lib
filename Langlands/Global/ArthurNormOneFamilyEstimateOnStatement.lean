import Langlands.Global.ArthurTruncationRapidDecayReduction

/-! # Arthur's norm-one family estimate on a set of truncation parameters

Arthur 2005, Proposition 13.2(b) and (13.5)–(13.6); Arthur 1980, Lemma 1.4 and its proof.
`IsNormOneFamilyEstimateOn` is the fixed-level family estimate `IsNormOneFamilyEstimate` with one
choice of differentiability order, differential operators and constant for all truncation
parameters of a set `U` beyond a threshold `c`. `NormOneFamilyEstimateOnStatement` asserts a
threshold, chosen before `U`, for which this holds on every `U` on which each simple root has
bounded absolute value. For `U = {T}` it is the fixed-parameter estimate
(`NormOneFamilyEstimateOnStatement.exists_isNormOneFamilyEstimate`). -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u w

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory
open scoped CategoryTheory.MonObj ENNReal NNReal

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  ArthurParabolicSpaces AdelicSiegelFactors RepresentationGrowth
open Langlands.Automorphic.GroupSchemeFunctions

/-- Arthur's family estimate with one choice of order, differential operators and
constant for the truncation parameters in `U` whose simple-root evaluations exceed `c`. -/
def IsNormOneFamilyEstimateOn {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
    {K : Subgroup (AdelicGroupPoints F G)} {d e N : ℕ} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
    (At : NormOneLieAtlas F G hsmooth e) (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅)) (ρ : MatrixRepresentation G (Fin N))
    (U : Set (V T)) (c : ℝ) : Prop :=
  ∀ C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅),
    C.compactSubgroup = K → ∀ (T₁ : V T) (n n₀ : ℕ), 0 < n → 0 < n₀ →
    ∀ (K₀ : Subgroup (FiniteAdelicGroupPoints F G))
      (hc : IsCompact (K₀ : Set (FiniteAdelicGroupPoints F G))),
      IsOpen (K₀ : Set (FiniteAdelicGroupPoints F G)) →
      ∃ (r : ℕ) (ops : Finset (NormOneDifferentialWord e)) (B : NNReal),
        0 < r ∧ (∀ X ∈ ops, X.OrderLE r) ∧
        ∀ Tp ∈ U, (∀ β ∈ simpleRelativeRoots i ν, c < eval T β Tp) →
          ∀ (Ω : Type w) [MeasurableSpace Ω] (m : Measure Ω)
            (φ : Ω → normOneSubgroup F G → ℂ),
            (∀ o, IsNormOneCr At r K₀ hc (φ o)) →
            Measurable (fun p : Ω × normOneSubgroup F G => φ p.1 p.2) →
            ∀ x : normOneSubgroup F G, (x : AdelicGroupPoints F G) ∈
                siegelSet hi hK hρ C (simpleFinset ν hG hi) T₁ →
              Measurable (fun o => normOneTruncation hG hi D hK hρ Tp (φ o) x) ∧
              ENNReal.ofReal (adelicSourceNorm F G ρ x ^ (n : ℝ)) *
                  (∫⁻ o, ENNReal.ofReal ‖normOneTruncation hG hi D hK hρ Tp (φ o) x‖ ∂m) ≤
                (B : ℝ≥0∞) * ⨆ y : normOneSubgroup F G,
                  ENNReal.ofReal (adelicSourceNorm F G ρ y ^ (-(n₀ : ℝ))) *
                    ∑ X ∈ ops, ∫⁻ o, ENNReal.ofReal ‖normOneDifferential At X (φ o) y‖ ∂m

/-- The threshold can be fixed before choosing the set of truncation parameters.
The common estimate assumes bounded absolute simple-root evaluations on that set. -/
def NormOneFamilyEstimateOnStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
    {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (_hν : IsGenericCocharacter i ν)
    (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅)) {d e N : ℕ}
    {hsmooth : SmoothOfRelativeDimension d G.X.hom}
    (At : NormOneLieAtlas F G hsmooth e) (ρ : MatrixRepresentation G (Fin N)),
    0 < N → IsClosedSubgroup ρ →
    ∃ c : ℝ, ∀ U : Set (V T),
      (∀ α ∈ simpleFinset ν hG hi, BddAbove ((fun Tp => |eval T α Tp|) '' U)) →
      IsNormOneFamilyEstimateOn.{u, w} At hG hi D hK hρ ρ U c

/-- The estimate on a set `U` gives the fixed-parameter estimate at each `T ∈ U` beyond the
threshold. -/
theorem IsNormOneFamilyEstimateOn.isNormOneFamilyEstimate {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
    {K : Subgroup (AdelicGroupPoints F G)} {d e N : ℕ} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
    {At : NormOneLieAtlas F G hsmooth e} {hG : IsConnectedReductive G} {hi : IsMaximalSplitTorus i}
    {D : RelativeRootReflectionData i} {hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K}
    {hρ : Function.Bijective (restrictToTorus F i ν ∅)} {ρ : MatrixRepresentation G (Fin N)}
    {U : Set (V T)} {c : ℝ}
    (h : IsNormOneFamilyEstimateOn.{u, w} At hG hi D hK hρ ρ U c) {Tp : V T} (hTp : Tp ∈ U)
    (hc : ∀ β ∈ simpleRelativeRoots i ν, c < eval T β Tp) :
    IsNormOneFamilyEstimate.{u, w} At hG hi D hK hρ ρ Tp := by
  intro C hC T₁ n n₀ hn hn₀ K₀ hK₀ hK₀o
  obtain ⟨r, ops, B, hr, hops, hbound⟩ := h C hC T₁ n n₀ hn hn₀ K₀ hK₀ hK₀o
  exact ⟨r, ops, B, hr, hops, hbound Tp hTp hc⟩

/-- **The single truncation parameter case.** `NormOneFamilyEstimateOnStatement`, applied to the
singletons `U = {T}`, gives a threshold beyond which the fixed-parameter estimate
`IsNormOneFamilyEstimate` holds. -/
theorem NormOneFamilyEstimateOnStatement.exists_isNormOneFamilyEstimate
    (hStmt : NormOneFamilyEstimateOnStatement.{u, w}) {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
    {K : Subgroup (AdelicGroupPoints F G)}
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅)) {d e N : ℕ}
    {hsmooth : SmoothOfRelativeDimension d G.X.hom}
    (At : NormOneLieAtlas F G hsmooth e) (ρ : MatrixRepresentation G (Fin N))
    (hN : 0 < N) (hClosed : IsClosedSubgroup ρ) :
    ∃ c : ℝ, ∀ Tp : V T, (∀ β ∈ simpleRelativeRoots i ν, c < eval T β Tp) →
      IsNormOneFamilyEstimate.{u, w} At hG hi D hK hρ ρ Tp := by
  obtain ⟨c, hc⟩ := hStmt hG hi hν D hK hρ At ρ hN hClosed
  refine ⟨c, fun Tp hTp => ?_⟩
  have hU : ∀ α ∈ simpleFinset ν hG hi, BddAbove ((fun Tp => |eval T α Tp|) '' {Tp}) :=
    fun _ _ => by rw [Set.image_singleton]; exact bddAbove_singleton
  exact (hc {Tp} hU).isNormOneFamilyEstimate (Set.mem_singleton Tp) hTp

end Langlands.Global.ArthurTruncation
