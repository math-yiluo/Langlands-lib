import Langlands.Endoscopy.Weighted.UnweightedClasses
import Langlands.Endoscopy.Weighted.PointedRestriction
import Langlands.Endoscopy.Nonstandard.RealizationBoundsProof
import Langlands.Endoscopy.LieTrace.OrdinaryUnit

/-! # The ordinary Lie algebra unit identity from Ngô's theorem -/

noncomputable section

set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

namespace Langlands.Endoscopy.Weighted

open Nonstandard

universe i x y g u w

attribute [local instance] LocalField.Laurent.valuativeRel

variable {D : BasedDatum.{i,x,y}} {H : BasedDatum.{i,x,y}} {Γ : Type g} [Group Γ] [Finite Γ]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {π : UnramifiedQuotient F Γ} {ρ σ : Γ →* D.datum.Aut} {η : Γ →* H.datum.Aut} {S : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace StandardDiagram

/-- The unweighted identity of the local data at the parameter `c`: the class sum of
the unit with its character equals the endoscopic class sum with all coefficients one. -/
def LocalData.UnweightedAt {R : ParameterRestriction ρ η S Set.univ}
    {e : V ≃ₗ[ℝ] RealCocharacters D} {es : Unit → V ≃ₗ[ℝ] RealCocharacters H} {χ : D.Y → ℂ}
    (X : (StandardDiagram.unweighted σ Set.univ R).LocalData π e es χ)
    (c : RegularParameter π ρ S) : Prop :=
  (X.U.family.data (X.image c)).unweightedValue (X.U.family.measures (X.image c))
      (X.character c) =
    ((X.Ui ()).family.data (R.map c)).unweightedValue ((X.Ui ()).family.measures (R.map c))
      (fun _ => 1)

/-- Over the Laurent series field with the residue field of `F`, some comparison data
for the unweighted diagram satisfy the unweighted identity at every integral regular
parameter. -/
def UnweightedLaurentInput (σ : Γ →* D.datum.Aut) (R : ParameterRestriction ρ η S Set.univ)
    (π : UnramifiedQuotient F Γ) (e : V ≃ₗ[ℝ] RealCocharacters D)
    (es : Unit → V ≃ₗ[ℝ] RealCocharacters H) (χ : D.Y → ℂ) : Prop :=
  ∃ Y : (StandardDiagram.unweighted σ Set.univ R).LocalData (ComparisonFields.laurent π).other
      e es χ,
    Y.Good ∧ ∀ c : IntegralRegularParameter (ComparisonFields.laurent π).other ρ S,
      Y.UnweightedAt c.val

end StandardDiagram

end Langlands.Endoscopy.Weighted

namespace Langlands.Endoscopy.LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LocalDuality LieKernel HarmonicAnalysis MeasureTheory Nonstandard
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances ValuativeRel

open Langlands.Ngo.PointedDatum
attribute [local instance] Langlands.Ngo.OrdinaryPair.field Langlands.Ngo.OrdinaryPair.valuation
  Langlands.Ngo.OrdinaryPair.topology Langlands.Ngo.OrdinaryPair.localField
attribute [local instance] LocalField.Laurent.valuativeRel

/-- The residue characteristic bound needed for the diagram and for Ngô's theorem. -/
theorem ordinaryUnit_bounds {k : Type} [Field k] [Finite k] {n : ℕ}
    (hp : eventualBound n < ringChar k) (D : BasedDatum) (hr : Module.finrank ℤ D.X ≤ n) :
    WaldspurgerGood n (ringChar k) ∧ Langlands.Ngo.GoodCharacteristic k D.base := by
  refine ⟨(good_of_eventualBound (CharP.prime_ringChar k) hp).2, Or.inr ?_⟩
  have hc := PrescribedDiagrams.Realization.coxeterBound_le_rank D hr
  have hm : 0 < minorBound n := by unfold minorBound; positivity
  unfold eventualBound at hp
  omega

/-- Geometric realization over the Laurent field at every integral parameter.
The ambient based action and the action on the common parameter differ by
the Weyl component of the pointed datum. -/
def NgoUnweightedStatement : Prop :=
  ∀ {Γ : Type} [Group Γ] [Finite Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    {D : BasedDatum.{0,0,0}} {ρG : Γ →* basedAutomorphisms D.datum D.base}
    (d : Langlands.Ngo.PointedDatum D ρG)
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (π : UnramifiedQuotient F Γ) (n : ℕ),
    Module.finrank ℤ D.X ≤ n → WaldspurgerGood n (ringChar (LocalField.ResidueField F)) →
    Langlands.Ngo.GoodCharacteristic (LocalField.ResidueField F) D.base →
    ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (e : V ≃ₗ[ℝ] RealCocharacters D) (es : Unit → V ≃ₗ[ℝ] RealCocharacters d.H)
      (X : (StandardDiagram.unweighted (ambientAction ρG) Set.univ d.restriction).LocalData
        π e es d.unitCharacter), X.Good →
      ∃ Y : (StandardDiagram.unweighted (ambientAction ρG) Set.univ d.restriction).LocalData
          (ComparisonFields.laurent π).other e es d.unitCharacter,
        Y.Good ∧ ∀ c : IntegralRegularParameter (ComparisonFields.laurent π).other
            d.parameterAction d.rootSet,
          ∃ P : Langlands.Ngo.OrdinaryPair.{0,0,0},
            P.k = LocalField.ResidueField F ∧ P.F = LaurentSeries (LocalField.ResidueField F) ∧
            P.D = D ∧ HEq P.d.κ d.κ ∧ HEq P.s.model Y.C.B ∧ HEq P.t.model (Y.Ci ()).B ∧
            P.MatchesSums (Y.U.family.data (Y.image c.val))
              (Y.U.family.measures (Y.image c.val)) (Y.character c.val)
              ((Y.Ui ()).family.data (d.restriction.map c.val))
              ((Y.Ui ()).family.measures (d.restriction.map c.val))

/-- Each row is represented by a common regular parameter, with both systems of
rational classes, their coefficients and their normalized integrals identified. -/
def OrdinaryRows {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    {ψ : UnitaryAdditiveCharacter F} (D : OrdinaryData G H) (P : Kernel G ψ) (Q : Kernel H ψ)
    (f : SchwartzBruhat (Space G)) (h : SchwartzBruhat (Space H))
    {A : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] [Finite Γ] [TopologicalSpace Γ]
    {ρG : Γ →* basedAutomorphisms A.datum A.base} (d : Langlands.Ngo.PointedDatum A ρG)
    {π : UnramifiedQuotient F Γ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters A} {es : Unit → V ≃ₗ[ℝ] RealCocharacters d.H}
    (X : (StandardDiagram.unweighted (ambientAction ρG) Set.univ d.restriction).LocalData
        π e es d.unitCharacter) : Prop :=
  ∀ y ∈ D.rows, Nonempty (Orbits G {x | D.image y x}) ∧ Nonempty (Orbits H (stable H K y)) ∧
    ∃ (c : RegularParameter π d.parameterAction d.rootSet) (z : ℝ), 0 < z ∧
      (∀ L : Orbits G {x | D.image y x},
        (X.U.family.data (X.image c)).MatchesClasses (X.U.family.measures (X.image c))
          (X.character c) z (fun i => D.Δ y (L.point i)) (fun i => P.J (L.point i) f)) ∧
      ∀ R : Orbits H (stable H K y),
        ((X.Ui ()).family.data (d.restriction.map c)).MatchesClasses
          ((X.Ui ()).family.measures (d.restriction.map c)) (fun _ => 1) z (fun _ => 1)
          (fun i => Q.J (R.point i) h)

/-- Realization of the two prescribed hyperspecial models in characteristic zero. -/
def OrdinaryUnitRealizationStatement : Prop :=
  ∀ n : ℕ, ∃ N : ℕ, ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G G H) (D : OrdinaryData G H),
    C.PinnedDuality → OrdinaryGeometry C D → (∀ g, C.twist g = g) → (∀ σ, C.u σ = 1) →
    Module.finrank ℤ (cocharacterLattice C.pinS.toSplitPinning.torus) ≤ n →
    N < ringChar (LocalField.ResidueField F) →
    ∀ (M₁ : IntegralModel ↥𝒪[F] F G) (M₂ : IntegralModel ↥𝒪[F] F H),
      IsReductive M₁.group → IsReductive M₂.group →
      (∀ y x, D.image y x → x ∈ hyperspecialLattice M₁ → lieDiscriminantFactor F x = 1 →
        D.Δ y x = 1) →
      ∀ {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (Q : Kernel H ψ),
        P.dg.val (M₁.integralPoints : Set (rationalPoints G)) = 1 →
        Q.dg.val (M₂.integralPoints : Set (rationalPoints H)) = 1 →
        (∀ y x, D.image y x → OrdinaryMeasuresCorrespond C P Q y x) →
        ∀ (f : SchwartzBruhat (Space G)) (h : SchwartzBruhat (Space H)),
          f.val = (hyperspecialLattice M₁).indicator 1 →
          h.val = (hyperspecialLattice M₂).indicator 1 →
          ∃ (A : BasedDatum.{0,0,0}) (Γ : Type) (_ : Group Γ) (_ : Finite Γ)
            (_ : TopologicalSpace Γ) (_ : DiscreteTopology Γ)
            (ρG : Γ →* basedAutomorphisms A.datum A.base) (d : Langlands.Ngo.PointedDatum A ρG)
            (π : UnramifiedQuotient F Γ) (V : Type) (_ : NormedAddCommGroup V)
            (_ : InnerProductSpace ℝ V) (_ : FiniteDimensional ℝ V)
            (e : V ≃ₗ[ℝ] RealCocharacters A) (es : Unit → V ≃ₗ[ℝ] RealCocharacters d.H)
            (X : (StandardDiagram.unweighted (ambientAction ρG) Set.univ d.restriction).LocalData
              π e es d.unitCharacter),
            Module.finrank ℤ A.X ≤ n ∧ HEq X.C.B M₁ ∧ HEq (X.Ci ()).B M₂ ∧
              X.Good ∧ OrdinaryRows (K := K) D P Q f h d X

/-- Waldspurger §4.9 follows from the realization, the transfer of the Laurent identity
by Ngô's theorem, and weighted facet independence: the Laurent identity transfers to `F`
along the residue field. -/
theorem ordinaryUnit_of_realization (hN : NgoUnweightedStatement)
    (hO : Langlands.Ngo.OrdinaryStatement.{0,0,0})
    (hW : WeightedFacetIndependenceStatement.{0,0,0,0,0,0,0,0})
    (hR : OrdinaryUnitRealizationStatement) : OrdinaryUnitStatement := by
  intro n
  obtain ⟨N, hN'⟩ := hR n
  refine ⟨max N (eventualBound n), fun C D hpin hD ht hu hn hp M₁ M₂ h₁ h₂ hΔ _ P Q hP hQ hm f h hf hh => ?_⟩
  obtain ⟨hp₁, hp₂⟩ := max_lt_iff.mp hp
  obtain ⟨A, Γ, _, _, _, _, ρG, d, π, V, _, _, _, e, es, X, hr, -, -, hX, hrows⟩ :=
    hN' C D hpin hD ht hu hn hp₁ M₁ M₂ h₁ h₂ hΔ P Q hP hQ hm f h hf hh
  obtain ⟨hg, hgood⟩ := ordinaryUnit_bounds hp₂ A hr
  have hL : StandardDiagram.UnweightedLaurentInput (ambientAction ρG) d.restriction π e es
      d.unitCharacter := by
    obtain ⟨Y, hY, hYc⟩ := hN d π n hr hg hgood e es X hX
    refine ⟨Y, hY, fun c => ?_⟩
    obtain ⟨B, -, -, -, -, -, -, hB⟩ := hYc c
    exact hB.unweighted (hO B)
  obtain ⟨Y, hY, hy⟩ := hL
  intro y hyrow
  obtain ⟨hG, hH, c, z, hz, hL, hR⟩ := hrows y hyrow
  refine ⟨hG, hH, fun L R => ?_⟩
  have hc : X.UnweightedAt c :=
    StandardDiagram.LocalData.unweighted_of_laurent_univ hW hX hY hg hr hy c
  have he := (hL L).value_eq.symm.trans (hc.trans (hR R).value_eq)
  simp only [one_mul] at he
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hz.ne') he

end Langlands.Endoscopy.LieTrace
