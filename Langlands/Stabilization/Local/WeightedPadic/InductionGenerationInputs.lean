import Langlands.Stabilization.Local.WeightedPadic.InductionGeneration
import Langlands.GroupScheme.Lie.DimensionInduction

/-! # Induction from irreducible tempered pairs and the change of parameters -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.Generation
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis HarishChandraSchwartz
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}

/-- A measured rational parabolic with coordinates for the imaginary twists of its Levi. -/
structure Chart (X : SourceSpace F) where
  N : SourceSpace F
  character : AdmissibleCharacter N
  Q : SourceLevi X N
  space : Type
  [add : AddCommGroup space]
  [moduleReal : Module ℝ space]
  lattice : AddSubgroup space
  full : FullLattice lattice
  d : Weighted.HeightImage N.α ≃+ lattice

attribute [instance] Chart.add Chart.moduleReal

/-- The ordinary inducing representation is irreducible. There is no irreducibility
condition on the induced representations. -/
structure Series (C : Chart X) where
  τ : TemperedOmega.{u} C.N
  irr : τ.π.IsIrreducible
  action : InducedAction C.lattice (rationalPoints X.G) (sections C.Q C.d τ 0)
  induces : ∃ R, SameRestriction C.Q C.d τ R ∧ Induces C.Q C.d τ R action

/-- Equivalence with the induction at zero, allowing a scalar on the twisted operator. -/
def FromSeries (τ : TemperedOmega.{u} X) {C : Chart X} (S : Series.{u} C) : Prop :=
  ∃ (e : τ.π.representation.Equiv (S.action.ρ 0)) (c : ℂˣ),
    ∀ v, e (τ.A v) = (c : ℂ) • S.action.origin 0 (e v)

/-- No presentation as an irreducible induction from smaller Lie dimension. -/
def Primitive (τ : TemperedOmega.{u} X) : Prop :=
  τ.π.IsIrreducible ∧ ¬ ∃ (C : Chart X) (S : Series.{u} C),
    Lie.dimension C.N.G < Lie.dimension X.G ∧ FromSeries τ S

/-- One twist class of pairs, allowing changes of scalar on the origin operator. -/
def twistClass {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (d : Weighted.HeightImage M.α ≃+ Λ) (σ : TemperedOmega.{u} M) : Set (TemperedOmega.{u} M) :=
  {τ | ∃ (t : RealTorus Λ) (e : τ.π ≃ₗ[ℂ] σ.π) (c : ℂˣ),
    (∀ g v, e (τ.π.representation g v) = phase (d ((Weighted.twistedHeight M.α).height g)) t •
      σ.π.representation g (e v)) ∧ ∀ v, e (τ.A v) = (c : ℂ) • σ.A (e v)}

/-- Visibility at a compact open level. -/
def Visible (H : CompactOpenSubgroup (rationalPoints M.G)) (τ : TemperedOmega.{u} M) : Prop :=
  ∃ v : τ.π, v ≠ 0 ∧ ∀ h : H.toSubgroup, τ.π.representation h.val v = v

/-- A translated pullback multiplied by a constant and a single phase. -/
def Pullback {E B : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup B] [Module ℝ B]
    {Λ : AddSubgroup E} {Γ : AddSubgroup B} {V : Type} [AddCommGroup V] [Module ℂ V]
    (g : RealTorus Γ → V) (f : RealTorus Λ → V) : Prop :=
  ∃ (c : ℂ) (t : RealTorus Λ) (p : Λ →+ Γ) (r : RealTorus Γ →+ RealTorus Λ) (y : Γ),
    DualProjection p r ∧ ∀ ν, g ν = c • phase y ν • f (t + r ν)

/-- Finiteness modulo imaginary twists for primitive pairs meeting a level. -/
def PrimitiveFiniteness : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F),
    AdmissibleCharacter M → ∀ {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
      (d : Weighted.HeightImage M.α ≃+ Λ), FullLattice Λ →
      ∀ H : CompactOpenSubgroup (rationalPoints M.G),
        (twistClass d '' {τ : TemperedOmega.{u} M | Primitive τ ∧ Visible H τ}).Finite

/-- A finite set of parabolic charts after conjugation and changes of coordinates. -/
def FiniteCharts : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X : SourceSpace F),
    AdmissibleCharacter X → ∃ (n : ℕ) (D : Fin n → Chart X),
      (∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ X.G),
        IsMaximalSplitTorus i ∧ ∀ j, ∃ f : T.toGrp ⟶ (D j).N.G,
          f ≫ (D j).Q.L.levi ≫ (D j).Q.L.incl = i) ∧
      ∀ (C : Chart X) (S : Series.{u} C), ∃ j, ∃ (R : Series.{u} (D j)),
        Lie.dimension (D j).N.G = Lie.dimension C.N.G ∧
        Pullback (inducingTrace (M := X) S.action) (inducingTrace (M := X) R.action)

/-- Replace an inducing pair by a presentation of it as an induction. -/
def InStages : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F},
    AdmissibleCharacter X → ∀ {C : Chart X} (S : Series.{u} C)
      {D : Chart C.N} (R : Series.{u} D), FromSeries S.τ R →
      ∃ (E : Chart X) (P : Series.{u} E), Lie.dimension E.N.G = Lie.dimension D.N.G ∧
        Pullback (inducingTrace (M := X) S.action) (inducingTrace (M := X) P.action)

/-- Realize the trace at each parameter with the underlying induced action. -/
def TemperedInduction : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F},
    AdmissibleCharacter X → ∀ {C : Chart X} (S : Series.{u} C) (ν : RealTorus C.lattice),
      ∃ τ : TemperedOmega.{u} X, τ.trace = inducingTrace (M := X) S.action ν ∧
        Nonempty (τ.π.representation.Equiv (S.action.ρ ν))

/-- Induction from the full group at the original parameter. -/
def IdentityInduction : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F},
    AdmissibleCharacter X → ∀ τ : TemperedOmega.{u} X, τ.π.IsIrreducible →
      ∃ (C : Chart X) (S : Series.{u} C), τ.trace = inducingTrace (M := X) S.action 0

/-- Decompose a finite-length twisted trace into irreducible twisted traces. -/
def IrreducibleSpan : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F},
    AdmissibleCharacter X → ∀ τ : TemperedOmega.{u} X,
      τ.trace ∈ Submodule.span ℂ {x | ∃ σ : TemperedOmega.{u} X, σ.π.IsIrreducible ∧ x = σ.trace}

/-- Reduction of simultaneous trace generation to chart, orbit and representation results. -/
def Reduction : Prop :=
  PrimitiveFiniteness.{u} → FiniteCharts.{u} → InStages.{u} → TemperedInduction.{u} →
    IdentityInduction.{u} → IrreducibleSpan.{u} → InductionGenerationStatement.{u}

#check PrimitiveFiniteness
#check FiniteCharts
#check InStages
#check TemperedInduction
#check IdentityInduction
#check IrreducibleSpan
#check Reduction

end Langlands.Stabilization.Local.WeightedPadic.Generation
