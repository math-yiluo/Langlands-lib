import Langlands.Stabilization.Local.WeightedPadic.ParabolicTransport

/-! # Standard operators on common fixed spaces -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v r

/-- Values on a regular set of a continued standard integral between two full
fixed spaces. The choice of quotient measure is local to this arrow. -/
def IsStandardFamily {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
    (P Q : SourceLevi X M) {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (e : Weighted.HeightImage M.α ≃+ Λ) (τ : TemperedOmega.{u} M)
    (N : OpenSubgroup (rationalPoints X.G)) (S : Set (RealTorus Λ))
    {H K : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (i : H →ₗ[ℂ] sections P e τ 0) (j : K →ₗ[ℂ] sections Q e τ 0)
    (A : RealTorus Λ → H →L[ℂ] K) : Prop :=
  FixedBlock P e τ N i ∧ FixedBlock Q e τ N j ∧
    ∃ (m : RadicalMeasure P Q) (J : IntertwinerFraction Λ H K),
      J.Continues P Q e τ m i j ∧ S ⊆ J.regular ∧ ∀ s ∈ S, A s = J.imaginary s

/-- Composition along a distance-additive triple, up to a constant change of Haar scale. -/
def StandardCompositionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage M.α ≃+ Λ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a) (τ : TemperedOmega.{u} M),
    FullLattice Λ → ∀ (N : OpenSubgroup (rationalPoints X.G)), N.toSubgroup ≤ C.baseChart.L.chart.K →
    ∀ (S : Set (RealTorus Λ)) (P Q T : ↥(parabolics R a)),
      (∀ β ∈ R, (β ∈ P.val ↔ β ∈ T.val) → (β ∈ P.val ↔ β ∈ Q.val)) →
    ∀ {H K W : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
      [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]
      [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
      (i : H →ₗ[ℂ] sections (C.chart P) e τ 0) (j : K →ₗ[ℂ] sections (C.chart Q) e τ 0)
      (k : W →ₗ[ℂ] sections (C.chart T) e τ 0) A B D,
      IsStandardFamily (C.chart P) (C.chart Q) e τ N S i j A →
      IsStandardFamily (C.chart Q) (C.chart T) e τ N S j k B →
      IsStandardFamily (C.chart P) (C.chart T) e τ N S i k D →
      ∃ c : ℂ, c ≠ 0 ∧ ∀ s ∈ S, (B s).comp (A s) = c • D s

/-- A return operator acts naturally on standard integrals at other twists. -/
def StandardReturnStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage M.α ≃+ Λ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a) (τ : TemperedOmega.{u} M),
    FullLattice Λ → ∀ (N : OpenSubgroup (rationalPoints X.G)), N.toSubgroup ≤ C.baseChart.L.chart.K →
    ∀ (S : Set (RealTorus Λ)) (P Q T : ↥(parabolics R a))
      {H K W : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
      [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]
      [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
      (i : H →ₗ[ℂ] sections (C.chart P) e τ 0) (j : K →ₗ[ℂ] sections (C.chart Q) e τ 0)
      (k : W →ₗ[ℂ] sections (C.chart T) e τ 0) A A' D D',
      IsStandardFamily (C.chart P) (C.chart Q) e τ N S i j A →
      IsStandardFamily (C.chart Q) (C.chart P) e τ N S j i A' →
      IsStandardFamily (C.chart P) (C.chart T) e τ N S i k D →
      IsStandardFamily (C.chart T) (C.chart P) e τ N S k i D' →
      ∀ s ∈ S, ∃ Z : W →L[ℂ] W, ∀ t ∈ S,
        (D t).comp ((A' s).comp (A s)) = Z.comp (D t) ∧
        (D' t).comp Z = ((A' s).comp (A s)).comp (D' t)

/-- Intertwining of the integrated twisted action on fixed spaces. -/
def StandardActionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage M.α ≃+ Λ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a) (τ : TemperedOmega.{u} M),
    FullLattice Λ → AdmissibleCharacter X →
    ∀ (N : OpenSubgroup (rationalPoints X.G)), N.toSubgroup ≤ C.baseChart.L.chart.K →
    ∀ (S : Set (RealTorus Λ)) (P Q : ↥(parabolics R a))
      {H K : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
      [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]
      (i : H →ₗ[ℂ] sections (C.chart P) e τ 0) (j : K →ₗ[ℂ] sections (C.chart Q) e τ 0) A,
      IsStandardFamily (C.chart P) (C.chart Q) e τ N S i j A →
      ∀ I U I' U', SameRestriction (C.chart P) e τ I → Induces (C.chart P) e τ I U →
        SameRestriction (C.chart Q) e τ I' → Induces (C.chart Q) e τ I' U' →
      ∀ s ∈ S, ∀ f (T : sections (C.chart P) e τ 0 →ₗ[ℂ] H)
        (T' : sections (C.chart Q) e τ 0 →ₗ[ℂ] K),
        (U.integrated X.D.dg s f).val = i.comp T → (U'.integrated X.D.dg s f).val = j.comp T' →
        (T'.comp j).comp (A s).toLinearMap = (A s).toLinearMap.comp (T.comp i)

/-- Reduction of the single-wall transport laws to standard operator identities. -/
def AdjacentTransportReductionStatement : Prop :=
  StandardCompositionStatement.{u,v,r} → StandardReturnStatement.{u,v,r} →
  StandardActionStatement.{u,v,r} → AdjacentTransportStatement.{u,v,r}

#check IsStandardFamily
#check StandardCompositionStatement
#check StandardReturnStatement
#check StandardActionStatement
#check AdjacentTransportReductionStatement

end Langlands.Stabilization.Local.WeightedPadic
