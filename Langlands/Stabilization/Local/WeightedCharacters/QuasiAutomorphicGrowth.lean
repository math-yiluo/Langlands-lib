import Langlands.Stabilization.Local.WeightedCharacters.GlobalCharacter

/-! # The endoscopic induction for scalar estimates in X.4.1 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.Data Endoscopy.Parameter TraceFormula.TwistedDiscrete.GlobalWeightedCharacter
open MeasureTheory

universe u v w t r b

/-- Tempered growth on the scalar imaginary axis before rescaling by the root. -/
def OppositeWeights.Bounded {ι : Type} {N : ι → ℕ} (D : OppositeWeights ι N) : Prop :=
  ∃ n, WeightedL1 volume (fun x : ℝ => D.regularPair (x * Complex.I)) n

variable {F : Type} [Field F] [NumberField F] {W : Type u} [Group W]
    {V : Finset (Langlands.Global.FinitePlace F)} {Fr : Outside V → W}
    {R : TwistedMatrixLGroup W}

/-- Existence of the two continuations and the scalar estimate for one adjoint test. -/
def AdjointTest.HasBound (A : AdjointTest R) (x : FrobeniusFamily Fr R) : Prop :=
  ∃ (h : ∀ v, ∀ X ∈ A.space, matrixAd (x.matrix v) X ∈ A.space)
    (D : OppositeWeights (Outside V) (fun v => Ideal.absNorm v.val.asIdeal)),
    D.p = adjointEuler A.space x.matrix h ∧ D.Bounded

variable [TopologicalSpace W] {J : Type r} (S : SphericalSystem.{u,v,w,t,r} Fr J)

/-- The automorphic input is restricted to the specified collection of weights. -/
def SphericalSystem.AutomorphicBounds (T : ∀ i, Set (AdjointTest (S.model i).R)) : Prop :=
  ∀ i x, (S.model i).Occurs x → ∀ A ∈ T i, A.HasBound x

/-- A weight block made up of adjoint tests in the given collection. -/
def GlobalParameter.SupportedBy (C : GlobalParameter.{u,v,w,t,r})
    (T : ∀ i, Set (AdjointTest (C.S.model i).R))
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Type b} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {axis : E →ₗ[ℝ] U} {A : Submodule ℝ E} : WeightBlock C.N axis A → Prop
  | .base _ | .absent _ => True
  | .line D _ _ _ _ _ => ∀ j, ∃ B ∈ T C.i,
      ∃ h : ∀ a, ∀ X ∈ B.space, matrixAd (C.c.matrix a) X ∈ B.space,
        (D j).p = adjointEuler B.space C.c.matrix h

/-- MW X.4.1, pp. 1182–1183. The symmetric derivative is additive under
Euler factorization, including at removable singularities on the axis.
Bounds on the automorphic spectrum propagate through endoscopic transfers. -/
def QuasiAutomorphicGrowthStatement : Prop :=
  (∀ {ι : Type} {N : ι → ℕ}, (∀ a, 1 < N a) →
    ∀ {I : Type} [Fintype I] (D : OppositeWeights ι N) (B : I → OppositeWeights ι N),
    (∀ a, D.p a = ∏ i, (B i).p a) →
    (∀ z : ℂ, z.re = 0 → D.regularPair z = ∑ i, (B i).regularPair z) ∧
    ((∀ i, (B i).Bounded) → D.Bounded)) ∧
  (∀ {F : Type} [Field F] [NumberField F] {W : Type u} [Group W] [TopologicalSpace W]
      {V : Finset (Langlands.Global.FinitePlace F)} {Fr : Outside V → W} {J : Type r}
      (S : SphericalSystem.{u,v,w,t,r} Fr J) (T : ∀ i, Set (AdjointTest (S.model i).R)),
    S.Compatible T → S.AutomorphicBounds T →
    ∀ i x, QuasiAutomorphic S i x → ∀ A ∈ T i, A.HasBound x) ∧
  ∀ (C : GlobalParameter.{u,v,w,t,r}) (T : ∀ i, Set (AdjointTest (C.S.model i).R)),
    C.S.Compatible T → C.S.AutomorphicBounds T →
    ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {U : Type b} [NormedAddCommGroup U] [NormedSpace ℂ U]
      {axis : E →ₗ[ℝ] U} {A : Submodule ℝ E} (B : WeightBlock C.N axis A),
    C.SupportedBy T B → C.Adjoint B ∧ B.ScalarBounds

end Langlands.Stabilization.Local.WeightedCharacters
