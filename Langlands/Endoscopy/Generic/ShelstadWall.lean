import Langlands.Endoscopy.Generic.ShelstadApplication
import Langlands.Endoscopy.Generic.Semisimple
import Langlands.Representation.RealReductive.IntegratedOperator
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Archimedean normalization by continuation to a product of rank-one factors -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Archimedean Langlands.RealReductive MeasureTheory
open scoped Manifold ContDiff Classical

universe u i s e g v y z j h m

/-- Coordinates after coherent continuation and descent. The linear map acts
on distributions and then evaluates the result on product tests. -/
structure WallModel (J : Type i) (V : Type v) [AddCommGroup V] [Module ℂ V] where
  rank : ℕ
  K : Fin rank → Type z
  [labels : ∀ b, Fintype (K b)]
  U : Fin rank → Type y
  [add : ∀ b, AddCommGroup (U b)]
  [mod : ∀ b, Module ℂ (U b)]
  trace : ∀ b, K b → U b →ₗ[ℂ] ℂ
  independent : ∀ b, LinearIndependent ℂ (trace b)
  base : ∀ b, K b
  descend : (V →ₗ[ℂ] ℂ) →ₗ[ℂ] ((∀ b, U b) → ℂ)
  mult : J → (∀ b, K b) → ℂ
  sign : ∀ b, K b → ℂ
  positive : ∀ b, sign b (base b) = 1

attribute [instance] WallModel.labels WallModel.add WallModel.mod

/-- A distinguished tensor constituent occurs once in the continuation of
`a` and is absent in the continuations of the other characters. -/
def WallModel.Continues {J V : Type*} [AddCommGroup V] [Module ℂ V] (D : WallModel J V)
    (T : J → V →ₗ[ℂ] ℂ) (a : J) : Prop :=
  (∀ j f, D.descend (T j) f = ∑ k, D.mult j k * ∏ b, D.trace b (k b) (f b)) ∧
  ∀ j, D.mult j D.base = if j = a then 1 else 0

/-- The rank-one transfer convention on the descended stable distribution. -/
def WallModel.Factors {J V : Type*} [AddCommGroup V] [Module ℂ V] (D : WallModel J V)
    (E : V →ₗ[ℂ] ℂ) : Prop :=
  ∀ f, D.descend E f = ∏ b, ∑ k,
    ((-Complex.I) * (-1) * (-Complex.I) * D.sign b k) * D.trace b k (f b)

/-- The spectral comparison at a wall gives the continuous conjecture for
Hilbert realizations of a packet with its component representations. -/
def ShelstadWallStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [TopologicalSpace F]
    {𝔤 : Type h} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    {M : Type m} [TopologicalSpace M] (I : ModelWithCorners ℝ 𝔤 M)
    {G : Type g} [Group G] [TopologicalSpace G] [ChartedSpace M G] [LieGroup I ∞ G]
    (w : WhittakerDatum F G)
    {W : Type u} [Group W] [TopologicalSpace W] {P : TemperedParameter .archimedean W}
    {J : Type i} [Fintype J] [Nonempty J] {S : Type s} [Group S] [Fintype S]
    {C : P.Components S} (d : PacketPairing.{u,i,s,e} C J) (R : J → HilbertRepresentation.{g,j} G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]
    (μ : Measure (⊤ : Subgroup G)) [μ.IsHaarMeasure]
    {V : Type v} [AddCommGroup V] [Module ℂ V] (test : V →ₗ[ℂ] (G → ℂ))
    (T : J → V →ₗ[ℂ] ℂ) (E : P.centralizer → V →ₗ[ℂ] ℂ)
    (D : P.centralizer → J → WallModel.{i,v,y,z} J V),
    P.L.Algebraic → (∀ f, ContMDiff I 𝓘(ℝ, ℂ) ∞ (test f) ∧ HasCompactSupport (test f)) →
    (∀ a f, HasTraceOn (R a).action ⊤ μ (test f) (T a f)) →
    (∀ x : P.centralizer, Module.End.IsSemisimple (Matrix.toLin' x.val.val) →
      E x = ∑ a, d.value a (C.proj x) • T a) →
    (∀ x : P.centralizer, Module.End.IsSemisimple (Matrix.toLin' x.val.val) →
      ∀ a, IsGeneric I (R a).action w.U w.χ →
        (D x a).Continues T a ∧ (D x a).Factors (E x)) →
    (∃ a, IsGeneric I (R a).action w.U w.χ) →
    ContinuousConjecture w (fun a => DerivativeSmoothVectors.representation I (R a).action) d

end Langlands.Endoscopy.Generic
