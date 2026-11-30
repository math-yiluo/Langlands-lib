import Langlands.Automorphic.GroupSchemeCanonicalFixedProfileCuspidalFinitenessStatement
import Langlands.Global.AdelicL2FiniteSumStatement
import Langlands.Global.AdelicL2FiniteVectorDensity
import Langlands.Global.AdelicIwasawaStatement
import Langlands.Representation.Archimedean.SmoothDerivative
import Langlands.Representation.Unitary.DiscretePart

/-! # Algebraic and Hilbert multiplicities of cuspidal representations -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Archimedean

universe uE u𝔤 uH uG

section BoundedSubspace

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The bounded linear maps `T` from a subspace `V` of `E` to `E` with values in a subspace
`S` that intertwine every operator `O` of the set `𝒪`, in pair form: `T x' = O (T x)`
whenever `x, x' ∈ V` and `x' = O x`. -/
def subspaceBoundedIntertwiners (𝒪 : Set (E →L[ℂ] E)) (V S : Submodule ℂ E) :
    Submodule ℂ (↥V →L[ℂ] E) where
  carrier := {T | (∀ x, T x ∈ S) ∧
    ∀ O ∈ 𝒪, ∀ x x' : V, (x' : E) = O x → T x' = O (T x)}
  zero_mem' := ⟨fun _ => S.zero_mem, fun O _ _ _ _ => by simp⟩
  add_mem' {T T'} hT hT' :=
    ⟨fun x => S.add_mem (hT.1 x) (hT'.1 x), fun O hO x x' hx => by
      simp [hT.2 O hO x x' hx, hT'.2 O hO x x' hx]⟩
  smul_mem' c T hT :=
    ⟨fun x => S.smul_mem c (hT.1 x), fun O hO x x' hx => by
      simp [hT.2 O hO x x' hx]⟩

end BoundedSubspace

section SmoothSubspace

variable {𝔤 : Type u𝔤} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
  {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ 𝔤 H)
  {G : Type uG} [Group G] [TopologicalSpace G] [ChartedSpace H G]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (π : G →* (E →L[ℂ] E))

/-- The linear maps `T` from a subspace `A` of `E` to `E` with values in the smooth vectors
of a subspace `B` that intertwine every operator `O` of the set `𝒪` and every orbit
derivative `lieDerivative I π X`, in pair form: `T x' = O (T x)` whenever `x, x' ∈ A` and
`x' = O x`, and `T x' = lieDerivative I π X (T x)` whenever `x' = lieDerivative I π X x`. -/
def subspaceSmoothIntertwiners (𝒪 : Set (E →L[ℂ] E)) (A B : Submodule ℂ E) :
    Submodule ℂ (↥A →ₗ[ℂ] E) where
  carrier := {T | (∀ x, T x ∈ B ⊓ smoothVectors I π) ∧
    (∀ O ∈ 𝒪, ∀ x x' : A, (x' : E) = O x → T x' = O (T x)) ∧
    ∀ (X : 𝔤) (x x' : A), (x' : E) = lieDerivative I π X x →
      T x' = lieDerivative I π X (T x)}
  zero_mem' := by
    refine ⟨fun _ => (B ⊓ smoothVectors I π).zero_mem, fun O _ _ _ _ => by simp,
      fun X _ _ _ => ?_⟩
    have h0 : IsSmoothVector I π (0 : E) := (smoothVectors I π).zero_mem
    have h := lieDerivative_smul I π X (0 : ℂ) h0
    simp only [zero_smul] at h
    simpa using h.symm
  add_mem' {T T'} hT hT' := by
    refine ⟨fun x => (B ⊓ smoothVectors I π).add_mem (hT.1 x) (hT'.1 x),
      fun O hO x x' hx => ?_, fun X x x' hx => ?_⟩
    · simp [hT.2.1 O hO x x' hx, hT'.2.1 O hO x x' hx]
    · rw [LinearMap.add_apply, LinearMap.add_apply, hT.2.2 X x x' hx, hT'.2.2 X x x' hx,
        lieDerivative_add I π X (hT.1 x).2 (hT'.1 x).2]
  smul_mem' c T hT := by
    refine ⟨fun x => (B ⊓ smoothVectors I π).smul_mem c (hT.1 x),
      fun O hO x x' hx => ?_, fun X x x' hx => ?_⟩
    · simp [hT.2.1 O hO x x' hx]
    · rw [LinearMap.smul_apply, LinearMap.smul_apply, hT.2.2 X x x' hx,
        lieDerivative_smul I π X c (hT.1 x).2]

end SmoothSubspace

end Langlands.Archimedean

namespace Langlands.Global

open Langlands.Archimedean Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
  AdelicGroupPoints InfiniteAdelicGroupPoints RestrictionSplitCentre

/-- Let `V` be an irreducible closed invariant subspace of the cuspidal part `S` of `L²([G])`.
The space of `(𝔤, K_∞) × G(𝔸_f)`-module maps from the finite vectors of `V` to the smooth
finite vectors of `S` is finite-dimensional, and its dimension equals the dimension of the
space of bounded `G(𝔸_F)`-intertwiners from `V` to `S`; restriction to the finite vectors
is a linear isomorphism from the second space onto the first. -/
def AdelicL2CuspidalMultiplicityComparisonStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    (hPD : ParabolicDynamicStatement.{0}) (hG : IsConnectedReductive G)
    (K : Subgroup (AdelicGroupPoints F G)), IsMaximalCompactSubgroup F G K →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N)), 0 < N → IsClosedSubgroup rho →
    ∀ (hsmooth : SmoothOfRelativeDimension d G.X.hom),
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    let E := Lp ℂ 2 (canonicalMeasure F G)
    let R := canonicalL2BoundedRightAction hG
    let π := R.comp (ofInfinite F G).toMonoidHom
    let Kinf := K.comap (ofInfinite F G).toMonoidHom
    let I := 𝓘(ℝ, smoothModel F d)
    let S := canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG
    let Fn := canonicalL2FiniteSubmodule hG K
    let 𝒦 : Set (E →L[ℂ] E) := {O | (∃ k : Kinf, O = R (ofInfinite F G k.val)) ∨
      ∃ l : FiniteAdelicGroupPoints F G, O = R (ofFinite F G l)}
    ∀ (V : Submodule ℂ E),
      Langlands.Analysis.IsIrreducibleSubrepresentation
        (canonicalL2RightAction F G centralSplitTorusCharacter hG) V →
      V ≤ S →
      let HomAlg := subspaceSmoothIntertwiners I π 𝒦 (V ⊓ Fn) (S ⊓ Fn)
      let HomL2 := subspaceBoundedIntertwiners (Set.range R) V S
      FiniteDimensional ℂ HomAlg ∧
        Module.finrank ℂ HomAlg = Module.finrank ℂ HomL2 ∧
        ∃ e : HomL2 ≃ₗ[ℂ] HomAlg, ∀ (T : HomL2) (x : ↥(V ⊓ Fn)),
          (e T : ↥(V ⊓ Fn) →ₗ[ℂ] E) x =
            (T : ↥V →L[ℂ] E) (Submodule.inclusion inf_le_left x)

end Langlands.Global
