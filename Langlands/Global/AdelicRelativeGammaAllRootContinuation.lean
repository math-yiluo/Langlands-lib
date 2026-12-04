import Langlands.Analysis.Meromorphic.RootFactorizedExpansion
import Langlands.Global.AdelicRelativeGammaAllRootTerm
import Langlands.Global.AdelicTranslatedOrthantMeromorphy

/-! # The all-root coefficient as a continued split integral -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Finset
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.GroupScheme.ArthurRelative

open RealTorusSpace Langlands.Analysis Langlands.Analysis.ConeIntegral
  Langlands.Analysis.Meromorphic
open Langlands.Global (polynomialFunctions)

variable {k : Type} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice T}
  (D : RelativeRootReflectionData i) (hν : IsGenericCocharacter i ν)
  {J K : Finset (characterLattice T)} (hJK : J ⊆ K)
  (hK : (K : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν)

local notation "Roots" => characterLattice T
local notation "Edges" => (K \ J : Finset Roots)
local notation "X" => (Edges → ℝ)
local notation "SpecParam" => (V T →ₗ[ℝ] ℂ)
local notation "v" => splitCoordinateVector hG hi ν D J K hK
local notation "hb" => mixed_bijective hG hi D hν hJK hK
local notation "e" => coneEquiv hb Finset.univ
local notation "pr[" I "]" => levelProjection hG hi ν D (I : Set Roots)

private def spectralEvaluation (u : V T) : SpecParam →ₗ[ℂ] ℂ where
  toFun := fun ω => ω u
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

set_option maxHeartbeats 1300000 in
/-- The value at zero of the continued all-root cone integral extracts the
all-root term of the relative `Γ'` integral, leaving only proper exponents. -/
def RelativeGammaAllRootContinuationStatement : Prop :=
  ∀ (lam : SpecParam), (∀ α, lam (v (e (bvec α))) ≠ 0) →
  ∀ (Z : V T) {d : ℕ} (p : X → ℂ), p ∈ polynomialFunctions X d →
  ∃ (C : SpecParam → ℂ) (U : Set SpecParam),
    IsMeromorphicInCoordinatesOn C U ∧ 0 ∈ U ∧
    (∀ ω : SpecParam, (∀ α, 0 < ((lam + ω) (v (e (bvec α)))).re) →
      Integrable (fun x => Complex.exp ((lam + ω) (v x)) * p x *
        (tau hG hi ν D (J : Set Roots) (K : Set Roots) (v x + Z) : ℂ)) ∧
      (∫ x, Complex.exp ((lam + ω) (v x)) * p x *
        (tau hG hi ν D (J : Set Roots) (K : Set Roots) (v x + Z) : ℂ)) = C ω) ∧
    IsPolyExpWithin
      {L | ∃ S : Finset Edges, S ≠ Finset.univ ∧
        L = lam.comp ((pr[(J ∪ S.image Subtype.val : Finset Roots)]).comp (LinearMap.id - pr[K]))}
      ((2 ^ Fintype.card Edges - 1) * (d + 1))
      (fun Y => (∫ x, Complex.exp (lam (v x)) * p x *
        (gammaPrime hG hi ν D J K (v x + Z) Y : ℂ)) - C 0)

set_option maxHeartbeats 2000000 in
include hν in
theorem relativeGammaAllRootContinuation :
    RelativeGammaAllRootContinuationStatement hG hi D hν hJK hK := by
  intro lam hlam Z d p hp
  obtain ⟨s, P, _, _, hcone, hproper⟩ :=
    relativeGammaAllRootTerm hG hi D hν hJK hK lam hlam Z hp
  have : Module.Finite ℝ (V T) := hi.isSplitSubtorus.1.finite_realCocharacterSpace
  have : FiniteDimensional ℂ SpecParam := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  let a (α : Edges) := spectralEvaluation (v (e (bvec α)))
  let b (α : Edges) := lam (v (e (bvec α)))
  let a₀ := -spectralEvaluation (v s)
  let b₀ := -lam (v s)
  let U : Set SpecParam := {ω | ∀ α, b α + a α ω ≠ 0}
  let C (ω : SpecParam) :=
    Complex.exp (b₀ + a₀ ω) * Langlands.Global.negativeOrthantRegularizedIntegral
      (fun α => b α + a α ω) P * (changeConst volume e : ℂ)
  have hm := Langlands.Global.translatedOrthantMeromorphy SpecParam Edges a b hlam a₀ b₀ P
  have hC : IsMeromorphicInCoordinatesOn C U :=
    hm.1.mul_const' hm.1.isOpenDenseInCoordinates _
  have hvalue (ω : SpecParam) :
      Complex.exp (-(lam + ω) (v s)) * allRootConeValue hb volume ((lam + ω).comp v) P =
        C ω := by
    simp only [C, b₀, a₀, b, a, allRootConeValue, LinearMap.add_apply,
      LinearMap.neg_apply, LinearMap.comp_apply, spectralEvaluation, LinearMap.coe_mk,
      AddHom.coe_mk, neg_add_rev]
    rw [add_comm (-ω (v s))]
    ring
  refine ⟨C, U, hC, hm.2, fun ω hω =>
    ⟨(hcone (lam + ω) hω).1, (hcone (lam + ω) hω).2.trans (hvalue ω)⟩, ?_⟩
  rw [← hvalue 0]
  simpa only [add_zero] using hproper

end Langlands.GroupScheme.ArthurRelative
