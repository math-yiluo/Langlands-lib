import Langlands.Endoscopy.Weighted.LocalTranslation
import Langlands.Endoscopy.Weighted.IntegralFrobeniusLift
import Langlands.Endoscopy.Weighted.HeightVolumes
import Langlands.Endoscopy.Weighted.ScalarGalois

/-! # Comparison of local weighted unit cosets under unramified extension -/

noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.LocalLieFamily
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard LocalGalois.Separable
open scoped RationalLie GeometricLie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 160000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
  (U : LocalLieFamily C e)

/-- A single finitely generated subgroup of the complex numbers for the
weighted units of every aligned extension of this family. -/
def weightModule : Submodule ℤ ℂ :=
  (LocalLevi.exists_fg_weightedUnit.{u,u,v,w} C e U.height).choose

theorem weightModule_fg : U.weightModule.FG :=
  (LocalLevi.exists_fg_weightedUnit.{u,u,v,w} C e U.height).choose_spec.1

variable {K : IntermediateField F (SeparableClosure F)} [FiniteDimensional F K] [IsGalois F K]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeExtension F K]
  {π' : UnramifiedQuotient K Γ} {C' : LocalLevi π' ρ S} {E : LeviExtension C.i C'.i}
  (A : TorusAlignment C C' E) (U' : LocalLieFamily C' e)
  (b : RegularParameter π ρ S) (b' : RegularParameter π' ρ S)
  (c : LeviClasses (U.y b)) (c' : LeviClasses (U'.y b'))
  (hs : U.Standard) (hs' : U'.Standard)

omit [FiniteDimensional F K] [IsGalois F K] [ValuativeExtension F K] in
include A in
theorem weight_mem (x) :
    ((U'.normalizedCosets b' c' hs').weight x : ℂ) ∈ U.weightModule := by
  have hp : C.CharactersPersist C' := fun χ => ⟨E.character χ, (A.restrict_character χ).symm⟩
  exact (LocalLevi.exists_fg_weightedUnit.{u,u,v,w} C e U.height).choose_spec.2
    C' U'.height hp (U'.orbit b') c' _

include A in
/-- An integral identification and rational conjugacy of representatives
give the normalized coset comparison at a degree respecting the class period. -/
theorem cosetComparison
    (d : (C.B.baseChangeValued K).Iso C'.B E.ambient)
    (hK : K ≤ inertiaFixedField F) (σ : K ≃ₐ[F] K) (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ)
    (hord : ∀ x : F, FML.ord K (algebraMap F K x) = FML.ord F x)
    (n : rationalPoints C'.M)
    (hp : (show RationalLie.Space C'.G from (U'.family.data b').point c') =
      rationalPoints.map C'.i n • E.lie ((U.family.data b).point c))
    {N : ℕ} (hN : Module.finrank F K = N)
    (hn : N ≡ 1 [MOD (U.stabilizerTorus b c).period]) :
    Nonempty ((U.normalizedCosets b c hs).Comparison (U'.normalizedCosets b' c' hs')
      N U.weightModule (U.stabilizerTorus b c).Parameters) := by
  let P := U.normalizedCosets b c hs
  let Q := U'.normalizedCosets b' c' hs'
  let r := rationalPoints.map C'.i n
  obtain ⟨L, L', hl⟩ := (U.stabilizerTorus b c).lattices E U' b' c' hs hs' n hp hord
    RationalLie.ord_conjugate (hN.symm ▸ hn)
  let f := FiniteIntegralCosets.frobeniusLift d r L L' hl C.smooth C.special.connectedSpace
    hK σ hσ hN
  refine ⟨L, L', f, ?_, ?_, U.weight_mem A U' b' c' hs'⟩
  · apply FiniteIntegralCosets.invariant d r Q.weight σ
    intro g
    exact (Q.weight_mk _).trans ((A.weightedUnit_galois U U' d b b' c c' n hp σ g).trans
      (Q.weight_mk _).symm)
  · intro x
    induction x using QuotientGroup.induction_on with | _ g =>
    exact (P.weight_mk g).trans ((A.weightedUnit_conjugate U U' b b' c c' n hord d hp g).symm.trans
      (Q.weight_mk (r * E.point g)).symm)

end Langlands.Endoscopy.Weighted.LocalLieFamily
