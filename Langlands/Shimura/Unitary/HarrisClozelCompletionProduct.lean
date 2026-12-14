import Langlands.Shimura.Unitary.HarrisClozelCompletionSections
import Langlands.Shimura.Satake.CartanSatake

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open NumberField Langlands.Global Langlands.GroupScheme
open Langlands.Global.AdelicFunctoriality Langlands.BaseChange Langlands.Correspondence
open Langlands.Unramified
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Shimura.UnitaryFundamentalLemma
open KottwitzUnramified KottwitzLocal SatakeAlgebra LevelHecke CentralSimpleUnitaryData

variable {K : Type} [Field K] [NumberField K] {r p : ℕ} [Fact p.Prime]
local notation "P" => rationalPrimePlace p
local notation "W" => FinitePlacesAbove K P
local notation "I" => Fin (r + 1)
local notation "L" => LinearPoints K (r + 1) p
local notation "J" => linearLevel K (r + 1) p
local notation "F[" w "]" => CompletionPadic.padicField (K := K) (w : W).1
local notation "Q" => L ⧸ J
local notation "e" => completionCosets K r p

theorem completionCosets_smul (g : L) (q : Q) (w : W) :
    e (g • q) w = completionProjection w g • e q w := by
  induction q using QuotientGroup.induction_on with
  | H h =>
    change (completionProjection w (g * h) : CompletionCoset w r) =
      (completionProjection w g * completionProjection w h : GeneralLinear (r + 1) F[w].Carrier)
    rw [map_mul]

variable (φ : ∀ w : FinitePlacesAbove K (rationalPrimePlace p),
  LevelHeckeAlgebra ℚ (sphericalSubgroup (CompletionPadic.padicField (K := K) w.1) r))

/-- The linear test obtained by multiplying the spherical tests at all completions. -/
def completionProduct : LevelHeckeAlgebra ℚ J :=
  ⟨Finsupp.onFinset ((Fintype.piFinset fun w : W => (heckeFun (φ w)).support).map (e).symm.toEmbedding)
    (fun q : Q => ∏ w : W, heckeFun (φ w) (e q w)) (by
      intro q hq
      refine Finset.mem_map.mpr ⟨e q, Fintype.mem_piFinset.mpr fun w => ?_, (e).symm_apply_apply q⟩
      exact Finsupp.mem_support_iff.mpr (Finset.prod_ne_zero_iff.mp hq w (Finset.mem_univ _))),
    (Representation.mem_invariants _ _).mpr fun k => by
      ext q
      obtain ⟨x, rfl⟩ : ∃ x, q = (k : L) • x := ⟨(k : L)⁻¹ • q, (smul_inv_smul _ _).symm⟩
      change (Finsupp.mapDomain (fun x : Q => (k : L) • x) _) ((k : L) • x) = _
      rw [Finsupp.mapDomain_apply_of_injective (MulAction.injective (k : L)),
        Finsupp.onFinset_apply, Finsupp.onFinset_apply]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [completionCosets_smul, heckeFun_smul _ ((mem_linearLevel_iff_completion _).mp k.2 w)]⟩

theorem completionProduct_apply (q : Q) :
    heckeFun (completionProduct φ) q = ∏ w : W, heckeFun (φ w) (e q w) := rfl

/-- Summation against a tensor of functions splits into the product of the local sums. -/
theorem completionProduct_sum (f : ∀ w : W, CompletionCoset w r → ℂ) :
    (heckeFun (completionProduct φ)).sum (fun q x => (x : ℂ) * ∏ w : W, f w (e q w)) =
      ∏ w : W, (heckeFun (φ w)).sum (fun t x => (x : ℂ) * f w t) := by
  simp only [Finsupp.sum]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_bij (fun q _ => e q) ?_ (fun _ _ _ _ h => (e).injective h) ?_ ?_
  · intro q hq
    simpa only [Finsupp.mem_support_iff, completionProduct_apply, Finset.prod_ne_zero_iff,
      Finset.mem_univ, forall_const, Fintype.mem_piFinset] using hq
  · intro t ht
    refine ⟨(e).symm t, ?_, (e).apply_symm_apply t⟩
    simpa only [Finsupp.mem_support_iff, completionProduct_apply, Finset.prod_ne_zero_iff,
      Finset.mem_univ, forall_const, Fintype.mem_piFinset, Equiv.apply_symm_apply] using ht
  · intro q _
    rw [completionProduct_apply, Rat.cast_prod, Finset.prod_mul_distrib]

variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  {A : Type} [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {D : CentralSimpleUnitaryData E K A (r + 1)}
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) (r + 1))

/-- The action of the transferred product on fixed vectors of a spherical subquotient. -/
theorem completionProduct_act (B : UnitarySphericalBaseChange c)
    (ξ : unitaryTorus c →* ℂˣ) (hξ : IsUnitaryUnramifiedCharacter c ξ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {τ : Representation ℂ (UnitaryPoints p D) V}
    (hτ : KottwitzUnramified.IsSubquotientOf (unitaryPrincipalSeries c ξ).representation τ)
    (v : fixedVectors τ (unitaryLevel c)) (hunr : IsUnramifiedAt P K) :
    (changeCoefficientRing (unitaryLevel c) (algebraMap ℚ ℂ) (B.hom (completionProduct φ))) • v =
      (∏ w : W, (heckeFun (φ w)).sum fun q x => (x : ℂ) * sphericalPrincipalSeriesSection F[w]
        (unitaryPositionValue c (complexSqrtPrime P) ξ w) q.out) • v := by
  rw [unitaryBaseChange_act c B ξ hξ hτ _ v hunr]
  have hs := completionProduct_sum φ (fun w q => sphericalPrincipalSeriesSection F[w]
    (unitaryPositionValue c (complexSqrtPrime P) ξ w) q.out)
  refine congrArg (fun a : ℂ => a • v) (Eq.trans ?_ hs)
  apply Finsupp.sum_congr
  intro q _
  rw [unitaryNormCharacter_sectionWeights]
  refine congrArg (fun a : ℂ => (heckeFun (completionProduct φ) q : ℂ) * a) (Finset.prod_congr rfl fun w _ => ?_)
  exact (completion_section_eq_weight w _ q).symm

end Langlands.Shimura.UnitaryFundamentalLemma
