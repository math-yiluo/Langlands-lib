import Langlands.Shimura.Unitary.HarrisClozelTransferInversion
import Langlands.Shimura.Unitary.HarrisClozelCompletionProduct

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open NumberField Langlands.Global Langlands.GroupScheme
open Langlands.Global.AdelicFunctoriality Langlands.BaseChange Langlands.Correspondence
open Langlands.Unramified
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Shimura.HarrisClozel
open KottwitzLocal KottwitzUnramified UnitaryFundamentalLemma LevelHecke SatakeAlgebra

section
variable {G : Type*} [Group G] {H : Subgroup G}

private theorem hecke_one (H : Subgroup G) (x : G) :
    heckeFun (1 : LevelHeckeAlgebra ℚ H) (x : G ⧸ H) = if x ∈ H then 1 else 0 := by
  change (Finsupp.single ((1 : G) : G ⧸ H) (1 : ℚ)) (x : G ⧸ H) = _
  rw [Finsupp.single_apply]
  exact if_congr (by rw [QuotientGroup.eq, inv_one, one_mul]) rfl rfl

private theorem hecke_mul (a b : LevelHeckeAlgebra ℚ H) (q : G ⧸ H) :
    heckeFun (a * b) q = (heckeFun a).sum fun t x => x * heckeFun b (t.out⁻¹ • q) :=
  heckeMul_apply H H H a b q

private theorem hecke_out (b : LevelHeckeAlgebra ℚ H) (g : G) (q : G ⧸ H) :
    heckeFun b ((g : G ⧸ H).out⁻¹ • q) = heckeFun b (g⁻¹ • q) := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul H g
  rw [hk, mul_inv_rev, mul_smul, heckeFun_smul b (H.inv_mem k.2)]
end

variable {K : Type} [Field K] [NumberField K] {r p : ℕ} [Fact p.Prime]
local notation "P" => rationalPrimePlace p
local notation "W" => FinitePlacesAbove K P
local notation "L" => LinearPoints K (r + 1) p
local notation "J" => linearLevel K (r + 1) p
local notation "F[" w "]" => CompletionPadic.padicField (K := K) (w : W).1
local notation "Q" => L ⧸ J
local notation "e" => completionCosets K r p

/-- A tuple of rational spherical tests at the completions above a prime. -/
abbrev CompletionTests (K : Type) [Field K] [NumberField K] (r p : ℕ) [Fact p.Prime] :=
  ∀ w : FinitePlacesAbove K (rationalPrimePlace p),
    LevelHeckeAlgebra ℚ (sphericalSubgroup (CompletionPadic.padicField (K := K) w.1) r)

variable (K r p) in
theorem completionProduct_one : completionProduct (1 : CompletionTests K r p) = 1 := by
  apply Subtype.ext
  apply Finsupp.ext
  intro q
  induction q using QuotientGroup.induction_on with
  | H g =>
    change (∏ w : W, heckeFun (1 : LevelHeckeAlgebra ℚ (sphericalSubgroup F[w] r))
      (completionProjection w g : CompletionCoset w r)) = heckeFun (1 : LevelHeckeAlgebra ℚ J) _
    simp only [hecke_one, Fintype.prod_boole]
    exact if_congr (mem_linearLevel_iff_completion g).symm rfl rfl

variable (φ ψ : CompletionTests K r p)

theorem completionProduct_mul :
    completionProduct (φ * ψ) = completionProduct φ * completionProduct ψ := by
  apply Subtype.ext
  apply Finsupp.ext
  intro z
  change (∏ w : W, heckeFun (φ w * ψ w) (e z w)) =
    heckeFun (completionProduct φ * completionProduct ψ) z
  simp only [hecke_mul, Finsupp.sum]
  rw [Finset.prod_univ_sum]
  symm
  refine Finset.sum_bij (fun q _ => e q) ?_ (fun _ _ _ _ h => (e).injective h) ?_ ?_
  · intro q hq
    simpa only [Finsupp.mem_support_iff, completionProduct_apply, Finset.prod_ne_zero_iff,
      Finset.mem_univ, forall_const, Fintype.mem_piFinset] using hq
  · intro t ht
    refine ⟨(e).symm t, ?_, (e).apply_symm_apply t⟩
    simpa only [Finsupp.mem_support_iff, completionProduct_apply, Finset.prod_ne_zero_iff,
      Finset.mem_univ, forall_const, Fintype.mem_piFinset, Equiv.apply_symm_apply] using ht
  · intro q _
    rw [completionProduct_apply, completionProduct_apply, Finset.prod_mul_distrib]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun w _ => ?_)
    induction q using QuotientGroup.induction_on with
    | H g =>
      rw [completionCosets_smul, map_inv]
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul J g
      rw [hk, map_mul, mul_inv_rev, mul_smul,
        heckeFun_smul _ ((sphericalSubgroup F[w] r).inv_mem
          ((mem_linearLevel_iff_completion _).mp k.2 w))]
      exact (hecke_out (ψ w) (completionProjection w g) (e z w)).symm

/-- Multiplication of tuples is componentwise convolution. -/
def completionProductHom (K : Type) [Field K] [NumberField K] (r p : ℕ) [Fact p.Prime] :
    CompletionTests K r p →* LevelHeckeAlgebra ℚ (linearLevel K (r + 1) p) where
  toFun := completionProduct
  map_one' := completionProduct_one K r p
  map_mul' := completionProduct_mul

section
variable {l : ℕ} [Fact l.Prime] (F : PadicField l)
local instance : TopologicalSpace (GeneralLinear (r + 1) F.Carrier) :=
  F.canonicalGeneralLinearTopology (r + 1)
local instance : IsTopologicalGroup (GeneralLinear (r + 1) F.Carrier) :=
  F.canonicalGeneralLinearTopologicalGroup (r + 1)

/-- Invert a rational spherical function on the local general linear group. -/
def invertSpherical (a : LevelHeckeAlgebra ℚ (sphericalSubgroup F r)) :
    LevelHeckeAlgebra ℚ (sphericalSubgroup F r) :=
  heckeInversion ℚ ⟨sphericalOpenSubgroup F r, sphericalOpenSubgroup_isCompact F r⟩ a

theorem invertSpherical_apply (a : LevelHeckeAlgebra ℚ (sphericalSubgroup F r))
    (g : GeneralLinear (r + 1) F.Carrier) :
    (invertSpherical F a).1 (g : _ ⧸ sphericalSubgroup F r) =
      a.1 ((g⁻¹ : GeneralLinear (r + 1) F.Carrier) : _ ⧸ sphericalSubgroup F r) :=
  heckeInversion_apply ℚ ⟨sphericalOpenSubgroup F r, sphericalOpenSubgroup_isCompact F r⟩ a g
end

/-- Invert every factor of the tuple on its own group. -/
def invertCompletionTests : CompletionTests K r p := fun w => invertSpherical F[w] (φ w)

theorem completionProduct_inv :
    completionProduct (invertCompletionTests φ) =
      heckeInversion ℚ (linearCompactLevel K r p) (completionProduct φ) := by
  apply Subtype.ext
  apply Finsupp.ext
  intro q
  induction q using QuotientGroup.induction_on with
  | H g =>
    rw [heckeInversion_apply]
    change (∏ w : W, (invertCompletionTests φ w).1 (completionProjection w g : CompletionCoset w r)) =
      ∏ w : W, (φ w).1 (completionProjection w g⁻¹ : CompletionCoset w r)
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [map_inv]
    exact invertSpherical_apply F[w] (φ w) _

end Langlands.Shimura.HarrisClozel
