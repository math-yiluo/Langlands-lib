import Langlands.Shimura.PEL.HarrisKottwitzGeometricSide
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzHeckeTraceReduction

/-! # The finite test function for the split-level Hecke action

The local Hecke function at a rational prime gives a finite-adelic Hecke function by
multiplying with the characteristic function of the level away from that prime. On
the fixed vectors of the split level, the resulting operator is the local spherical
operator through the local inclusion. The pointwise convolution in the Kottwitz
geometric side evaluates the product in the finite-adelic Hecke algebra.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Langlands.Shimura.KottwitzUnramified

open Langlands.Global LevelHecke
open scoped Classical

variable {p₀ : ℕ} [Fact p₀.Prime]
variable {A : Type} [Ring A] [Algebra ℚ A] {τ : AlgebraInvolution ℚ A} [Module.Finite ℚ A]

set_option hygiene false in
local notation "Gf" => τ.FiniteAdelicPoints
set_option hygiene false in
local notation "Gp" => τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀))
set_option hygiene false in
local notation "Ga" => τ.PrimeToPoints p₀

variable {J : Subgroup Gf} {Lp : Subgroup Gp} {Kaway : Subgroup Ga}
variable (hsplit : J.map (τ.finiteAdelicPointsSplit p₀
      (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
    (Lp.comap (τ.dividingLocalMap p₀
      ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)

include hsplit in
private theorem mem_split_level (g : Gf) :
    g ∈ J ↔ (localSplit p₀ τ g).1 ∈ Lp ∧ (localSplit p₀ τ g).2 ∈ Kaway := by
  constructor
  · intro hg
    exact ⟨localSplit_fst_mem hsplit hg, localSplit_snd_mem hsplit hg⟩
  · rintro ⟨h₁, h₂⟩
    have hg := J.mul_mem (localInclusion_mem hsplit h₁) (awayInclusion_mem hsplit h₂)
    exact localInclusion_mul_awayInclusion_localSplit p₀ τ g ▸ hg

private def splitQuotient : (Gf ⧸ J) ≃ (Gp ⧸ Lp) × (Ga ⧸ Kaway) := by
  let e : (Gf ⧸ J) ≃ (Gp × Ga) ⧸ (Lp.prod Kaway) :=
    Quotient.congr (localSplit p₀ τ).toMulEquiv.toEquiv fun a b => by
      rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
      change a⁻¹ * b ∈ J ↔
        (localSplit p₀ τ a)⁻¹ * localSplit p₀ τ b ∈ (Lp.prod Kaway : Subgroup (Gp × Ga))
      rw [← map_inv, ← map_mul, Subgroup.mem_prod, mem_split_level hsplit]
  exact e.trans (QuotientGroup.prodEquiv Lp Kaway)

private theorem splitQuotient_mk (g : Gf) :
    splitQuotient hsplit (g : Gf ⧸ J) =
      (((localSplit p₀ τ g).1 : Gp ⧸ Lp), ((localSplit p₀ τ g).2 : Ga ⧸ Kaway)) :=
  rfl

private def localCoset : (Gp ⧸ Lp) ↪ Gf ⧸ J where
  toFun q := (splitQuotient hsplit).symm (q, ((1 : Ga) : Ga ⧸ Kaway))
  inj' := fun _ _ h => congrArg Prod.fst ((splitQuotient hsplit).symm.injective h)

private theorem localCoset_eq_mk (q : Gp ⧸ Lp) (g : Gf) :
    localCoset hsplit q = (g : Gf ⧸ J) ↔
      q = ((localSplit p₀ τ g).1 : Gp ⧸ Lp) ∧ (localSplit p₀ τ g).2 ∈ Kaway := by
  rw [← (splitQuotient hsplit).apply_eq_iff_eq, splitQuotient_mk]
  change (splitQuotient hsplit) ((splitQuotient hsplit).symm (q, ((1 : Ga) : Ga ⧸ Kaway))) =
    _ ↔ _
  rw [Equiv.apply_symm_apply, Prod.mk.injEq, QuotientGroup.eq, inv_one, one_mul]

private theorem localCoset_mk (x : Gp) :
    localCoset hsplit (x : Gp ⧸ Lp) = (localInclusion p₀ τ x : Gf ⧸ J) := by
  apply (localCoset_eq_mk hsplit _ _).2
  rw [localInclusion_apply, ContinuousMulEquiv.apply_symm_apply]
  exact ⟨rfl, Kaway.one_mem⟩

variable {R : Type*} [Field R] [CharZero R]

omit [CharZero R] in
private theorem localCoefficients_apply (a : (Gp ⧸ Lp) →₀ R) (g : Gf) :
    (Finsupp.mapDomain (localCoset hsplit) a) (g : Gf ⧸ J) =
      if (localSplit p₀ τ g).2 ∈ Kaway then a ((localSplit p₀ τ g).1 : Gp ⧸ Lp) else 0 := by
  by_cases hg : (localSplit p₀ τ g).2 ∈ Kaway
  · rw [ite_eq_left hg]
    have hq := (localCoset_eq_mk hsplit ((localSplit p₀ τ g).1 : Gp ⧸ Lp) g).2 ⟨rfl, hg⟩
    rw [← hq, Finsupp.mapDomain_apply_of_injective (localCoset hsplit).injective]
  · rw [ite_eq_right hg]
    exact Finsupp.mapDomain_of_notMem_range a _ fun ⟨q, hq⟩ =>
      hg ((localCoset_eq_mk hsplit q g).1 hq).2

/-- The Hecke element of a split finite level obtained by extending the rational local function
by the characteristic function of the away level and reading its values in `R`. -/
def splitLocalHeckeElement (f : LevelHeckeAlgebra ℚ Lp) : LevelHeckeAlgebra R J := by
  let a := KottwitzLocal.rationalHeckeCoefficients (L := R) f
  refine ⟨Finsupp.mapDomain (localCoset hsplit) a.1, fun j => ?_⟩
  apply Finsupp.ext
  intro q
  induction q using QuotientGroup.induction_on with
  | H g =>
    change Induction.permutation R Gf (Gf ⧸ J) R (j : Gf)
      (Finsupp.mapDomain (localCoset hsplit) a.1) (g : Gf ⧸ J) =
        Finsupp.mapDomain (localCoset hsplit) a.1 (g : Gf ⧸ J)
    rw [Induction.permutation_apply, MulAction.Quotient.smul_mk, smul_eq_mul,
      localCoefficients_apply, localCoefficients_apply, map_mul, map_inv,
      Prod.fst_mul, Prod.fst_inv, Prod.snd_mul, Prod.snd_inv]
    rw [Kaway.mul_mem_cancel_left (Kaway.inv_mem (localSplit_snd_mem hsplit j.2))]
    have h := DFunLike.congr_fun (a.property ⟨_, localSplit_fst_mem hsplit j.2⟩)
      ((localSplit p₀ τ g).1 : Gp ⧸ Lp)
    change Induction.permutation R Gp (Gp ⧸ Lp) R (localSplit p₀ τ j).1 a.1
      ((localSplit p₀ τ g).1 : Gp ⧸ Lp) = _ at h
    rw [Induction.permutation_apply, MulAction.Quotient.smul_mk, smul_eq_mul] at h
    rw [h]

/-- Evaluation of the finite-adelic Hecke element gives the split local test function after
applying the coefficient embedding. -/
theorem splitLocalTest_eq_splitLocalHeckeElement (ι : R →+* ℂ)
    (f : LevelHeckeAlgebra ℚ Lp) (g : Gf) :
    KottwitzGlobal.splitLocalTest τ p₀ Kaway f g =
      ι ((splitLocalHeckeElement (R := R) hsplit f).1 (g : Gf ⧸ J)) := by
  rw [splitLocalHeckeElement, localCoefficients_apply, KottwitzGlobal.splitLocalTest]
  by_cases hg : (localSplit p₀ τ g).2 ∈ Kaway
  · rw [ite_eq_left hg, Set.indicator_of_mem hg, mul_one]
    change _ = ι (algebraMap ℚ R (f.1 ((localSplit p₀ τ g).1 : Gp ⧸ Lp)))
    simp
  · rw [ite_eq_right hg, Set.indicator_of_notMem hg, mul_zero, map_zero]

variable {V : Type*} [AddCommGroup V] [Module R V]
variable (ρ : Representation R Gf V)

/-- Extending the test function from the local group gives the same operator on the fixed
vectors as the local spherical action. -/
theorem splitLocalHeckeAction_eq_heckeAct (f : LevelHeckeAlgebra ℚ Lp) :
    splitLocalHeckeAction ρ hsplit f = heckeAct ρ J J (splitLocalHeckeElement hsplit f) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  rw [splitLocalHeckeAction_coe, KottwitzLocal.sphericalHeckeAction, heckeAct_apply]
  refine Eq.trans ?_ (heckeAct_apply ρ J J (splitLocalHeckeElement hsplit f) v).symm
  let a := (KottwitzLocal.rationalHeckeCoefficients (L := R) f).1
  change a.sum _ = (Finsupp.mapDomain (localCoset hsplit) a).sum _
  rw [Finsupp.sum_mapDomain_index (h := fun (q : Gf ⧸ J) r => r • ρ (Quotient.out q) v)
    (fun _ => zero_smul R _) (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun q _ => ?_
  have hq : (localInclusion p₀ τ (Quotient.out q) : Gf ⧸ J) =
      ((Quotient.out (localCoset hsplit q) : Gf) : Gf ⧸ J) := by
    rw [← localCoset_mk hsplit, QuotientGroup.out_eq', QuotientGroup.out_eq']
  exact congrArg (fun z => a q • cosetVector ρ v z) hq

/-- The product with the extended local test acts by the corresponding composition. -/
theorem heckeAct_comp_splitLocalHeckeAction (b : LevelHeckeAlgebra R J) (f : LevelHeckeAlgebra ℚ Lp) :
    heckeAct ρ J J b ∘ₗ splitLocalHeckeAction ρ hsplit f =
      heckeAct ρ J J (b * splitLocalHeckeElement hsplit f) := by
  apply LinearMap.ext
  intro v
  rw [LinearMap.comp_apply, splitLocalHeckeAction_eq_heckeAct]
  exact heckeAct_heckeAct ρ J J J b (splitLocalHeckeElement hsplit f) v

end Langlands.Shimura.KottwitzUnramified

namespace Langlands.Shimura.KottwitzGlobal

open Langlands.Global LevelHecke

variable {A : Type} [Ring A] [Algebra ℚ A] {τ : AlgebraInvolution ℚ A}
variable {J : Subgroup τ.FiniteAdelicPoints} {R : Type*} [CommRing R]

/-- Convolution against the pointwise test of a Hecke element is evaluation of Hecke
multiplication followed by the coefficient map. -/
theorem heckeConvolution_levelHecke (ι : R →+* ℂ) (b a : LevelHeckeAlgebra R J)
    (g : τ.FiniteAdelicPoints) :
    heckeConvolution ι b (fun x => ι (a.1 (x : τ.FiniteAdelicPoints ⧸ J))) g =
      ι ((b * a).1 (g : τ.FiniteAdelicPoints ⧸ J)) := by
  unfold heckeConvolution
  have h := heckeMul_apply J J J b a (g : τ.FiniteAdelicPoints ⧸ J)
  refine Eq.trans ?_ (congrArg ι h.symm)
  simp only [Finsupp.sum, map_sum, map_mul, MulAction.Quotient.smul_mk, smul_eq_mul]

end Langlands.Shimura.KottwitzGlobal
