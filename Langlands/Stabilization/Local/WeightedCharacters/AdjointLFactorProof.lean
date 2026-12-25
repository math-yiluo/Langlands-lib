import Langlands.Stabilization.Local.WeightedCharacters.AdjointLFactor
import Langlands.Stabilization.Local.WeightedCharacters.AdjointWeightProof
import Langlands.LocalFactor.WeilDeligneEulerSum
import Mathlib.Analysis.Meromorphic.Order

/-! # Multiplicativity and continuation of partial adjoint L-functions -/

noncomputable section
namespace Langlands.Stabilization.Local.WeightedCharacters

open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter Langlands.LocalFactor
open Filter _root_.Polynomial
open scoped _root_.Topology

universe u v

section Linear
variable {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]

private lemma euler_sup (f : Module.End ℂ A) (U V : Submodule ℂ A)
    (hd : Disjoint U V) (hU : ∀ x ∈ U, f x ∈ U) (hV : ∀ x ∈ V, f x ∈ V)
    (h : ∀ x ∈ U ⊔ V, f x ∈ U ⊔ V) :
    eulerPolynomial (f.restrict h) =
      eulerPolynomial (f.restrict hU) * eulerPolynomial (f.restrict hV) := by
  have hi : Function.Injective (U.subtype.coprod V.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range,
      Submodule.ker_subtype, Submodule.ker_subtype, Submodule.prod_bot]
    rwa [Submodule.range_subtype, Submodule.range_subtype]
  let e : (U × V) ≃ₗ[ℂ] ↥(U ⊔ V) := (LinearEquiv.ofInjective _ hi).trans
    (LinearEquiv.ofEq _ _ (Submodule.sup_eq_range U V).symm)
  have he : e.conj ((f.restrict hU).prodMap (f.restrict hV)) = f.restrict h := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    apply Subtype.ext
    exact (map_add f x.1.val x.2.val).symm
  rw [← he, eulerPolynomial_conj, eulerPolynomial_prodMap]

omit [FiniteDimensional ℂ A] in
private lemma stable_sup {J : Type} (f : Module.End ℂ A) (P : J → Submodule ℂ A)
    (k : ∀ j, ∀ x ∈ P j, f x ∈ P j) (S : Finset J) : ∀ x ∈ S.sup P, f x ∈ S.sup P := by
  change S.sup P ≤ (S.sup P).comap f
  exact Finset.sup_le fun j hj x hx => Finset.le_sup (f := P) hj (k j x hx)

private lemma euler_family {J : Type} (f : Module.End ℂ A) (P : J → Submodule ℂ A)
    (hi : iSupIndep P) (k : ∀ j, ∀ x ∈ P j, f x ∈ P j) (S : Finset J)
    (V : Submodule ℂ A) (he : S.sup P = V) (h : ∀ x ∈ V, f x ∈ V) :
    eulerPolynomial (f.restrict h) = ∏ j ∈ S, eulerPolynomial (f.restrict (k j)) := by
  classical
  induction S using Finset.induction_on generalizing V with
  | empty =>
    rw [Finset.sup_empty] at he
    subst V
    rw [Finset.prod_empty, eulerPolynomial_of_subsingleton]
  | @insert j S hj ih =>
    rw [Finset.sup_insert] at he
    subst V
    have hd : Disjoint (P j) (S.sup P) := by
      rw [Finset.sup_eq_iSup]
      exact hi.disjoint_biSup (y := (S : Set J)) hj
    rw [Finset.prod_insert hj, euler_sup f (P j) (S.sup P) hd (k j) (stable_sup f P k S) h,
      ih (S.sup P) rfl]

end Linear

section Continuation
variable {ι : Type v} {N : ι → ℕ} {p : ι → ℂ[X]}

/-- Uniqueness as meromorphic germs follows from uniqueness of the Euler product
on a common half-plane and the identity principle. -/
theorem HasPartialL.unique {F G : ℂ → ℂ} (hF : HasPartialL N p F) (hG : HasPartialL N p G)
    (s : ℂ) : F =ᶠ[𝓝[≠] s] G := by
  obtain ⟨a, ha, hb⟩ := (hF.2.and hG.2).exists
  let z : ℂ := (a : ℂ) + 1
  have hz : a < z.re := by simp [z]
  have h0 : meromorphicOrderAt (F - G) z = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    have h : ∀ᶠ w : ℂ in 𝓝 z, a < w.re :=
      (Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hz))
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with w hw
    exact sub_eq_zero.mpr ((ha w hw).2.2.unique (hb w hw).2.2)
  have hm : MeromorphicOn (F - G) Set.univ := fun w _ => (hF.1 w).sub (hG.1 w)
  have hs := hm.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ z) (Set.mem_univ s) h0
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hs] with w hw using sub_eq_zero.mp hw

/-- A finite product of meromorphic Euler products has the product of their
local denominators. -/
theorem HasPartialL.prod {J : Type} (S : Finset J) (d : J → ι → ℂ[X]) (L : J → ℂ → ℂ)
    (hp : ∀ i, p i = ∏ j ∈ S, d j i) (hL : ∀ j ∈ S, HasPartialL N (d j) (L j)) :
    HasPartialL N p (∏ j ∈ S, L j) := by
  refine ⟨Meromorphic.prod fun j hj => (hL j hj).1, ?_⟩
  have he : ∀ᶠ a : ℝ in atTop, ∀ j ∈ S, ∀ s : ℂ, a < s.re →
      (∀ i, (d j i).eval ((N i : ℂ) ^ (-s)) ≠ 0) ∧ L j s ≠ 0 ∧
      HasProd (fun i => ((d j i).eval ((N i : ℂ) ^ (-s)))⁻¹) (L j s) :=
    (eventually_all_finset S).mpr fun j hj => (hL j hj).2
  filter_upwards [he] with a ha
  intro s hs
  simp only [hp, eval_prod, Finset.prod_apply, ← Finset.prod_inv_distrib]
  exact ⟨fun i => Finset.prod_ne_zero_iff.mpr fun j hj => (ha j hj s hs).1 i,
    Finset.prod_ne_zero_iff.mpr fun j hj => (ha j hj s hs).2.1,
    hasProd_prod fun j hj => (ha j hj s hs).2.2⟩

end Continuation

/-- Factorization of the unramified adjoint Euler polynomials and the induced
meromorphic continuation of the partial L-function. -/
theorem adjointLFactorization : AdjointLFactorizationStatement.{u,v} := by
  classical
  intro W _ _ R b E G hG ht α ha ι N _ x hx hn hc V P g
  obtain ⟨_, hi, hsum, hfin, hV, hP⟩ := adjointWeightDecomposition E G hG ht α ha
  have h : ∀ i, ∀ X ∈ V, matrixAd (g i) X ∈ V :=
    fun i => hV _ (E.le (hx i)) (hn i)
  have k : ∀ q i, ∀ X ∈ P q, matrixAd (g i) X ∈ P q :=
    fun q i => hP _ (hx i) (hn i) (hc i) q
  have hS : Set.Finite {q | P q ≠ ⊥} := hfin
  let S := hS.toFinset
  have hmem : ∀ q, q ∈ S ↔ P q ≠ ⊥ := fun q => hS.mem_toFinset
  have hsup : S.sup P = V := by
    change (⨆ q, P q) = V at hsum
    rw [Finset.sup_eq_iSup, ← hsum]
    apply le_antisymm (iSup_le fun q => iSup_le fun _ => le_iSup P q)
    apply iSup_le
    intro q
    by_cases hq : P q = ⊥
    · rw [hq]; exact bot_le
    · exact le_iSup₂_of_le q ((hmem q).mpr hq) le_rfl
  have hp : ∀ i, adjointEuler V g h i = ∏ q ∈ S, adjointEuler (P q) g (k q) i :=
    fun i => euler_family (matrixAd (g i)) P hi (fun q => k q i) S V hsup (h i)
  refine ⟨h, k, S, hmem, hp, ?_⟩
  intro L hL
  have hprod := HasPartialL.prod S (fun q => adjointEuler (P q) g (k q)) L hp hL
  exact ⟨hprod, fun _ hF => hF.unique hprod⟩

end Langlands.Stabilization.Local.WeightedCharacters
