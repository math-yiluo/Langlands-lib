import Langlands.Stabilization.Global.HeckeSpectralImage
import Langlands.TraceFormula.CuspidalHeckeFamilyIsolation
import Langlands.Automorphic.Unramified.InductionBaseChangeHeckeFamily

/-! # Recovery of Arthur blocks from the Euler polynomials of cuspidal twists -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000
open Filter
open scoped Classical NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Automorphic Langlands.Unramified
open IsDedekindDomain.HeightOneSpectrum

namespace Langlands.Stabilization.Global
universe u v
namespace HeckeEulerBlocks

/-- A cuspidal label together with a real twist in the rational exponent lattice. -/
abbrev Shift (A : CuspidalData.{u}) := (Σ m, A.Class m) × ℚ

variable {A : CuspidalData.{u}}

def string (b : Block A.Class) : Multiset (Shift A) :=
  (↑(exponents b.n) : Multiset ℚ).map fun e => (⟨b.m, b.label⟩, e)

def expand (s : FormalSum A.Class) : Multiset (Shift A) := s.bind string

def top (b : Block A.Class) : Shift A :=
  (⟨b.m, b.label⟩, ((b.n : ℕ) - (1 : ℚ)) / 2)

private theorem shifts (n : ℕ+) :
    exponents n = (List.range n).map (fun j : ℕ => ((n : ℕ) - (1 : ℚ)) / 2 - (j : ℚ)) := by
  rw [exponents, bind_pure_comp]
  change List.map _ (List.map (fun j : ℕ => (j : ℚ)) (List.range n)) = _
  rw [List.map_map]
  rfl

theorem top_mem {s : FormalSum A.Class} {b : Block A.Class} (hb : b ∈ s) :
    top b ∈ expand s := by
  refine Multiset.mem_bind.mpr ⟨b, hb, Multiset.mem_map.mpr ⟨_, ?_, rfl⟩⟩
  rw [Multiset.mem_coe, shifts, List.mem_map]
  exact ⟨0, List.mem_range.mpr b.n.pos, by simp⟩

theorem reaches {s : FormalSum A.Class} {b : Block A.Class} (h : top b ∈ expand s) :
    ∃ a ∈ s, (top b).1 = (top a).1 ∧ b.n ≤ a.n := by
  obtain ⟨a, ha, he⟩ := Multiset.mem_bind.mp h
  obtain ⟨e, he, eq⟩ := Multiset.mem_map.mp he
  rw [Multiset.mem_coe, shifts, List.mem_map] at he
  obtain ⟨j, _, rfl⟩ := he
  have labels := congrArg Prod.fst eq.symm
  refine ⟨a, ha, labels, ?_⟩
  have hh : ((a.n : ℕ) - (1 : ℚ)) / 2 - j = ((b.n : ℕ) - (1 : ℚ)) / 2 :=
    congrArg Prod.snd eq
  change (b.n : ℕ) ≤ (a.n : ℕ)
  have : (b.n : ℚ) ≤ (a.n : ℚ) := by linarith [show (0 : ℚ) ≤ j by positivity]
  exact_mod_cast this

private theorem eq_block {a b : Block A.Class} (h : (top a).1 = (top b).1) (hn : a.n = b.n) :
    a = b := by
  cases a with | mk m l n =>
    cases b with | mk r k t =>
      change (⟨m, l⟩ : Sigma A.Class) = ⟨r, k⟩ at h
      cases h
      exact congrArg (Block.mk m l) hn

/-- The largest exponent in the remaining strings identifies the length
and the cuspidal label of a longest block, including in the presence of ties. -/
theorem expand_injective : Function.Injective (expand (A := A)) := by
  intro s
  induction s using Multiset.strongInductionOn with
  | _ s ih =>
    intro r he
    by_cases hs : s = 0
    · subst s
      by_contra hr
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (Ne.symm hr)
      have h := top_mem ha
      rw [← he] at h
      simp [expand] at h
    obtain ⟨b, hb, hmax⟩ := Multiset.exists_max_image Block.n hs
    obtain ⟨a, ha, hba, hle⟩ := reaches (he ▸ top_mem hb : top b ∈ expand r)
    obtain ⟨c, hc, _, hac⟩ := reaches (he.symm ▸ top_mem ha : top a ∈ expand s)
    have eq := eq_block hba (le_antisymm hle (hac.trans (hmax c hc)))
    subst a
    obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem hb
    obtain ⟨r', rfl⟩ := Multiset.exists_cons_of_mem ha
    simp only [expand, Multiset.cons_bind, add_right_inj] at he
    rw [ih s' (Multiset.lt_cons_self _ _) he]

variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
  [Algebra F E] {n : ℕ} {X : HeckeStage F} (Φ : HeckeParameter X E A n)

def factor (w : FinitePlace E) (a : Shift A) : Polynomial ℂ :=
  Matrix.charpoly (((Real.rpow (Ideal.absNorm w.asIdeal) (-(a.2 : ℝ)) : ℝ) : ℂ) •
    (lWeil (Φ.finite w a.1.1 a.1.2).val frobenius).val)

theorem poly (s : FormalSum A.Class) (w : FinitePlace E) :
    ((expand s).map (factor Φ w)).prod = Φ.poly s w := by
  simp only [expand, string, Multiset.map_bind, Multiset.prod_bind,
    Function.comp_def, Multiset.map_coe, Multiset.prod_coe, factor, HeckeParameter.poly,
    bind_pure_comp, List.map_eq_map, List.map_map]

theorem common {V : Finset (FinitePlace F)} {a : X.U.CAAt X.D V} {s r : FormalSum A.Class}
    (hs : Φ.Fits a s) (hr : Φ.Fits a r) :
    ∀ᶠ w in cofinite, Φ.poly s w = Φ.poly r w := by
  have hV : ∀ᶠ v in cofinite, v ∉ V := V.finite_toSet.compl_mem_cofinite
  have h := (Automorphic.Unramified.WeakInduction.tendsto_under_cofinite
    (K := F) (L := E)).eventually (hV.and (hs.2.and hr.2))
  filter_upwards [h] with w hw
  obtain ⟨hv, hs', hr'⟩ := hw
  let q : FinitePlacesAbove E (w.under (𝓞 F)) := ⟨w, liesOver_under w⟩
  obtain ⟨x, hx⟩ := Quotient.exists_rep (a.val.value _ hv)
  exact ((hs' hv q).2 x hx).symm.trans ((hr' hv q).2 x hx)

variable [CompactSpace (AdeleQuotient E)]

/-- Spectral systems for individual real twists of the cuspidal labels.
The local equality converts the geometric Frobenius characteristic polynomial
to the Euler polynomial with constant coefficient one. -/
structure Twists where
  cusp : Shift A ↪ PositiveRankCuspidalClass E
  rank : ∀ a, (cusp a).rank = a.1.1.val
  system : ∀ a, SpectralSystem (FinitePlace E) (cusp a).rank
  attached : ∀ a, PositiveRankCuspidalClass.HasSpectralSystem.{0,v} (cusp a) (system a)
  formula : ∀ a, ∀ᶠ w in cofinite, ∀ hw : w ∉ (system a).exceptional,
    (system a).eulerPolynomial w hw = (factor Φ w a).reverse

private def rev : Polynomial ℂ →* Polynomial ℂ where
  toFun := Polynomial.reverse
  map_one' := by simpa using Polynomial.reverse_C (1 : ℂ)
  map_mul' := Polynomial.reverse_mul_of_domain

namespace Twists
variable {Φ} (T : Twists.{u,v} Φ)

def total (s : Multiset (Shift A)) :=
  SpectralSystem.finiteSum fun a : s => T.system (a : Shift A)

theorem euler (s : FormalSum A.Class) :
    ∀ᶠ w in cofinite, ∀ hw : w ∉ (T.total (expand s)).exceptional,
      (T.total (expand s)).eulerPolynomial w hw = (Φ.poly s w).reverse := by
  have h := Filter.eventually_all.mpr (fun a : expand s => T.formula (a : Shift A))
  filter_upwards [h] with w hw
  intro hn
  refine (SpectralSystem.finiteSum_eulerPolynomial
    (fun a : expand s => T.system (a : Shift A)) w hn).trans ?_
  trans ∏ a : expand s, rev (factor Φ w (a : Shift A))
  · exact Finset.prod_congr rfl fun a _ => hw a _
  rw [← poly]
  change _ = rev (((expand s).map (factor Φ w)).prod)
  rw [map_multiset_prod, Multiset.map_map, Finset.prod_eq_multiset_prod]
  exact congrArg Multiset.prod (Multiset.map_univ (expand s) (rev ∘ factor Φ w))

include T in
theorem rigid (hrec : Automorphic.Unramified.CuspidalEulerConstituentRecoveryAt.{0,v} E) :
    Φ.Rigid := by
  intro V a s r hs hr
  have h : (T.total (expand s)).SameEulerPolynomials (T.total (expand r)) := by
    filter_upwards [T.euler s, T.euler r, common Φ hs hr] with w h₁ h₂ hp
    intro hws hwr
    rw [h₁ hws, h₂ hwr, hp]
  let c := fun x : expand s => T.cusp (x : Shift A)
  let d := fun x : expand r => T.cusp (x : Shift A)
  obtain ⟨e, he⟩ := TraceFormula.HeckeIsolation.exists_equiv_of_sameEulerPolynomials hrec c d
    (fun x => T.system (x : Shift A)) (fun x => T.system (x : Shift A))
    (fun x => T.attached (x : Shift A)) (fun x => T.attached (x : Shift A)) h
  apply expand_injective
  apply Multiset.map_injective T.cusp.injective
  rw [← Multiset.map_univ (expand s) T.cusp, ← Multiset.map_univ (expand r) T.cusp]
  change Finset.univ.val.map c = Finset.univ.val.map d
  rw [show c = d ∘ e from funext he, ← Multiset.map_map, Multiset.map_univ_val_equiv]

end Twists
end HeckeEulerBlocks

/-- Reduction of rigidity of the GL blocks to cuspidal Euler constituent recovery. -/
def HeckeEulerBlocksStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient E)] {A : CuspidalData.{u}}
    {n : ℕ} {X : HeckeStage F} (Φ : HeckeParameter X E A n),
    HeckeEulerBlocks.Twists.{u,v} Φ →
    Automorphic.Unramified.CuspidalEulerConstituentRecoveryAt.{0,v} E → Φ.Rigid

end Langlands.Stabilization.Global
