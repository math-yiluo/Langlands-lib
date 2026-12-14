import Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayTransportNorm
import Langlands.Global.FiniteAdeleQuadraticNorm
import Mathlib.RingTheory.TensorProduct.Pi

/-! # Cofinite quadratic norm lifting for arbitrary away units -/

noncomputable section

open NumberField IsDedekindDomain Filter
open scoped NumberField TensorProduct Valued
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Global.FiniteAlgebraAdelicCoordinates
open scoped FiniteExtension FiniteAdeleExtension

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualAway

open private exists_integral_binaryNorm finiteAdeleTensorEquiv_eval from
  Langlands.Global.FiniteAdeleQuadraticNorm
open private restrict_eq from Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayTransportNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

private local instance (priority := high) (v : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

variable {T : Type} [Field T] [NumberField T]

private theorem almost_integral_unit (a : (FiniteAdeles T)ˣ) :
    ∀ᶠ v : Langlands.Global.FinitePlace T in cofinite,
      ∃ u : (v.adicCompletionIntegers T)ˣ, (u.val : FiniteCompletion T v) = a.val v := by
  filter_upwards [a.val.2, a.inv.2] with v h h'
  let x : v.adicCompletionIntegers T := ⟨a.val v, h⟩
  let y : v.adicCompletionIntegers T := ⟨a.inv v, h'⟩
  have he : x * y = 1 := Subtype.ext (congrArg (fun z : FiniteAdeles T => z v) a.val_inv)
  exact ⟨⟨x, y, he, by rw [mul_comm, he]⟩, rfl⟩

private theorem binary_lift (d : T) (hd : d ≠ 0) (a : (FiniteAdeles T)ˣ) :
    ∃ x y : FiniteAdeles T, ∀ᶠ v : Langlands.Global.FinitePlace T in cofinite,
      (x ^ 2 - algebraMap T (FiniteAdeles T) d * y ^ 2) v = a.val v := by
  classical
  let good (v : Langlands.Global.FinitePlace T) := v.valuation T d = 1 ∧ v.valuation T 2 = 1 ∧
    ∃ u : (v.adicCompletionIntegers T)ˣ, (u.val : FiniteCompletion T v) = a.val v
  have hg : ∀ᶠ v in cofinite, good v := by
    filter_upwards [(CentralSimple.Landherr.finite_setOf_valuation_ne_one hd).eventually_cofinite_notMem,
      (CentralSimple.Landherr.finite_setOf_valuation_ne_one (two_ne_zero : (2 : T) ≠ 0)).eventually_cofinite_notMem,
      almost_integral_unit a] with v hv hv' ha
    exact ⟨by simpa using hv, by simpa using hv', ha⟩
  have aux (v : Langlands.Global.FinitePlace T) :
      ∃ x y : v.adicCompletionIntegers T, good v → (x.val ^ 2 -
        algebraMap T (FiniteCompletion T v) d * y.val ^ 2) = a.val v := by
    by_cases h : good v
    · let O := v.adicCompletionIntegers T
      let : HenselianLocalRing O := adicCompletionIntegers_henselian (𝓞 T) T v
      let q := algebraMap T (FiniteCompletion T v)
      have hv (t : T) : Valued.v (q t) = v.valuation T t :=
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v t
      let u : O := ⟨q d, (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 T) T v).mpr
        ((hv d).trans h.1).le⟩
      have hu : IsUnit u := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr
        ((hv d).trans h.1)
      have h2 : IsUnit (2 : O) := by
        apply HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr
        change Valued.v (2 : FiniteCompletion T v) = 1
        rw [← map_ofNat q 2, hv, h.2.1]
      obtain ⟨b, hb⟩ := h.2.2
      obtain ⟨x, y, hxy⟩ := exists_integral_binaryNorm O hu b.isUnit h2
      exact ⟨x, y, fun _ => (congrArg Subtype.val hxy).trans hb⟩
    · exact ⟨0, 0, fun h' => (h h').elim⟩
  choose x y hxy using aux
  exact ⟨⟨fun v => (x v).val, Eventually.of_forall fun v => (x v).property⟩,
    ⟨fun v => (y v).val, Eventually.of_forall fun v => (y v).property⟩, hg.mono hxy⟩

private theorem tensor_lift (d : T) (hd : d ≠ 0) (a : (FiniteAdeles ℚ ⊗[ℚ] T)ˣ) :
    ∃ x y : FiniteAdeles ℚ ⊗[ℚ] T, ∀ᶠ v : Langlands.Global.FinitePlace ℚ in cofinite,
      evalTensor v (x ^ 2 - ((1 : FiniteAdeles ℚ) ⊗ₜ[ℚ] d) * y ^ 2) = evalTensor v a.val := by
  let e := finiteAdeleTensorEquiv ℚ T
  obtain ⟨x, y, hxy⟩ := binary_lift d hd (Units.map e.toMonoidHom a)
  refine ⟨e.symm x, e.symm y, ?_⟩
  filter_upwards [((eventually_cofinite.mp hxy).image (fun v => v.under (𝓞 ℚ))).eventually_cofinite_notMem] with v hv
  apply ((completedTensorComparison ℚ T).1 v).injective
  funext w
  rw [finiteAdeleTensorEquiv_eval, finiteAdeleTensorEquiv_eval]
  change e _ w.1 = e a.val w.1
  have he : e ((1 : FiniteAdeles ℚ) ⊗ₜ[ℚ] d) = algebraMap T (FiniteAdeles T) d := by
    rw [finiteAdeleTensorEquiv_tmul, map_one, one_mul]
  rw [map_sub, map_pow, map_mul, map_pow, he, e.apply_symm_apply, e.apply_symm_apply]
  exact of_not_not fun h => hv ⟨w.1, h, finitePlacesAbove_under v w⟩

private theorem lift_snd {P Q R : Type} [CommRing P] [CommRing Q] [CommRing R]
    [Algebra ℚ P] [Algebra ℚ Q] [Algebra ℚ R] (e : R ≃ₐ[ℚ] P × Q)
    (f : R →ₐ[ℚ] Q) (he : ∀ r, (e r).2 = f r) (u : (Q ⊗[ℚ] T)ˣ) :
    ∃ z : (R ⊗[ℚ] T)ˣ, Algebra.TensorProduct.map f (AlgHom.id ℚ T) z.val = u.val := by
  let l := (Algebra.TensorProduct.comm ℚ R T).trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : T ≃ₐ[ℚ] T) e).trans
      (Algebra.TensorProduct.prodRight ℚ ℚ T P Q))
  let c := Algebra.TensorProduct.comm ℚ Q T
  have h (x : R ⊗[ℚ] T) : (l x).2 = c (Algebra.TensorProduct.map f (AlgHom.id ℚ T) x) := by
    induction x using TensorProduct.inductionOn with
    | tmul r t => exact congrArg (TensorProduct.tmul ℚ t) (he r)
    | add x y hx hy => simp only [map_add, Prod.snd_add, hx, hy]
  let b := Units.map c.toMonoidHom u
  let v : ((T ⊗[ℚ] P) × (T ⊗[ℚ] Q))ˣ :=
    ⟨(1, b.val), (1, b.inv), Prod.ext (one_mul _) b.val_inv, Prod.ext (one_mul _) b.inv_val⟩
  refine ⟨Units.map l.symm.toMonoidHom v, c.injective ?_⟩
  rw [← h]
  exact congrArg Prod.snd (l.apply_symm_apply v.val)

variable {p : ℕ}
local notation "Af" => PrimeToFiniteAdeles p

/-- The quadratic norm equation with an arbitrary invertible away right hand
side has a single pair of adelic coordinates solving it almost everywhere. -/
theorem exists_away_binary_norm (hp : p ≠ 0) (d : T) (hd : d ≠ 0) (a : (Af ⊗[ℚ] T)ˣ) :
    ∃ x y : Af ⊗[ℚ] T, ∀ᶠ w : PrimeToFinitePlace p in cofinite,
      component w (x ^ 2 - ((1 : Af) ⊗ₜ[ℚ] d) * y ^ 2) = component w a.val := by
  let r := Algebra.TensorProduct.map (primeToFiniteRestriction p).toAlgHom (AlgHom.id ℚ T)
  obtain ⟨u, hu⟩ := lift_snd (ratFiniteAdelesSplit p hp).toAlgEquiv
    (primeToFiniteRestriction p).toAlgHom (ratFiniteAdelesSplit_apply_snd p hp) a
  obtain ⟨x, y, hxy⟩ := tensor_lift d hd u
  refine ⟨r x, r y, ?_⟩
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually hxy] with w hw
  have he : r ((1 : FiniteAdeles ℚ) ⊗ₜ[ℚ] d) = (1 : Af) ⊗ₜ[ℚ] d := by
    simp only [r, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  rw [← hu, ← he, ← map_pow, ← map_pow, ← map_mul, ← map_sub, restrict_eq, restrict_eq, hw]

/-- A pair of away coordinates equipped with its cofinite norm identity. -/
def awayBinaryLift (hp : p ≠ 0) (d : T) (hd : d ≠ 0) (a : (Af ⊗[ℚ] T)ˣ) :
    {z : (Af ⊗[ℚ] T) × (Af ⊗[ℚ] T) // ∀ᶠ w : PrimeToFinitePlace p in cofinite,
      component w (z.1 ^ 2 - ((1 : Af) ⊗ₜ[ℚ] d) * z.2 ^ 2) = component w a.val} :=
  let h := exists_away_binary_norm hp d hd a
  ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec⟩

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualAway
