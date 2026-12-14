import Langlands.Algebra.WittSemilinearGenerators
import Mathlib.RingTheory.WittVector.Isocrystal
import Langlands.Shimura.PEL.HarrisKottwitzVirtualComparisonLattice

/-! # Descent for an operator preserving a lattice after iteration -/

noncomputable section

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualWitt

set_option autoImplicit false
set_option quotPrecheck false

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "QW" => FractionRing (WittVector p k)
local notation "τ" => (WittVector.frobeniusEquiv p k).symm.toRingHom

local instance invSurj : RingHomSurjective (τ) := ⟨(WittVector.frobeniusEquiv p k).symm.surjective⟩

variable {M : Type} [AddCommGroup M] [Module (WittVector p k) M]
    (V : M →ₛₗ[(WittVector.frobeniusEquiv p k).symm.toRingHom] M) (L : Submodule (WittVector p k) M) {r : ℕ}

/-- Sum of the first `r` images of an integral module under inverse Frobenius. -/
def orbitSum (r : ℕ) : Submodule W M := ⨆ i : Fin r, (Submodule.map V)^[i.val] L

private theorem fg_orbitSum (hL : L.FG) (r : ℕ) : (orbitSum V L r).FG := by
  have h (n : ℕ) : ((Submodule.map V)^[n] L).FG := by
    induction n with
    | zero => exact hL
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.map V
  exact Submodule.fg_iSup _ fun i => h i.val

private theorem mem_map_iterate (n : ℕ) (x : M) :
    x ∈ (Submodule.map V)^[n] L ↔ ∃ y ∈ L, V^[n] y = x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Submodule.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨y, hy, rfl⟩ := (ih z).mp hz
      exact ⟨y, hy, Function.iterate_succ_apply' V n y⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, (ih _).mpr ⟨y, hy, rfl⟩, (Function.iterate_succ_apply' V n y).symm⟩

private theorem map_orbitSum (hr : 0 < r) (h : V^[r] '' (L : Set M) = L) :
    (orbitSum V L r).map V = orbitSum V L r := by
  have hper : (Submodule.map V)^[r] L = L := by
    ext x
    rw [mem_map_iterate]
    exact Set.ext_iff.mp h x
  unfold orbitSum
  rw [Submodule.map_iSup]
  apply le_antisymm
  · refine iSup_le fun i => ?_
    rw [← Function.iterate_succ_apply' (Submodule.map V)]
    by_cases hi : i.val.succ = r
    · rw [hi, hper]
      exact le_iSup (fun j : Fin r => (Submodule.map V)^[j.val] L) ⟨0, hr⟩
    · exact le_iSup (fun j : Fin r => (Submodule.map V)^[j.val] L) ⟨i.val + 1, by omega⟩
  · refine iSup_le fun i => ?_
    by_cases hi : i.val = 0
    · refine le_iSup_of_le (⟨r - 1, by omega⟩ : Fin r) ?_
      change _ ≤ ((Submodule.map V)^[r - 1] L).map V
      rw [← Function.iterate_succ_apply' (Submodule.map V), show (r - 1).succ = r by omega, hper, hi]
      exact le_rfl
    · refine le_iSup_of_le (⟨i.val - 1, by omega⟩ : Fin r) ?_
      change _ ≤ ((Submodule.map V)^[i.val - 1] L).map V
      rw [← Function.iterate_succ_apply' (Submodule.map V), show (i.val - 1).succ = i.val by omega]

/-- A finite module preserved by a positive iterate is contained in the
integral span of fixed vectors, even when it is not preserved in one step. -/
theorem le_span_fixed [IsAlgClosed k] (hr : 0 < r) (hL : L.FG)
    (h : V^[r] '' (L : Set M) = L) : L ≤ Submodule.span W {x : M | V x = x} := by
  let N := orbitSum V L r
  have hn : N.map V = N := map_orbitSum V L hr h
  have : Module.Finite W N := .of_fg (fg_orbitSum V L hL r)
  let U : N →ₛₗ[τ] N := V.restrict (fun x hx => hn.le (Submodule.mem_map_of_mem hx))
  have hu : Function.Surjective U := by
    intro x
    obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp (hn.ge x.property)
    exact ⟨⟨y, hy⟩, Subtype.ext he⟩
  have hfix := WittSemilinear.span_fixed U hu
  have hle : L ≤ N := le_iSup (fun i : Fin r => (Submodule.map V)^[i.val] L) ⟨0, hr⟩
  apply hle.trans
  rw [← Submodule.map_subtype_top N, ← hfix, Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨x, hx, rfl⟩
  exact congrArg Subtype.val (show U x = x from hx)

/-- A lattice preserved after iteration suffices for rational descent. -/
theorem span_fixed [IsAlgClosed k] [Module QW M] [IsScalarTower W QW M]
    (hr : 0 < r) (hL : L.FG) (hspan : Submodule.span QW (L : Set M) = ⊤)
    (h : V^[r] '' (L : Set M) = L) : Submodule.span QW {x : M | V x = x} = ⊤ := by
  apply top_unique
  rw [← hspan, Submodule.span_le]
  exact Set.Subset.trans (le_span_fixed V L hr hL h : (L : Set M) ⊆ _)
    (Submodule.span_subset_span W QW _)

section Descent

open IsLocalization

local notation "σ" => WittVector.FractionRing.frobenius p k

private theorem inv_integer (a : QW) : IsInteger W ((σ).symm a) ↔ IsInteger W a := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨WittVector.frobeniusEquiv p k x, ?_⟩
    exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap (WittVector.frobeniusEquiv p k) x).symm.trans
      ((congrArg (σ) hx).trans ((σ).apply_symm_apply a))
  · rintro ⟨x, rfl⟩
    exact ⟨(WittVector.frobeniusEquiv p k).symm x,
      (IsFractionRing.ringEquivOfRingEquiv_algebraMap (WittVector.frobeniusEquiv p k).symm x).symm⟩

set_option maxHeartbeats 1000000

private theorem span_aux [IsAlgClosed k] {H I : Type} [AddCommMonoid H] [Module QW H]
    [Finite I] (t : QW ≃+* QW) (hσ : t = σ) (g : H →ₛₗ[t.symm.toRingHom] H)
    (f : H →ₗ[QW] (I → QW)) (hf : Function.Injective f) (hr : 0 < r)
    (h : g^[r] '' {x | ∀ i, IsInteger W (f x i)} = {x | ∀ i, IsInteger W (f x i)}) :
    Submodule.span QW {x | g x = x} = ⊤ := by
  let : AddCommGroup H := Module.addCommMonoidToAddCommGroup QW
  let : Module W H := Module.compHom H (algebraMap W QW)
  have : IsScalarTower W QW H := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let N := integralPart W (f)
  let U : H →ₛₗ[τ] H :=
    { g.toAddMonoidHom with
      map_smul' := by
        intro a η
        change g ((algebraMap W QW a) • η) =
          algebraMap W QW ((WittVector.frobeniusEquiv p k).symm a) • g η
        rw [map_smulₛₗ]
        apply congrArg (· • g η)
        rw [hσ]
        exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (WittVector.frobeniusEquiv p k).symm a }
  refine span_fixed U N hr (integralPart_fg W _ (hf))
    (integralPart_span W _) ?_
  exact h

variable {J E S A : Type} [Field J] [Algebra J (FractionRing (WittVector p k))]
    [AddCommGroup E] [Module J E] [AddCommGroup S] [Module (FractionRing (WittVector p k)) S]
    (D : Comparison J (FractionRing (WittVector p k)) E S A r)

/-- The periodic lattice of comparisons gives spanning fixed parameters for
the inverse-semilinear operator, with the original descent equation retained. -/
theorem Comparison.witt_fixed_span [IsAlgClosed k] [FiniteDimensional J E]
    [FiniteDimensional QW S] [Module W S] [IsScalarTower W QW S]
    (hr : 0 < r) (hσ : D.σ = σ) (hπ : Function.Bijective D.π)
    {B : Type} [Finite B] (s : Module.Basis B QW S)
    (hz : D.F^[r] '' (Submodule.span W (Set.range s) : Set S) =
      D.π '' (Submodule.span W (Set.range s) : Set S)) :
    Submodule.span QW {η : D.space | D.operator η = η} = ⊤ := by
  let v := Module.finBasis J E
  refine span_aux D.σ hσ D.operator (D.coordinates v s) (D.coordinates_injective v s) hr ?_
  exact D.periodic W v s hπ (by rw [hσ]; exact inv_integer) hz

end Descent

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualWitt
