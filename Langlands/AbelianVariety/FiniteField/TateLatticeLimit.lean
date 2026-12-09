import Mathlib.Algebra.Module.Lattice
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Limits of endomorphisms mapping full lattices onto descending lattices

A sequence of endomorphisms carrying a fixed full lattice onto arbitrarily
deep members of a descending chain has a convergent subsequence whose
limit maps the fixed lattice onto the intersection.
-/

open Filter Set
open scoped Topology

namespace Langlands.AbelianVariety

variable {ℓ : ℕ} [Fact ℓ.Prime]

private theorem isCompact_padicLattice {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℚ_[ℓ] V] [Module ℤ_[ℓ] V] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V]
    (L : Submodule ℤ_[ℓ] V) [Submodule.IsLattice ℚ_[ℓ] L] : IsCompact (L : Set V) := by
  let b := Module.Free.chooseBasis ℤ_[ℓ] L
  let f (z : Module.Free.ChooseBasisIndex ℤ_[ℓ] L → ℤ_[ℓ]) : V :=
    ∑ i, (z i : ℚ_[ℓ]) • (b i : V)
  have hf : Continuous f := by
    unfold f
    exact continuous_finsetSum _ (fun i _ =>
      (continuous_subtype_val.comp (continuous_apply i)).smul continuous_const)
  have f_apply (z : Module.Free.ChooseBasisIndex ℤ_[ℓ] L → ℤ_[ℓ]) :
      f z = ∑ i, z i • (b i : V) := by
    unfold f
    exact Finset.sum_congr rfl fun i _ =>
      algebraMap_smul ℚ_[ℓ] (z i) (b i : V)
  have hr : Set.range f = (L : Set V) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      rw [f_apply]
      exact L.sum_mem (fun i _ => L.smul_mem (z i) (b i).property)
    · intro hx
      refine ⟨b.equivFun ⟨x, hx⟩, ?_⟩
      rw [f_apply]
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
        congrArg Subtype.val (b.sum_equivFun ⟨x, hx⟩)
  rw [← hr]
  exact isCompact_range hf

variable {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V]
  [Module ℤ_[ℓ] V] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V] [Module.Finite ℚ_[ℓ] V]

/-- Arbitrarily late members of a lattice family occur as images of one fixed
member under endomorphisms from the given subspace. -/
def CofinalLatticeImages (E : Submodule ℚ_[ℓ] (Module.End ℚ_[ℓ] V))
    (L : ℕ → Submodule ℤ_[ℓ] V) (m : ℕ) : Prop :=
  ∀ n, ∃ j ≥ m + n, ∃ f ∈ E, f '' (L m : Set V) = (L j : Set V)

/-- In a descending chain of full lattices, suppose endomorphisms from a fixed
subspace send one lattice onto arbitrarily deep lattices. Then that subspace
contains an endomorphism whose range is the span of the intersection. -/
theorem exists_range_eq_span_iInf_of_latticeImages
    (E : Submodule ℚ_[ℓ] (Module.End ℚ_[ℓ] V)) (L : ℕ → Submodule ℤ_[ℓ] V)
    [∀ n, Submodule.IsLattice ℚ_[ℓ] (L n)] (hL : Antitone L) (m : ℕ)
    (himages : CofinalLatticeImages E L m) :
    ∃ f ∈ E, LinearMap.range f = Submodule.span ℚ_[ℓ] (↑(⨅ n, L n) : Set V) := by
  classical
  let e := (Module.finBasis ℚ_[ℓ] V).equivFun
  let : NormedAddCommGroup V := .induced V _ e.toAddMonoidHom e.injective
  let : NormedSpace ℚ_[ℓ] V := .induced ℚ_[ℓ] V _ e.toLinearMap
  let c : Module.End ℚ_[ℓ] V ≃ₗ[ℚ_[ℓ]] (V →L[ℚ_[ℓ]] V) :=
    LinearMap.toContinuousLinearMap
  let : Module.Finite ℚ_[ℓ] (V →L[ℚ_[ℓ]] V) := Module.Finite.equiv c
  let X := E.map c.toLinearMap
  let b := Module.Free.chooseBasis ℤ_[ℓ] (L m)
  let bK := b.extendOfIsLattice ℚ_[ℓ]
  let d := bK.constr ℚ_[ℓ] (M' := V) ≪≫ₗ c
  let D := d '' {x | ∀ i, x i ∈ (L m : Set V)}
  have hD : IsCompact D := by
    unfold D
    exact (isCompact_pi_infinite (fun _ => isCompact_padicLattice (L m))).image
      d.toLinearMap.continuous_of_finiteDimensional
  unfold CofinalLatticeImages at himages
  choose j hj f hf hmap using himages
  have hfn (n : ℕ) : c (f n) ∈ D := by
    refine ⟨fun i => f n (bK i), ?_, ?_⟩
    · intro i
      apply hL (show m ≤ j n from (Nat.le_add_right m n).trans (hj n))
      change f n (bK i) ∈ (L (j n) : Set V)
      rw [← hmap n]
      refine ⟨bK i, ?_, rfl⟩
      change bK i ∈ L m
      rw [Module.Basis.extendOfIsLattice_apply]
      exact (b i).property
    · change c (bK.constr ℚ_[ℓ] (fun i => f n (bK i))) = c (f n)
      exact congrArg c (bK.ext fun i => bK.constr_basis ℚ_[ℓ] _ i)
  obtain ⟨F, _, s, hs, hF⟩ := hD.tendsto_subseq hfn
  have hFE : F ∈ X := X.closed_of_finiteDimensional.mem_of_tendsto hF
    (Eventually.of_forall fun n => ⟨f (s n), hf (s n), rfl⟩)
  obtain ⟨a, ha, rfl⟩ := hFE
  have hindex (i : ℕ) : ∀ᶠ n in atTop, i ≤ j (s n) :=
    eventually_atTop.2 ⟨i, fun n hn =>
      hn.trans ((hs.id_le n).trans ((Nat.le_add_left _ _).trans (hj _)))⟩
  have hsubset {x : V} (hx : x ∈ L m) : a x ∈ ⨅ n, L n := by
    rw [Submodule.mem_iInf]
    intro i
    have hlim := ((ContinuousLinearMap.apply ℚ_[ℓ] V x).continuous.tendsto (c a)).comp hF
    apply (isCompact_padicLattice (L i)).isClosed.mem_of_tendsto hlim
    filter_upwards [hindex i] with n hn
    apply hL hn
    change f (s n) x ∈ (L (j (s n)) : Set V)
    rw [← hmap (s n)]
    exact ⟨x, hx, rfl⟩
  have himage {y : V} (hy : y ∈ ⨅ n, L n) : y ∈ LinearMap.range a := by
    have hpre (n : ℕ) : ∃ x ∈ L m, f (s n) x = y := by
      have h : y ∈ (L (j (s n)) : Set V) := ((Submodule.mem_iInf L).mp hy) (j (s n))
      rwa [← hmap (s n)] at h
    choose x hx heq using hpre
    obtain ⟨z, _, t, ht, hz⟩ := (isCompact_padicLattice (L m)).tendsto_subseq hx
    have hlim := (isBoundedBilinearMap_apply (𝕜 := ℚ_[ℓ]) (E := V) (F := V)).continuous.tendsto
      (c a, z)
    have hcomp := hlim.comp ((hF.comp ht.tendsto_atTop).prodMk_nhds hz)
    have hconst : Tendsto (fun n => c (f (s (t n))) (x (t n))) atTop (𝓝 y) := by
      simpa only [c, LinearMap.coe_toContinuousLinearMap', heq] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => y) atTop (𝓝 y))
    exact ⟨z, tendsto_nhds_unique hcomp hconst⟩
  refine ⟨a, ha, le_antisymm ?_ (Submodule.span_le.mpr fun _ hy => himage hy)⟩
  rw [← Submodule.map_top, ← Submodule.IsLattice.span_eq_top (A := ℚ_[ℓ]) (M := L m),
    Submodule.map_span]
  exact Submodule.span_mono (by rintro _ ⟨x, hx, rfl⟩; exact hsubset hx)

end Langlands.AbelianVariety
