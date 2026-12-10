import Langlands.Algebra.CentralSimple.MaximalSubfieldConjugacyProof
import Langlands.HarmonicAnalysis.UnitConjugation.RegularCentralizerEta
import Langlands.HarmonicAnalysis.UnitConjugation.PowerShiftTestTransferStatement

/-! # Commutants of maximal subfields and of power shifts

A maximal subfield `T` of a central simple algebra `B` (with `[B : K] = [T : K]²`, `T / K`
separable) is its own commutant, and so is the image of a generator of `T`. On a finite product
of finite-dimensional algebras over infinite fields, an element commuting with the power shift
`(1 + Y)^r - 1` of `Y` commutes with `Y` as soon as the same holds for units; the units are
`x + c` for scalars `c` avoiding the spectrum of `x`. -/

noncomputable section

open scoped TensorProduct

namespace Langlands.HarmonicAnalysis.UnitConjugation

universe u

/-- **Self-centralization of a maximal subfield.** If `ι : T → B` embeds a separable field
extension `T / K` with `[B : K] = [T : K]²` in a central simple `K`-algebra `B`, every element of
`B` commuting with `ι(T)` lies in `ι(T)`. This is the case `K = E = F` of
`MaximalSubfieldConjugacyStatement`. -/
theorem mem_range_of_forall_commute {K B T : Type u} [Field K] [Ring B] [Algebra K B]
    [FiniteDimensional K B] [Algebra.IsCentral K B] [IsSimpleRing B] [Field T] [Algebra K T]
    [FiniteDimensional K T] [Algebra.IsSeparable K T]
    (h : Module.finrank K B = Module.finrank K T ^ 2) (ι : T →ₐ[K] B) (x : B)
    (hx : ∀ t, x * ι t = ι t * x) : x ∈ ι.range := by
  let f : K ⊗[K] T →ₐ[K] K ⊗[K] B :=
    (Algebra.TensorProduct.lid K B).symm.toAlgHom.comp
      (ι.comp (Algebra.TensorProduct.lid K T).toAlgHom)
  have : Nontrivial B := inferInstance
  have hι : Function.Injective ι := ι.toRingHom.injective
  have hf : Function.Injective f :=
    (Algebra.TensorProduct.lid K B).symm.injective.comp
      (hι.comp (Algebra.TensorProduct.lid K T).injective)
  have hfE : ∀ e : K, f ((1 : K) ⊗ₜ[K] algebraMap K T e) = (1 : K) ⊗ₜ[K] algebraMap K B e := by
    intro e
    simp only [f, AlgHom.comp_apply]
    simpa using Algebra.TensorProduct.tmul_one_eq_one_tmul (R := K) (A := K) (B := B) e
  have hcomm : ∀ y : K ⊗[K] T, (1 : K) ⊗ₜ[K] x * f y = f y * (1 : K) ⊗ₜ[K] x := by
    intro y
    change (Algebra.TensorProduct.lid K B).symm x *
        (Algebra.TensorProduct.lid K B).symm (ι (Algebra.TensorProduct.lid K T y)) =
      (Algebra.TensorProduct.lid K B).symm (ι (Algebra.TensorProduct.lid K T y)) *
        (Algebra.TensorProduct.lid K B).symm x
    rw [← map_mul, ← map_mul, hx]
  obtain ⟨y, hy⟩ :=
    (CentralSimple.maximalSubfieldConjugacy K K B T K h f f hf hf hfE hfE).2 _ hcomm
  refine ⟨Algebra.TensorProduct.lid K T y, ?_⟩
  have := congrArg (Algebra.TensorProduct.lid K B) hy
  simpa [f] using this

/-- An element commuting with the image of a generator of a maximal subfield lies in the image
of the subfield. -/
theorem mem_range_of_commute_generator {K B T : Type u} [Field K] [Ring B] [Algebra K B]
    [FiniteDimensional K B] [Algebra.IsCentral K B] [IsSimpleRing B] [Field T] [Algebra K T]
    [FiniteDimensional K T] [Algebra.IsSeparable K T]
    (h : Module.finrank K B = Module.finrank K T ^ 2) (ι : T →ₐ[K] B) {a : T}
    (ha : Algebra.adjoin K {a} = ⊤) (x : B) (hx : x * ι a = ι a * x) : x ∈ ι.range := by
  refine mem_range_of_forall_commute h ι x fun t => ?_
  have hle : Algebra.adjoin K {a} ≤ (Subalgebra.centralizer K {x}).comap ι := by
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    change ι a ∈ Subalgebra.centralizer K {x}
    rw [Subalgebra.mem_centralizer_iff]
    rintro g rfl
    exact hx
  have ht : t ∈ (Subalgebra.centralizer K {x}).comap ι := hle (ha ▸ Algebra.mem_top)
  change ι t ∈ Subalgebra.centralizer K {x} at ht
  rw [Subalgebra.mem_centralizer_iff] at ht
  exact ht x rfl

/-- On a finite product of finite-dimensional algebras over infinite fields, if `Y` and its power
shift have the same commuting units, every element commuting with the power shift commutes
with `Y`. -/
theorem commute_of_commute_powerShift {ι : Type*} [Fintype ι] {K C : ι → Type*}
    [∀ i, Field (K i)] [∀ i, Infinite (K i)] [∀ i, Ring (C i)] [∀ i, Algebra (K i) (C i)]
    [∀ i, FiniteDimensional (K i) (C i)] {r : ι → ℕ} {Y : ∀ i, C i}
    (hY : ∀ γ : (∀ i, C i)ˣ,
      Commute (γ : ∀ i, C i) Y ↔ Commute (γ : ∀ i, C i) (powerShift r Y))
    (x : ∀ i, C i) (hx : Commute x (powerShift r Y)) : Commute x Y := by
  choose c hc using fun i => exists_isUnit_add_algebraMap (K i) (x i)
  let s : ∀ i, C i := fun i => algebraMap (K i) (C i) (c i)
  have hs : ∀ Z : ∀ i, C i, Commute s Z := fun Z => by
    funext i
    exact Algebra.commutes (c i) (Z i)
  have hu : IsUnit (x + s) := Pi.isUnit_iff.mpr hc
  have h1 : Commute ((hu.unit : (∀ i, C i)ˣ) : ∀ i, C i) Y := by
    rw [hY, IsUnit.unit_spec]
    exact hx.add_left (hs _)
  rw [IsUnit.unit_spec] at h1
  have : x = (x + s) - s := (add_sub_cancel_right x s).symm
  rw [this]
  exact h1.sub_left (hs Y)

end Langlands.HarmonicAnalysis.UnitConjugation
