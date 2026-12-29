import Langlands.GroupScheme.KottwitzRankSignHilbertStatement
import Langlands.KTheory.NumberFieldHilbertProductProof
import Mathlib.Algebra.FiniteSupport.Basic

/-! # Reciprocity for the relative sign of two diagonals -/

noncomputable section
open NumberField IsDedekindDomain
open scoped Classical

universe u
namespace Langlands.GroupScheme.KottwitzHilbert

variable {F : Type u} [Field F] [NumberField F]

omit [NumberField F] in
lemma sign_cast (z : rootsOfUnity 2 F) : ((sign z : ℤ) : F) = (z.val : F) := by
  have hz : (z.val : F) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).mp z.property, Units.val_one]
  by_cases h : z = 1
  · simp [sign, h]
  · have h' : (z.val : F) ≠ 1 := fun e => h (Subtype.ext (Units.ext e))
    simp [sign, h, (sq_eq_one_iff.mp hz).resolve_left h']

private def signHom (F : Type u) [Field F] [NumberField F] : rootsOfUnity 2 F →* ℤˣ where
  toFun := sign
  map_one' := by simp [sign]
  map_mul' z y := by
    apply Units.ext
    apply Int.cast_injective (α := F)
    rw [Units.val_mul, Int.cast_mul, sign_cast, sign_cast, sign_cast]
    rfl

/-- The quadratic Hilbert symbol at a real place, read as a sign. -/
def real (w : {w : InfinitePlace F // w.IsReal}) (a b : Fˣ) : ℤˣ :=
  sign (KTheory.infiniteHilbertSymbol (twoRoots F) w.val a b)

private def ProductLaw (f : HeightOneSpectrum (𝓞 F) → ℤˣ)
    (r : {w : InfinitePlace F // w.IsReal} → ℤˣ) : Prop :=
  Function.HasFiniteMulSupport f ∧ (∏ᶠ v, f v) * ∏ w, r w = 1

private theorem pair (a b : Fˣ) : ProductLaw (fun v => finite v a b) (fun w => real w a b) := by
  obtain ⟨hf, h⟩ := KTheory.numberFieldHilbertProduct (twoRoots F) a b
  have hi : (∏ w : InfinitePlace F, KTheory.infiniteHilbertSymbol (twoRoots F) w a b) =
      ∏ w : {w : InfinitePlace F // w.IsReal}, KTheory.infiniteHilbertSymbol (twoRoots F) w.1 a b := by
    rw [← Finset.prod_subtype (Finset.univ.filter InfinitePlace.IsReal) (by simp)
      (fun w => KTheory.infiniteHilbertSymbol (twoRoots F) w a b)]
    apply Eq.symm
    apply Finset.prod_subset (Finset.filter_subset _ _)
    intro w hw hw'
    exact KTheory.infiniteHilbertSymbol_of_isComplex _
      (InfinitePlace.not_isReal_iff_isComplex.mp (fun e => hw' (Finset.mem_filter.mpr ⟨hw, e⟩))) _ _
  rw [hi, mul_comm] at h
  replace h := congrArg (signHom F) h
  rw [map_mul, map_finprod _ hf, map_prod, map_one] at h
  exact ⟨hf.fun_comp (map_one (signHom F)), h⟩

private theorem one : ProductLaw (F := F) (fun _ => 1) (fun _ => 1) := by
  simp [ProductLaw, Function.HasFiniteMulSupport, Function.mulSupport]

private theorem ProductLaw.mul {f g : HeightOneSpectrum (𝓞 F) → ℤˣ}
    {r s : {w : InfinitePlace F // w.IsReal} → ℤˣ} (hf : ProductLaw f r) (hg : ProductLaw g s) :
    ProductLaw (fun v => f v * g v) (fun w => r w * s w) := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  rw [finprod_mul_distrib hf.1 hg.1, Finset.prod_mul_distrib, mul_mul_mul_comm, hf.2, hg.2, one_mul]

private theorem prodLaw {ι : Type*} {f : HeightOneSpectrum (𝓞 F) → ι → ℤˣ}
    {r : {w : InfinitePlace F // w.IsReal} → ι → ℤˣ}
    (s : Finset ι) (h : ∀ i, ProductLaw (fun v => f v i) (fun w => r w i)) :
    ProductLaw (fun v => ∏ i ∈ s, f v i) (fun w => ∏ i ∈ s, r w i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (one (F := F))
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

private theorem hasse_law {n : ℕ} (a : Fin n → F) :
    ProductLaw (fun v => hasse (finite v) a) (fun w => hasse (real w) a) := by
  unfold hasse
  apply prodLaw
  intro i
  apply prodLaw
  intro j
  by_cases hij : i < j
  · simp only [hij]
    exact pair _ _
  · simp only [hij]
    exact one

/-- The relative signs satisfy a product formula for any pair of global diagonals. -/
theorem product {m n : ℕ} (a : Fin m → F) (b : Fin n → F) :
    {v | relative (finite v) a b ≠ 1}.Finite ∧
    (∏ᶠ v, relative (finite v) a b) * ∏ w, relative (real w) a b = 1 := by
  change ProductLaw (fun v => relative (finite v) a b) (fun w => relative (real w) a b)
  unfold relative
  refine ProductLaw.mul (ProductLaw.mul ((hasse_law a).mul (hasse_law b)) ?_) ?_
  · apply prodLaw
    intro i
    apply prodLaw
    intro j
    exact pair _ _
  · apply prodLaw
    intro j
    exact pair _ _

end Langlands.GroupScheme.KottwitzHilbert
