import Langlands.Endoscopy.EllipticSL2.RealProductHeckeComparison

/-! # Scalar changes of a principal lift and the complementary Hecke product -/

noncomputable section
open scoped QuadraticAlgebra Topology
open Langlands.Global

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {I : Type*} (r : I ↪ RealPlace K)
  {S : Finset (FinitePlace K)} {d : K}

def realScalars (a : Kˣ) (i : I) : ℝˣ := Units.map (embedding r i).toMonoidHom a

def finiteScalars (S : Finset (FinitePlace K)) (a : Kˣ) : Scalars S :=
  fun v => algebraMap K (FiniteCompletion K v.val) a.val

/-- Weak approximation for nonzero scalars with a joint finite-place constraint. -/
theorem dense_realScalars [Finite I] [Nonempty I] {b : Scalars S}
    {W : Set (Scalars S)} (hW : W ∈ 𝓝 b) :
    DenseRange fun a : {a : Kˣ // finiteScalars S a ∈ W} => realScalars r a.val := by
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨u, hu⟩
  let p : (I → ℝˣ) → I → ℝ := fun t i => (t i).val
  have hp : Topology.IsOpenEmbedding p :=
    Topology.IsOpenEmbedding.piMap (f := fun _ : I => (Units.val : ℝˣ → ℝ))
      fun _ => Units.isOpenEmbedding_val
  have ho := (hp.isOpenMap U hU).mem_nhds (Set.mem_image_of_mem p hu)
  obtain ⟨x, hx⟩ := (dense_mixed r S).mem_nhds (prod_mem_nhds ho hW)
  obtain ⟨t, ht, he⟩ := hx.1
  have e (i : I) : (t i).val = embedding r i x := congrFun he i
  obtain ⟨i⟩ := ‹Nonempty I›
  have hx0 : x ≠ 0 := (map_ne_zero (embedding r i)).mp ((e i) ▸ (t i).ne_zero)
  exact ⟨t, ht, ⟨Units.mk0 x hx0, hx.2⟩, funext fun j => Units.ext (e j).symm⟩

omit [NumberField K] in
theorem extendUnit_scalar {F : Type} [Field F] (f : K →+* F) (d : K) (a : Kˣ) :
    extendUnit f d (scalarUnits d a) = scalarUnits (f d) (Units.map f.toMonoidHom a) := by
  apply Units.ext
  change mapExtension f d (scalarUnits d a).val = _
  rw [scalarUnits_val, scalarUnits_val]
  ext <;> simp [mapExtension]

variable (ψ : HeckeCharacter K)

/-- Each positive real norm is also the norm of a real scalar. -/
theorem heckeReal_scalar_iff (i : I) [Fact (¬ IsSquare (radicands r d i))] :
    (∀ t : ℝˣ, heckeReal ψ r d i (scalarUnits _ t) = 1) ↔ heckeReal ψ r d i = 1 := by
  refine ⟨fun h => ?_, fun h t => by rw [h]; rfl⟩
  ext y : 1
  let e := radicands r d i
  have hy : normUnit e y ∈ (Units.map (Algebra.norm ℝ (S := Extension e))).range :=
    ⟨y, rfl⟩
  rw [real_norm_range, Units.mem_posSubgroup] at hy
  obtain ⟨s, hs⟩ := Real.isSquare_iff.mpr hy.le
  have hs0 : s ≠ 0 := by
    intro h0
    exact (normUnit e y).ne_zero (by rw [hs, h0, zero_mul])
  let t := Units.mk0 s hs0
  have he : normUnit e y = normUnit e (scalarUnits e t) := by
    apply Units.ext
    change (normUnit e y).val = Algebra.norm ℝ (scalarUnits e t).val
    rw [scalarUnits_val, Algebra.norm_algebraMap, QuadraticAlgebra.finrank_eq_two, pow_two]
    exact hs
  have he' := h t
  unfold heckeReal at he' ⊢
  simp only [MonoidHom.comp_apply] at he' ⊢
  dsimp only [e] at he
  rw [he]
  exact he'

variable [Fintype I] [∀ i, Fact (¬ IsSquare (radicands r d i))]

theorem heckeComplement_eq (x : (Extension d)ˣ) :
    heckeComplement ψ r x =
      (∏ i, heckeReal ψ r d i (extendUnit (embedding r i) d x))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  have h := hecke_product ψ r x
  rw [heckeReal_character] at h
  simp only [heckeReal_apply]
  exact h

theorem heckeComplement_mul (x y : (Extension d)ˣ) :
    heckeComplement ψ r (x * y) = heckeComplement ψ r x * heckeComplement ψ r y := by
  simp only [heckeComplement_eq, map_mul]
  rw [← mul_inv, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => map_mul (heckeReal ψ r d i) _ _

def heckeScalarProduct (d : K) (t : I → ℝˣ) : ℂˣ :=
  ∏ i, heckeReal ψ r d i (scalarUnits _ (t i))

theorem heckeComplement_scalar (a : Kˣ) :
    heckeComplement ψ r (scalarUnits d a) = (heckeScalarProduct r ψ d (realScalars r a))⁻¹ := by
  rw [heckeComplement_eq]
  simp only [extendUnit_scalar]
  rfl

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2

theorem continuous_heckeScalarProduct : Continuous (heckeScalarProduct r ψ d) := by
  apply continuous_finsetProd
  intro i _
  exact ((auxiliaryCharacter_smooth_iff _).mp (smoothHeckeReal ψ r d i)).comp
    ((scalarUnits_isClosedEmbedding _).continuous.comp (continuous_apply i))

theorem heckeComplement_trivial (h : ∀ i, heckeReal ψ r d i = 1) (x : (Extension d)ˣ) :
    heckeComplement ψ r x = 1 := by
  rw [heckeComplement_eq, inv_eq_one]
  exact Finset.prod_eq_one fun i _ => by rw [h]; rfl

/-- Invariance even on a single finite-place neighbourhood forces all selected
real norm pullbacks to be trivial. -/
theorem heckeComplement_window_iff [Nonempty I] {b : Scalars S}
    {W : Set (Scalars S)} (hW : W ∈ 𝓝 b) :
    (∀ a : Kˣ, finiteScalars S a ∈ W → heckeComplement ψ r (scalarUnits d a) = 1) ↔
      ∀ i, heckeReal ψ r d i = 1 := by
  classical
  refine ⟨fun h i => ?_, fun h _ _ => heckeComplement_trivial r ψ h _⟩
  have he : heckeScalarProduct r ψ d = fun _ => 1 := by
    apply (dense_realScalars r hW).equalizer (continuous_heckeScalarProduct r ψ) continuous_const
    funext a
    have ha := h a.val a.property
    rwa [heckeComplement_scalar, inv_eq_one] at ha
  apply (heckeReal_scalar_iff r ψ i).mp
  intro t
  let u : I → ℝˣ := fun j => if j = i then t else 1
  have hu := congrFun he u
  unfold heckeScalarProduct at hu
  rw [Finset.prod_eq_single i] at hu
  · simpa [u] using hu
  · intro j _ hji
    simp [u, hji]
  · simp

theorem heckeComplement_scalar_iff [Nonempty I] :
    (∀ a : Kˣ, heckeComplement ψ r (scalarUnits d a) = 1) ↔ ∀ i, heckeReal ψ r d i = 1 := by
  simpa using heckeComplement_window_iff (d := d) r ψ
    (S := ∅) (b := 0) (W := Set.univ) Filter.univ_mem

theorem heckeComplement_fibre_iff [Nonempty I] (x : (Extension d)ˣ) :
    (∀ y, hilbertMap d y = hilbertMap d x → heckeComplement ψ r y = heckeComplement ψ r x) ↔
      ∀ i, heckeReal ψ r d i = 1 := by
  constructor
  · intro h
    apply (heckeComplement_scalar_iff r ψ).mp
    intro a
    have he := h (x * scalarUnits d a) (by rw [map_mul, hilbertMap_scalarUnits, mul_one])
    rwa [heckeComplement_mul, mul_eq_left] at he
  · intro h y _
    rw [heckeComplement_trivial r ψ h, heckeComplement_trivial r ψ h]

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
