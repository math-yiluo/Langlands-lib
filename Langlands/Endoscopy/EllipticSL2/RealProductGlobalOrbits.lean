import Langlands.Endoscopy.EllipticSL2.RealProductGlobalRows

/-! # Measured singular interpolation on global norm-one points -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups
open MeasureTheory Langlands.Global Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
open Cone
attribute [local instance high] torusTopology
set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {I J X Y : Type*}
  (r : I ↪ RealPlace K) {S : Finset (FinitePlace K)} {d : K} {W : Set (Coordinates S)}
  (E : Y → Row d W → ℂ)

def index (u : Row d W) : globalSamples r S d W :=
  ⟨realPart r u, u.val, u.property.1, u.property.2, rfl⟩

/-- Couple a family of real orbital rows with factors at the finite places. -/
def coupled (R : X → globalSamples r S d W → ℂ) (x : X × Y) (u : Row d W) : ℂ :=
  E x.2 u * R x.1 (index r u)

def values (D : Y → X → ℂ) (x : X × Y) : ℂ := D x.2 x.1

theorem coupled_equiv_iff {X' : Type*} (e : X ≃ X')
    (R : X → globalSamples r S d W → ℂ) (R' : X' → globalSamples r S d W → ℂ)
    (D : Y → X → ℂ) (D' : Y → X' → ℂ) (w : globalSamples r S d W → ℂˣ)
    (hr : ∀ x v, R' (e x) v = R x v * (w v : ℂ)) (hv : ∀ y x, D' y (e x) = D y x) :
    Interpolates (coupled r E R') (values D') ↔ Interpolates (coupled r E R) (values D) := by
  let e' := Equiv.prodCongr e (Equiv.refl Y)
  have h : coupled r E R' ∘ e' = fun x u => coupled r E R x u * (w (index r u) : ℂ) := by
    funext x u
    change E x.2 u * R' (e x.1) (index r u) = _
    rw [hr, ← mul_assoc]
    rfl
  have h' : values D' ∘ e' = values D := funext fun x => hv x.2 x.1
  rw [← interpolates_equiv_iff e', h, h', interpolates_mul_units_iff]

theorem factor_unit_iff (c : Y → ℂ) (w : ℂˣ) :
    Interpolates E (fun y => c y * (w : ℂ)) ↔ Interpolates E c := by
  rw [Interpolates.iff_relations, Interpolates.iff_relations]
  simp only [← mul_assoc, ← Finset.sum_mul, mul_eq_zero, Units.ne_zero, or_false]

variable [Fintype I] [Nonempty I] [DecidableEq I] [Fintype J] [Fact (¬ IsSquare d)]
  [∀ i, Fact (¬ IsSquare (radicands r d i))] (hW : IsOpen W) (hE : FiniteContinuous E)
  {z : J → Points (radicands r d)} (hz : ∀ j i, (z j i).val.val.im = 0)
  (A : Measures hz) (hinj : Function.Injective z)
  [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i))) (L : I → ℂ) (t : I → ℝˣ)
  (p : Y → J → (I → Bool) → ℂ) (c : Y → J → ℂ)

include hW hE hinj in
theorem coupled_orbital_iff :
    Interpolates (coupled r E (pairedRows (globalSamples r S d W)
      (regular μ dt L t (globalSamples r S d W))))
      (values fun y => Sum.elim (orbitalSum hz A (p y)) (distribution z (c y))) ↔
      (∀ y, p y = weights hz A (factors μ dt L t) (c y)) ∧
        ∀ j, Interpolates E (fun y => c y j) := by
  let R := fun f (u : Row d W) => regular μ dt L t (globalSamples r S d W) f (index r u)
  have hT (f : I → groupTests) (u : Row d W) :
      R f u = ev (transfer μ dt L t f) (realPart r u) :=
    Finset.prod_congr rfl fun i _ =>
      (testTransfer_regular (μ i) (dt i) _ _ _ (realPart_regular r u i)).symm
  have he := paired_products_iff r hW E hE (transfer μ dt L t) z hinj c R hT
    (fun y => orbitalSum hz A (p y))
  simp_rw [transfer_distribution hz A μ dt L t] at he
  have hr : coupled r E (pairedRows (globalSamples r S d W) (regular μ dt L t _)) =
      fun x u => E x.2 u * Sum.elim (fun f => R f u) (fun g => ev g (realPart r u)) x.1 := by
    funext x u
    rcases x with ⟨f | g, y⟩ <;> rfl
  rw [hr]
  refine he.trans (and_congr_left' (forall_congr' fun y => ?_))
  exact funext_iff.symm.trans (orbitalSum_injective hz A hinj).eq_iff

variable {G P : I → Type} (D : ∀ i, Presentation (radicands r d i) (G i) (P i))
  (σ : globalSamples r S d W → ∀ i, P i) (b : J → ∀ i, P i)

include hW hE hinj in
theorem coupled_lifted_iff (O : (I → groupTests) → globalSamples r S d W → ℂ)
    (hσ : ∀ v, project D (σ v) = v.val) (hb : ∀ j, project D (b j) = z j)
    (ho : ∀ f v, O f v = regular μ dt L t _ f v * (weight D (σ v) : ℂ)) :
    Interpolates (coupled r E (liftedRows D O σ))
      (values fun y => liftedValues D (orbitalSum hz A (p y)) b (c y)) ↔
      (∀ y, p y = weights hz A (factors μ dt L t) (fun j => c y j * (weight D (b j) : ℂ))) ∧
        ∀ j, Interpolates E (fun y => c y j) := by
  let e := Equiv.sumCongr (Equiv.refl (I → groupTests)) (transport D)
  let c' := fun y j => c y j * (weight D (b j) : ℂ)
  refine (coupled_equiv_iff r E e (pairedRows _ (regular μ dt L t _)) _
    (fun y => Sum.elim (orbitalSum hz A (p y)) (distribution z (c' y))) _
    (fun v => weight D (σ v)) ?_ ?_).trans ?_
  · rintro (f | g) v
    · exact ho f v
    · change read D (transport D g) (σ v) = ev g v.val * _
      rw [read_transport, hσ]
  · rintro y (f | g)
    · rfl
    · change (∑ j, c y j * read D (transport D g) (b j)) = distribution z (c' y) g
      exact Finset.sum_congr rfl fun j _ => by
        rw [read_transport, hb, mul_comm (ev g (z j)), mul_assoc]
  · rw [coupled_orbital_iff r E hW hE hz A hinj μ dt L t p c']
    exact and_congr_right' (forall_congr' fun j => factor_unit_iff E (fun y => c y j) (weight D (b j)))

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
