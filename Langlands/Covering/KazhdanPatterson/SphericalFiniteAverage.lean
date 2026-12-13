import Langlands.Covering.KazhdanPatterson.SphericalConvolution

/-! # Finite averages over a subgroup at a normal level -/

noncomputable section

namespace Langlands.KazhdanPatterson

variable {G : Type*} [Group G] (P U : Subgroup G) [U.FiniteIndex]

local notation "Q" => P ⧸ Subgroup.subgroupOf U P

/-- Average on the subgroup `P` using fixed representatives modulo `U`.
The level matters only through its intersection with `P`. -/
def sphericalFiniteAverage : (G → ℂ) →ₗ[ℂ] ℂ where
  toFun f := (Nat.card (Q) : ℂ)⁻¹ * ∑ᶠ x : Q, f x.out.val
  map_add' f g := by
    let : Fintype (Q) := Fintype.ofFinite _
    simp only [Pi.add_apply, finsum_eq_sum_of_fintype, Finset.sum_add_distrib, mul_add]
  map_smul' c f := by
    let : Fintype (Q) := Fintype.ofFinite _
    simp only [Pi.smul_apply, finsum_eq_sum_of_fintype, RingHom.id_apply,
      smul_eq_mul, ← Finset.mul_sum, mul_left_comm]

namespace sphericalFiniteAverage

lemma const (c : ℂ) : sphericalFiniteAverage P U (fun _ => c) = c := by
  let : Fintype (Q) := Fintype.ofFinite _
  have h : (Fintype.card (Q) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [sphericalFiniteAverage, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card,
    nsmul_eq_mul, h]

lemma one : sphericalFiniteAverage P U 1 = 1 := const P U 1

lemma congr {f g : G → ℂ} (h : ∀ p ∈ P, f p = g p) :
    sphericalFiniteAverage P U f = sphericalFiniteAverage P U g := by
  let : Fintype (Q) := Fintype.ofFinite _
  simp only [sphericalFiniteAverage, LinearMap.coe_mk, AddHom.coe_mk, finsum_eq_sum_of_fintype]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun x _ => h _ x.out.property)

variable [hU : U.Normal]

/-- Reindex by a two-sided translation that carries the subgroup into itself. -/
lemma reindex (f : G → ℂ) (hf : ∀ a b : G, a⁻¹ * b ∈ U → f a = f b)
    (g h : G) (ht : ∀ p ∈ P, g * p * h ∈ P) :
    sphericalFiniteAverage P U (fun p => f (g * p * h)) = sphericalFiniteAverage P U f := by
  let : Fintype (Q) := Fintype.ofFinite _
  let t (x : Q) : P := ⟨g * x.out.val * h, ht _ x.out.property⟩
  let T (x : Q) := (QuotientGroup.mk (t x) : Q)
  have hi : Function.Injective T := by
    intro x y he
    have hx : (g * x.out.val * h)⁻¹ * (g * y.out.val * h) ∈ U := by
      change (t x)⁻¹ * t y ∈ U.subgroupOf P
      exact QuotientGroup.eq.mp he
    have hy := hU.conj_mem _ hx h
    have hz : x.out.val⁻¹ * y.out.val ∈ U := by simpa [mul_assoc] using hy
    have : (QuotientGroup.mk x.out : Q) = QuotientGroup.mk y.out := QuotientGroup.eq.mpr hz
    simpa only [QuotientGroup.out_eq'] using this
  let e : (Q) ≃ (Q) := Equiv.ofBijective T (⟨hi, Finite.surjective_of_injective hi⟩)
  simp only [sphericalFiniteAverage, LinearMap.coe_mk, AddHom.coe_mk, finsum_eq_sum_of_fintype]
  congr 1
  refine Fintype.sum_equiv e _ _ fun x => hf _ _ ?_
  have he : (QuotientGroup.mk (t x) : Q) = QuotientGroup.mk (e x).out :=
    (QuotientGroup.out_eq' (e x)).symm
  change (t x)⁻¹ * (e x).out ∈ U.subgroupOf P
  exact QuotientGroup.eq.mp he

lemma right_mul (f : G → ℂ) (hf : ∀ a b : G, a⁻¹ * b ∈ U → f a = f b)
    (h : G) (hh : h ∈ P) :
    sphericalFiniteAverage P U (fun p => f (p * h)) = sphericalFiniteAverage P U f := by
  simpa only [one_mul] using reindex P U f hf 1 h fun p hp => by
    rw [one_mul]; exact P.mul_mem hp hh

lemma left_mul (f : G → ℂ) (hf : ∀ a b : G, a⁻¹ * b ∈ U → f a = f b)
    (g : G) (hg : g ∈ P) :
    sphericalFiniteAverage P U (fun p => f (g * p)) = sphericalFiniteAverage P U f := by
  simpa only [mul_one] using reindex P U f hf g 1 fun p hp => by
    rw [mul_one]; exact P.mul_mem hg hp

lemma conj [hP : P.Normal] (f : G → ℂ) (hf : ∀ a b : G, a⁻¹ * b ∈ U → f a = f b)
    (g : G) : sphericalFiniteAverage P U (fun p => f (g⁻¹ * p * g)) = sphericalFiniteAverage P U f :=
  reindex P U f hf g⁻¹ g fun p hp => hP.conj_mem' p hp g

/-- The averaged function is constant on fibers of a homomorphism with kernel `P`. -/
lemma fiber {D : Type*} [Group D] (ρ : G →* D) (hP : P = ρ.ker)
    (f : G → ℂ) (hf : ∀ a b : G, a⁻¹ * b ∈ U → f a = f b)
    {k l : G} (h : ρ k = ρ l) :
    sphericalFiniteAverage P U (fun p => f (p * k)) =
      sphericalFiniteAverage P U (fun p => f (p * l)) := by
  have hk : k * l⁻¹ ∈ P := by rw [hP, MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  have he (a b : G) (hab : a⁻¹ * b ∈ U) : f (a * l) = f (b * l) := by
    apply hf
    simpa [mul_assoc] using hU.conj_mem' _ hab l
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using
    right_mul P U (fun p => f (p * l)) he (k * l⁻¹) hk

/-- The average retains any left symmetry of the function when `P` is normal. -/
lemma left_symmetry [P.Normal] (f : G → ℂ) (hf : ∀ a b : G, a⁻¹ * b ∈ U → f a = f b)
    (g : G) (hg : ∀ x, f (g * x) = f x) (k : G) :
    sphericalFiniteAverage P U (fun p => f (p * (g * k))) =
      sphericalFiniteAverage P U (fun p => f (p * k)) := by
  have he (a b : G) (hab : a⁻¹ * b ∈ U) : f (a * k) = f (b * k) := by
    apply hf
    simpa [mul_assoc] using hU.conj_mem' _ hab k
  refine Eq.trans ?_ (conj P U (fun p => f (p * k)) he g)
  apply congr
  intro p _
  simpa only [← mul_assoc, mul_inv_cancel, one_mul] using hg (g⁻¹ * p * g * k)

end sphericalFiniteAverage

end Langlands.KazhdanPatterson
