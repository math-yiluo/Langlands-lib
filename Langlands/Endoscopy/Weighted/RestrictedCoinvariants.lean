import Langlands.Endoscopy.Weighted.RestrictedOrbits
import Mathlib.Data.DFinsupp.BigOperators

/-! # Coinvariants of the restricted centralizer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LangSubgroup.OrbitFamily
open Filter
universe u t w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V : Type u} {G : V → Type u} [∀ i, Group (G i)]
  {S : ∀ i, LangSubgroup (G i)} {J : V → Type u} [∀ i, CommGroup (J i)] {I : V → Type t}
  (R : OrbitFamily S J I) (A : FrobeniusCentralizer R.center)

abbrev model (i : V) := (S i).integral.comap (R.place i).embed

/-- The adelic Frobenius acts coordinatewise, and on the centralizer the
integral Lang equation is required only at almost all places. -/
structure LocalAction where
  F : ∀ i, J i →* J i
  apply : ∀ t i, A.frob t i = F i (t i)
  lang : ∀ᶠ i in cofinite, ∀ z ∈ R.model i, ∃ b ∈ R.model i, z * F i b = b

namespace LocalAction
variable {R A} (P : R.LocalAction A)

def boundary (i : V) : J i →* J i := MonoidHom.id _ / P.F i

abbrev Local (i : V) := Additive (J i ⧸ (P.boundary i).range)

/-- The direct sum of all local coinvariants, written additively. -/
abbrev Classes := Π₀ i, P.Local i

def component (i : V) (a : J i) : P.Local i := Additive.ofMul (QuotientGroup.mk a)

theorem component_eq_zero (i : V) (z : J i) :
    P.component i z = 0 ↔ ∃ b, P.boundary i b = z :=
  QuotientGroup.eq_one_iff (N := (P.boundary i).range) z

theorem boundary_apply (t : R.center) (i : V) : A.boundary t i = P.boundary i (t i) := by
  change t i / A.frob t i = t i / P.F i (t i)
  rw [P.apply]

theorem integral_lift : ∀ᶠ i in cofinite, ∀ z ∈ R.model i,
    ∃ b ∈ R.model i, P.boundary i b = z := by
  filter_upwards [P.lang] with i hi
  intro z hz
  obtain ⟨b, hb, he⟩ := hi z hz
  exact ⟨b, hb, (eq_div_iff_mul_eq'.mpr he).symm⟩

theorem almost_zero (t : R.center) : ∀ᶠ i in cofinite, P.component i (t i) = 0 := by
  filter_upwards [P.integral_lift, t.property] with i hi hti
  obtain ⟨b, _, hb⟩ := hi _ hti
  exact (P.component_eq_zero _ _).mpr ⟨b, hb⟩

/-- Localization of an adele in the direct sum. -/
def coordinates (t : R.center) : P.Classes where
  toFun i := P.component i (t i)
  support' := by
    classical
    have h := eventually_cofinite.mp (P.almost_zero t)
    refine Trunc.mk ⟨h.toFinset.val, fun i => or_iff_not_imp_right.mpr fun hi => ?_⟩
    exact h.mem_toFinset.mpr hi

def proj : R.center →* Multiplicative P.Classes where
  toFun t := Multiplicative.ofAdd (P.coordinates t)
  map_one' := congrArg Multiplicative.ofAdd (show P.coordinates 1 = 0 from DFinsupp.ext fun _ => rfl)
  map_mul' x y := congrArg Multiplicative.ofAdd
    (show P.coordinates (x * y) = P.coordinates x + P.coordinates y from DFinsupp.ext fun _ => rfl)

theorem proj_surjective : Function.Surjective P.proj := by
  classical
  intro q
  let b (i : V) : J i := if q.toAdd i = 0 then 1 else (q.toAdd i).toMul.out
  have hb : ∀ᶠ i in cofinite, b i ∈ R.model i := by
    filter_upwards [q.toAdd.finite_support.eventually_cofinite_notMem] with i hi
    have hz : q.toAdd i = 0 := not_not.mp hi
    rw [show b i = 1 from ite_eq_left hz]
    exact Subgroup.one_mem _
  refine ⟨RestrictedProduct.mk b hb, ?_⟩
  apply Multiplicative.toAdd.injective
  apply DFinsupp.ext
  intro i
  change P.component i (b i) = q.toAdd i
  by_cases hi : q.toAdd i = 0
  · rw [show b i = 1 from ite_eq_left hi, hi]
    rfl
  · rw [show b i = (q.toAdd i).toMul.out from ite_eq_right hi]
    exact congrArg Additive.ofMul (QuotientGroup.out_eq' _)

theorem ker_proj : P.proj.ker = A.boundary.range := by
  apply Subgroup.ext
  intro a
  constructor
  · intro ha
    have hz (i : V) : P.component i (a i) = 0 :=
      congrArg (fun z : Multiplicative P.Classes => z.toAdd i) (MonoidHom.mem_ker.mp ha)
    have h (i : V) : ∃ b, P.boundary i b = a i ∧
        ((∀ z ∈ R.model i, ∃ t ∈ R.model i, P.boundary i t = z) → a i ∈ R.model i →
          b ∈ R.model i) := by
      by_cases hi : (∀ z ∈ R.model i, ∃ t ∈ R.model i, P.boundary i t = z) ∧ a i ∈ R.model i
      · obtain ⟨b, hb, he⟩ := hi.1 (a i) hi.2
        exact ⟨b, he, fun _ _ => hb⟩
      · obtain ⟨b, hb⟩ := (P.component_eq_zero i _).mp (hz i)
        exact ⟨b, hb, fun hl ha => (hi ⟨hl, ha⟩).elim⟩
    choose b he hb using h
    have hr : ∀ᶠ i in cofinite, b i ∈ R.model i := by
      filter_upwards [P.integral_lift, a.property] with i hi ha
      exact hb i hi ha
    refine ⟨RestrictedProduct.mk b hr, ?_⟩
    apply RestrictedProduct.ext
    intro i
    rw [P.boundary_apply]
    exact he i
  · rintro ⟨t, rfl⟩
    apply MonoidHom.mem_ker.mpr
    apply Multiplicative.toAdd.injective
    apply DFinsupp.ext
    intro i
    exact (P.component_eq_zero i _).mpr ⟨t i, (P.boundary_apply t i).symm⟩

/-- The local classes with finite support are precisely the adelic
coinvariants. -/
def equiv : (R.center ⧸ A.boundary.range) ≃* Multiplicative P.Classes :=
  (QuotientGroup.quotientMulEquivOfEq P.ker_proj.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ P.proj_surjective)

theorem inverse_frob (j : R.center) : P.coordinates (A.frob j)⁻¹ = -P.coordinates j := by
  have he : P.proj j = P.proj (A.frob j) := by
    rw [← MonoidHom.div_mem_ker_iff, P.ker_proj]
    exact ⟨j, rfl⟩
  have h : P.proj (A.frob j)⁻¹ = (P.proj j)⁻¹ := by rw [map_inv, he]
  exact congrArg Multiplicative.toAdd h

open scoped Classical
variable {B : Type w} [AddCommGroup B] (f : ∀ i, P.Local i →+ B)

/-- Sum the local invariants on an adele. -/
def total (a : R.center) : B := DFinsupp.sumAddHom f (P.coordinates a)

theorem obstruction (hex : A.principal.map P.proj =
    (AddMonoidHom.toMultiplicative (DFinsupp.sumAddHom f)).ker) (a j : R.center) :
    a / j ∈ A.principal ⊔ A.boundary.range ↔ P.total f a = P.total f j := by
  rw [← P.ker_proj, ← Subgroup.comap_map_eq, hex, Subgroup.mem_comap, map_div,
    MonoidHom.div_mem_ker_iff]
  rfl

theorem total_parameter (c : R.Members) (D : Finset V)
    (hout : ∀ i, i ∉ D → P.component i ((R.place i).twist (c.val i)) = 0) :
    P.total f (R.parameter c) = ∑ i ∈ D, f i (P.component i ((R.place i).twist (c.val i))) := by
  classical
  rw [total, DFinsupp.sumAddHom_apply]
  apply DFinsupp.sum_of_support_subset _ (fun i _ => map_zero (f i))
  intro i hi
  exact of_not_not (fun hn => DFinsupp.mem_support_iff.mp hi (hout i hn))

theorem match_inverse_frob (hex : A.principal.map P.proj =
    (AddMonoidHom.toMultiplicative (DFinsupp.sumAddHom f)).ker)
    (c : R.Members) (D : Finset V)
    (hout : ∀ i, i ∉ D → P.component i ((R.place i).twist (c.val i)) = 0) (j : R.center) :
    R.parameter c / (A.frob j)⁻¹ ∈ A.principal ⊔ A.boundary.range ↔
      ∑ i ∈ D, f i (P.component i ((R.place i).twist (c.val i))) = -P.total f j := by
  rw [P.obstruction f hex, P.total_parameter f c D hout, total, P.inverse_frob, map_neg]
  rfl

end LocalAction
end Langlands.Endoscopy.Weighted.LangSubgroup.OrbitFamily
