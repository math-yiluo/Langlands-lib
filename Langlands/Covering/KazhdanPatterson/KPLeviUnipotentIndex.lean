import Langlands.Covering.KazhdanPatterson.KPLeviUnipotentComparison
import Langlands.Covering.KazhdanPatterson.KPUnipotentResultant

/-! Reduction of the central comparison to finitely many unipotent classes. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Global NumberField KPLeviClass
open scoped Classical
open private finite_class_divisors from Langlands.Covering.KazhdanPatterson.KPLeviCompactClasses
open private EllipticStar.shifted_unipotent from Langlands.Covering.KazhdanPatterson.KPUnipotentResultant
open private map_leviEmbedding from Langlands.Global.AdelicBlockParabolic
attribute [local instance] trivialCoefficientAction

variable {r n : ℕ} {c : ℤ} (B : BlockShape r)

namespace KPLeviClass
variable {F : Type} [Field F] [CharZero F]

/-- Nonidentity unipotent classes of the rational Levi, indexed without scalars. -/
def unipotentIndex (B : BlockShape r) (F : Type) [Field F] [CharZero F] :=
  {t : KPLeviClass B F // ∃ u, kpLeviSemisimple B u = 1 ∧ u ≠ 1 ∧ mk B u = t}

theorem unipotentPart_eq_self {u : B.Levi F} (hu : kpLeviSemisimple B u = 1) :
    (fun i => kpUnipotentPart (u i)) = u := by
  change (kpLeviSemisimple B u)⁻¹ * u = u
  rw [hu, inv_one, one_mul]

theorem mk_unipotent_pow [NeZero n] {u : B.Levi F} (hu : kpLeviSemisimple B u = 1) :
    mk B (u ^ n) = mk B u := by
  obtain ⟨g, -, he⟩ := kpLeviUnipotent_pow_conjugate B u n
  rw [unipotentPart_eq_self B hu] at he
  symm
  funext i
  apply ConjClasses.mk_eq_mk_iff_isConj.mpr
  exact isConj_iff.mpr ⟨g i, by rw [mul_inv_eq_iff_eq_mul]; exact congrFun he i⟩

instance : Finite (unipotentIndex B F) := by
  let p (i : Fin B.length) : Polynomial F := (Polynomial.X - 1) ^ B.size i
  have hp (i) : p i ≠ 0 := (Polynomial.monic_X_sub_C (1 : F)).pow (B.size i) |>.ne_zero |>
    fun h => by simpa only [map_one] using h
  apply Set.Finite.subset (Set.Finite.pi (fun i => finite_class_divisors (p i) (hp i) (B.size i)))
  rintro t ⟨u, hu, -, rfl⟩ i _
  refine ⟨u i, rfl, dvd_of_eq ?_⟩
  have hn := (kpJordan_factors (u i)).2.2
  rw [show kpUnipotentPart (u i) = u i from congrFun (unipotentPart_eq_self B hu) i] at hn
  simpa only [p, one_smul, map_one] using EllipticStar.shifted_unipotent (u i).val hn 1

namespace unipotentIndex
variable {B}

def rep (i : unipotentIndex B F) : B.Levi F := i.property.choose

theorem semisimple (i : unipotentIndex B F) : kpLeviSemisimple B i.rep = 1 :=
  i.property.choose_spec.1

theorem power [NeZero n] (i : unipotentIndex B F) : mk B (i.rep ^ n) = i.val :=
  (mk_unipotent_pow B i.semisimple).trans i.property.choose_spec.2.2

theorem injective [NeZero n] : Function.Injective (fun i : unipotentIndex B F =>
    mk B (i.rep ^ n)) := by
  intro i j h
  exact Subtype.ext (i.power.symm.trans (h.trans j.power))

end unipotentIndex
end KPLeviClass

variable {K : Type} [Field K] [NumberField K]

/-- A block scalar has full centralizer in the block norm-one group. -/
theorem kpLeviCoefficientCentralizer_scalar {x : B.Levi K} {z : Fin B.length → Kˣ}
    (hz : kpLeviSemisimple B x = B.blockScalarLevi K z) :
    kpLeviCoefficientCentralizer B x = kpLeviNormOne B K := by
  apply inf_eq_left.mpr
  intro g hg
  obtain ⟨y, rfl⟩ := kpLeviNormOne_le B K hg
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  rw [hz]
  let R := AdeleRing (𝓞 K) K
  change Commute (B.leviEmbedding R y) (Matrix.GeneralLinearGroup.map (algebraMap K R)
    (B.leviEmbedding K (B.blockScalarLevi K z)))
  rw [map_leviEmbedding, commute_map_iff (B.leviEmbedding_injective R)]
  funext i
  change Commute (y i) (Matrix.GeneralLinearGroup.map (algebraMap K R) (GeneralLinear.scalar (z i)))
  rw [GeneralLinear.scalar, Matrix.GeneralLinearGroup.map_scalar]
  exact (Matrix.GeneralLinearGroup.scalar_commute _ _).symm

namespace KPTraceCoverData.CoefficientDescent
variable [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {C : KPTraceCoverData hζ r c}
  {B} {S : Set (KTheory.NumberFieldPlace K)} {a b : KPLeviClass B K → ℂ}
  (D : C.CoefficientDescent B S a b)

include D in
/-- Removing the scalar semisimple factor preserves both descended coefficients,
with the covering coefficient evaluated at the power. -/
theorem strip_scalar (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    {x : B.Levi K} (hs : CoefficientSupport B S x) {z : Fin B.length → Kˣ}
    (hz : kpLeviSemisimple B x = B.blockScalarLevi K z) :
    let u := (kpLeviSemisimple B x)⁻¹ * x
    kpLeviSemisimple B u = 1 ∧ a (KPLeviClass.mk B x) = a (KPLeviClass.mk B u) ∧
      b (KPLeviClass.mk B (x ^ n)) = b (KPLeviClass.mk B u) := by
  let u := (kpLeviSemisimple B x)⁻¹ * x
  have hu : kpLeviSemisimple B u = 1 := by
    unfold u
    rw [hz, ← map_inv]
    have he : kpLeviSemisimple B (B.blockScalarLevi K z⁻¹ * x) =
        B.blockScalarLevi K z⁻¹ * kpLeviSemisimple B x :=
      funext fun i => kpSemisimplePart_scalar (x i) (z i)⁻¹
    rw [he, hz, map_inv, inv_mul_cancel]
  have hsu : CoefficientSupport B S u := by
    unfold CoefficientSupport
    rw [hu]
    refine ⟨fun i => (hs.1 i).of_mem (one_mem _), fun v _ i => ?_⟩
    simp only [Pi.one_apply, map_one]
    exact ⟨1, Subgroup.one_mem _, IsConj.refl _⟩
  have ho : unipotentOrbit B u = unipotentOrbit B x := by
    unfold unipotentOrbit
    rw [unipotentPart_eq_self B hu, hu, hz]
    ext v
    refine exists_congr fun g => and_congr_left' ?_
    exact iff_of_true (Commute.one_left _) (B.blockScalarLevi_commute K _ _)
  have he : kpLeviCoefficientCentralizer B u = kpLeviCoefficientCentralizer B x := by
    rw [kpLeviCoefficientCentralizer_scalar B hz,
      kpLeviCoefficientCentralizer_scalar B (z := 1) (by rw [hu, map_one])]
  have hx := hs.primary B S
  have hp := hsu.primary B S
  refine ⟨hu, ?_, ?_⟩
  · rw [D.linear, D.linear u, ite_eq_left hs, ite_eq_left hsu, he, ho]
  · rw [← mk_unipotent_pow B (n := n) hu, D.cover, D.cover (u ^ n),
      coefficientSupport_pow_iff B S (NeZero.pos n) hx,
      coefficientSupport_pow_iff B S (NeZero.pos n) hp, ite_eq_left hs, ite_eq_left hsu,
      C.coefficientCentralizer_pow B hr h1 hx, C.coefficientCentralizer_pow B hr h1 hp,
      unipotentOrbit_pow B hζ h1 hx, unipotentOrbit_pow B hζ h1 hp, he, ho]

/-- For a single block and scalar semisimple part it suffices to compare at the finite
set of nonidentity unipotent classes. -/
theorem nontrivialComparison_of_unipotent (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (hu : B.length = 1 → ∀ i : unipotentIndex B K, a i.val = b i.val)
    (hsmall : ∀ x, CoefficientSupport B S x → unipotentOrbit B x ≠ {1} →
      ¬(B.length = 1 ∧ ∃ z : Kˣ, kpLeviSemisimple B x = B.blockScalarLevi K (fun _ => z)) →
      let H := kpLeviCoefficientCentralizer B x
      D.u H (unipotentOrbit B x) = D.v (H.comap (kpNumberFieldAdelicProjection C.datum))
        (unipotentOrbit B x)) : D.NontrivialComparison := by
  intro x hs ho
  by_cases hc : B.length = 1 ∧ ∃ z : Kˣ, kpLeviSemisimple B x = B.blockScalarLevi K (fun _ => z)
  · obtain ⟨hb, z, hz⟩ := hc
    obtain ⟨hsu, ha, hcov⟩ := D.strip_scalar hr h1 hs hz
    let u := (kpLeviSemisimple B x)⁻¹ * x
    have hne : u ≠ 1 := fun h => ho ((unipotentOrbit_eq_one_iff B x).mpr
      (inv_mul_eq_one.mp h))
    let i : unipotentIndex B K := ⟨_, u, hsu, hne, rfl⟩
    have h := ha.trans ((hu hb i).trans hcov.symm)
    have hx := hs.primary B S
    rw [D.linear, D.cover, coefficientSupport_pow_iff B S (NeZero.pos n) hx,
      ite_eq_left hs, ite_eq_left hs, C.coefficientCentralizer_pow B hr h1 hx,
      unipotentOrbit_pow B hζ h1 hx] at h
    exact h
  · exact hsmall x hs ho hc

end KPTraceCoverData.CoefficientDescent
end Langlands.KazhdanPatterson
