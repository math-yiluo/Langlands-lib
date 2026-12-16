import Langlands.Covering.KazhdanPatterson.KPLeviCoefficientVolume
import Langlands.Covering.KazhdanPatterson.KPLeviChamberComparison
import Langlands.Covering.KazhdanPatterson.KPSplitLeviComparison

/-! # Reduction of the Levi coefficient comparison to nonidentity unipotent orbits -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace Langlands.KazhdanPatterson
open GeneralLinear (BlockShape)
open Global KPLeviClass
open scoped Classical
attribute [local instance] trivialCoefficientAction

variable {r n : ℕ} {c : ℤ}

theorem KPLeviClass.unipotentOrbit_eq_one_iff (B : BlockShape r) {F : Type}
    [Field F] [CharZero F] (x : B.Levi F) :
    unipotentOrbit B x = {1} ↔ kpLeviSemisimple B x = x := by
  let u : B.Levi F := fun i => kpUnipotentPart (x i)
  have hu : kpLeviSemisimple B x * u = x := funext fun i => (kpJordan_factors (x i)).1
  constructor
  · intro h
    have hm : u ∈ unipotentOrbit B x := ⟨1, Commute.one_right _, by change 1 * u = u * 1; simp⟩
    rw [h, Set.mem_singleton_iff] at hm
    rwa [hm, mul_one] at hu
  · intro h
    have he : u = 1 := mul_left_cancel (hu.trans (h.symm.trans (mul_one _).symm))
    ext v
    constructor
    · rintro ⟨a, _, ha⟩
      change a * u = v * a at ha
      rw [he, mul_one] at ha
      exact Set.mem_singleton_iff.mpr (mul_right_cancel (ha.symm.trans (one_mul _).symm))
    · rintro (rfl : v = 1)
      exact ⟨1, Commute.one_right _, congrArg (1 * ·) he⟩

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty}

/-- Descent formulas for the two arithmetic coefficients and finite quotient
volume formulas in the semisimple case. -/
structure CoefficientDescent (C : KPTraceCoverData hζ r c) (B : BlockShape r)
    (S : Set (KTheory.NumberFieldPlace K)) (a b : KPLeviClass B K → ℂ) where
  u : Subgroup (AdelicGL K r) → Set (B.Levi K) → ℂ
  v : Subgroup C.datum.cocycle.Extension → Set (B.Levi K) → ℂ
  linear : ∀ x, a (KPLeviClass.mk B x) = if CoefficientSupport B S x then
    u (kpLeviCoefficientCentralizer B x) (unipotentOrbit B x) else 0
  cover : ∀ x, b (KPLeviClass.mk B x) = if CoefficientSupport B S x then
    v (C.coefficientCentralizer B x) (unipotentOrbit B x) else 0
  volumes : ∀ x, CoefficientSupport B S x → kpLeviSemisimple B x = x →
    let H := kpLeviCoefficientCentralizer B x
    C.CoefficientVolumes B x (u H {1}) (v (H.comap (kpNumberFieldAdelicProjection C.datum)) {1})

variable {C : KPTraceCoverData hζ r c} {B : BlockShape r} {S : Set (KTheory.NumberFieldPlace K)}
  {a b : KPLeviClass B K → ℂ} (D : C.CoefficientDescent B S a b)

namespace CoefficientDescent
local notation "P" => kpNumberFieldAdelicProjection C.datum

include D in
theorem support {x : B.Levi K} (ha : a (KPLeviClass.mk B x) ≠ 0) :
    CoefficientSupport B S x := by
  by_contra h
  exact ha ((D.linear x).trans (ite_eq_right h))

include D in
theorem support_cover {x : B.Levi K} (hb : b (KPLeviClass.mk B x) ≠ 0) :
    CoefficientSupport B S x := by
  by_contra h
  exact hb ((D.cover x).trans (ite_eq_right h))

theorem nonzero {x : B.Levi K} (ha : a (KPLeviClass.mk B x) ≠ 0) :
    D.u (kpLeviCoefficientCentralizer B x) (unipotentOrbit B x) ≠ 0 := by
  have hs := D.support ha
  rwa [D.linear, ite_eq_left hs] at ha

/-- Only compare coefficients on nonidentity unipotent orbits of centralizers
occurring on the support of the semisimple factor. -/
def NontrivialComparison : Prop :=
  ∀ x, CoefficientSupport B S x → unipotentOrbit B x ≠ {1} →
    let H := kpLeviCoefficientCentralizer B x
    D.u H (unipotentOrbit B x) = D.v (H.comap P) (unipotentOrbit B x)

theorem compare (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c) (hn : D.NontrivialComparison)
    {x : B.Levi K} (hx : KPPrimaryLevi B x) :
    a (KPLeviClass.mk B x) = b (KPLeviClass.mk B (x ^ n)) := by
  rw [D.linear, D.cover, coefficientSupport_pow_iff B S (NeZero.pos n) hx]
  split_ifs with hs
  · rw [C.coefficientCentralizer_pow B hr h1 hx, unipotentOrbit_pow B hζ h1 hx]
    by_cases ho : unipotentOrbit B x = {1}
    · rw [ho]
      exact C.coefficientVolumes_eq B hr h1 hx
        (D.volumes x hs ((unipotentOrbit_eq_one_iff B x).mp ho))
    · exact hn x hs ho
  · rfl

end CoefficientDescent

/-- Construct a split Levi term, restricting the orbital conditions to the
semisimple support and a nonzero descended linear coefficient. -/
def SplitLeviTerm.of_descent (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (hn : D.NontrivialComparison) (i : Fin B.length) (I : KPLeviClass B K → ℂ)
    (W : C.datum.cocycle.Extension → ℂ) (hw : C.LeviOrbitalWeight B W)
    (hsplit : ∀ x : B.Levi K, CoefficientSupport B S x →
      D.u (kpLeviCoefficientCentralizer B x) (unipotentOrbit B x) ≠ 0 →
      HasSplitMatch n x I (W (C.rationalLift (B.leviEmbedding K (x ^ n)))))
    (Ω : Set (AdelicGL K r)) (hΩ : IsCompact Ω)
    (hsupp : ∀ x : B.Levi K, CoefficientSupport B S x →
      D.u (kpLeviCoefficientCentralizer B x) (unipotentOrbit B x) ≠ 0 → I (KPLeviClass.mk B x) ≠ 0 →
      ∃ g ∈ Ω, g.val.charpoly = (AdelicGL.rational K r (B.leviEmbedding K (x ^ n))).val.charpoly) :
    C.SplitLeviTerm where
  B := B
  i := i
  a := a
  b := b
  I := I
  W := W
  covariance := hw
  primary := fun _ ha => (D.support ha).primary B S
  primary_pow := fun _ hb => (D.support_cover hb).primary B S
  coeff := fun _ hx => D.compare hr h1 hn hx
  split := fun x _ ha => hsplit x (D.support ha) (D.nonzero ha)
  Ω := Ω
  compact := hΩ
  support := fun x ha => hsupp x (D.support ha) (D.nonzero ha)

end KPTraceCoverData
end Langlands.KazhdanPatterson
