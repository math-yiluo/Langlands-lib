import Langlands.Covering.KazhdanPatterson.KPLeviPowerSupport

/-! # Rational power fibers with primary support in each Levi block -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open JacquetLanglands BaseChange
open scoped Classical

variable {r n : ℕ} {c : ℤ} (B : BlockShape r) {F : Type*} [Field F]

/-- Rational classes in the ordered Levi product. -/
abbrev KPLeviClass (F : Type*) [Field F] :=
  ∀ i, ConjClasses (GeneralLinear (B.size i) F)

def KPLeviClass.mk (x : B.Levi F) : KPLeviClass B F := fun i => ConjClasses.mk (x i)

theorem KPLeviClass.mk_surjective : Function.Surjective (KPLeviClass.mk B (F := F)) := by
  intro D
  have h (i : Fin B.length) : ∃ x, ConjClasses.mk x = D i := Quotient.exists_rep (D i)
  choose x hx using h
  exact ⟨x, funext hx⟩

def KPLeviClass.power (n : ℕ) (D : KPLeviClass B F) : KPLeviClass B F :=
  fun i => kpClassPower n (D i)

/-- Primary support on the Levi only tests one block at a time. -/
def KPPrimaryLevi (x : B.Levi F) : Prop := ∀ i, KPPrimary (x i)

theorem KPMezoAssumptionOne.block (h1 : KPMezoAssumptionOne n r c) (i : Fin B.length) :
    KPMezoAssumptionOne n (B.size i) c := by
  have hi : B.size i ≤ r :=
    (Finset.single_le_sum (f := B.size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq
      B.sum_eq
  exact fun j hj hj' => h1 j hj (hj'.trans hi)

namespace KPPrimaryLevi
variable [CharZero F] [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
  (h1 : KPMezoAssumptionOne n r c) {x : B.Levi F}

/-- Choose an independent scalar root of unity on each block. -/
def powerClassEquiv (hx : KPPrimaryLevi B x) :
    (Fin B.length → rootsOfUnity n F) ≃ (∀ i, primaryPowerClassFiber n (x i ^ n)) :=
  Equiv.piCongrRight fun i => (hx i).powerClassEquiv (B.positive i) hζ (h1.block B i)

include hζ h1 in
theorem card_powerClass (hx : KPPrimaryLevi B x) :
    Nat.card (∀ i, primaryPowerClassFiber n (x i ^ n)) = n ^ B.length := by
  rw [Nat.card_pi]
  simp only [fun i => (hx i).card_powerClass (B.positive i) hζ (h1.block B i),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

include hζ h1 in
theorem tsum_powerClass (hx : KPPrimaryLevi B x) (f : KPLeviClass B F → ℂ)
    (hs : ∀ y, f (KPLeviClass.mk B y) ≠ 0 → KPPrimaryLevi B y) :
    ∑' D : KPLeviClass.power B n ⁻¹' {KPLeviClass.mk B (x ^ n)}, f D.val =
      ∑' a : Fin B.length → rootsOfUnity n F,
        f (KPLeviClass.mk B (B.blockScalarLevi F (fun i => (a i).val) * x)) := by
  let e : (∀ i, primaryPowerClassFiber n (x i ^ n)) →
      KPLeviClass.power B n ⁻¹' {KPLeviClass.mk B (x ^ n)} := fun D =>
    ⟨fun i => (D i).val.val, by
      apply funext
      intro i
      obtain ⟨y, hy, hp⟩ := (D i).val.property
      change kpClassPower n (D i).val.val = ConjClasses.mk (x i ^ n)
      rw [← hy]
      exact ConjClasses.mk_eq_mk_iff_isConj.mpr hp⟩
  have he : Function.Injective e := by
    intro D D' h
    exact funext fun i => Subtype.ext (Subtype.ext (congrFun (congrArg Subtype.val h) i))
  have hsurj : ∀ D, f D.val ≠ 0 → D ∈ Set.range e := by
    rintro ⟨D, hD⟩
    obtain ⟨y, rfl⟩ := KPLeviClass.mk_surjective B D
    intro hy
    have hp : KPLeviClass.power B n (KPLeviClass.mk B y) = KPLeviClass.mk B (x ^ n) := hD
    refine ⟨fun i => ⟨⟨ConjClasses.mk (y i), y i, rfl, ?_⟩, y i, rfl, hs y hy i⟩, rfl⟩
    exact ConjClasses.mk_eq_mk_iff_isConj.mp (congrFun hp i)
  rw [← he.tsum_eq (f := fun D => f D.val) hsurj]
  exact ((powerClassEquiv B hζ h1 hx).tsum_eq (fun D => f (e D).val)).symm

end KPPrimaryLevi

namespace KPTraceCoverData
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] [NeZero n] {hζ : (primitiveRoots n K).Nonempty}
  (C : KPTraceCoverData hζ r c)

theorem primaryLevi_good_iff (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c) (y : B.Levi K) :
    KPPrimaryLevi B y ∧ C.goodLevi B y ↔ ∃ x : B.Levi K, x ^ n = y ∧ KPPrimaryLevi B x := by
  rw [C.goodLevi_iff_pow B hr h1]
  constructor
  · rintro ⟨hy, x, rfl⟩
    have h (i : Fin B.length) : ∃ w : GeneralLinear (B.size i) K,
        w ^ n = x i ^ n ∧ KPPrimary w := by
      obtain ⟨w, hw, hm, _⟩ :=
        ((kpCharpolyPower_iff_gl_pow (h1.block B i) _).mpr ⟨x i, rfl⟩).exists_root
      exact ⟨w, hw, (hy i).of_mem hm⟩
    choose w hw hp using h
    exact ⟨w, funext hw, hp⟩
  · rintro ⟨x, rfl, hx⟩
    exact ⟨fun i => (hx i).pow n, x, rfl⟩

/-- Group the linear class sum by powers in the Levi. The comparison input
is an identity summed over the independent scalar translates of each primary root. -/
theorem hasSum_primaryLevi_of_power (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (f g : KPLeviClass B K → ℂ) {z : ℂ} (hf : HasSum f z)
    (hs : ∀ x, f (KPLeviClass.mk B x) ≠ 0 → KPPrimaryLevi B x)
    (ht : ∀ y, g (KPLeviClass.mk B y) ≠ 0 → KPPrimaryLevi B y ∧ C.goodLevi B y)
    (hm : ∀ x : B.Levi K, KPPrimaryLevi B x →
      ∑' a : Fin B.length → rootsOfUnity n K,
        f (KPLeviClass.mk B (B.blockScalarLevi K (fun i => (a i).val) * x)) =
        g (KPLeviClass.mk B (x ^ n))) :
    HasSum g z := by
  apply (hf.tsum_fiberwise (KPLeviClass.power B n)).congr_fun
  intro D
  obtain ⟨y, rfl⟩ := KPLeviClass.mk_surjective B D
  symm
  by_cases hy : ∃ x : B.Levi K, x ^ n = y ∧ KPPrimaryLevi B x
  · obtain ⟨x, rfl, hx⟩ := hy
    exact (hx.tsum_powerClass B hζ h1 f hs).trans (hm x hx)
  · have hzero : g (KPLeviClass.mk B y) = 0 := by
      by_contra h
      exact hy ((C.primaryLevi_good_iff B hr h1 y).mp (ht y h))
    rw [hzero]
    refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
    rintro ⟨D, hD⟩
    obtain ⟨x, rfl⟩ := KPLeviClass.mk_surjective B D
    by_contra hn
    have hc (i : Fin B.length) : IsConj (x i ^ n) (y i) :=
      ConjClasses.mk_eq_mk_iff_isConj.mp (congrFun
        (show KPLeviClass.power B n (KPLeviClass.mk B x) = KPLeviClass.mk B y from hD) i)
    choose u hu using fun i => isConj_iff.mp (hc i)
    apply hy
    refine ⟨fun i => u i * x i * (u i)⁻¹, funext fun i => ?_, fun i => (hs x hn i).conj (u i)⟩
    exact conj_pow.trans (hu i)

end KPTraceCoverData
end Langlands.KazhdanPatterson
