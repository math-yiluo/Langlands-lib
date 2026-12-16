import Langlands.Covering.KazhdanPatterson.KPUnitOrbitData

/-! # Chamber sums of complementary weighted unit integrals -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.KazhdanPatterson.KPLeviClass

open GeneralLinear (BlockShape)
open CharZeroLocalField (residueChar)
open Filter _root_.Topology
open scoped Classical

variable {r n : ℕ} {c : ℤ} {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {B : BlockShape r} {i : Fin B.length}
  {x y : B.Levi F}

/-- A single product from descent. The chamber factor uses the first grouping
and the orbital integrals use the complementary grouping. -/
structure UnitDescentTerm (n : ℕ) (c : ℤ) {B : BlockShape r} (i : Fin B.length) (y : B.Levi F) where
  D : Grouping B i
  E : Grouping B i
  comp : D.Complementary E
  coeff : ℂ
  a : D.Factors F
  z : D.Direction
  inj : ∀ j, Function.Injective (z j)
  T : ∀ j, UnitOrbitData n c (E.P j) (E.component y j)

namespace UnitDescentTerm
variable (S : UnitDescentTerm n c i y)

/-- Evaluate the chamber weight at the original element and the orbital
integrals at the perturbed element, with the same tuple of scalars. -/
def linear (x : B.Levi F) (b : relativeRoots B i n F) : ℂ :=
  S.coeff * (S.D.weight S.a S.z (translate B x b.val) *
    ∏ j, (S.T j).linear (S.E.component (translate B y b.val) j))

def covered (x : B.Levi F) : ℂ :=
  S.coeff * (S.D.weight S.a S.z (x ^ n) * ∏ j, (S.T j).covered)

variable [NeZero n]

theorem compare (ho : Odd n) (hn : n.Coprime (residueChar F))
    (hζ : (primitiveRoots n F).Nonempty) (h1 : KPMezoAssumptionOne n r c)
    (hx : KPPrimaryLevi B x) (hy : KPPrimaryLevi B y) :
    ∑' b, S.linear x b = S.covered x := by
  let f := fun b : relativeRoots B i n F =>
    ∏ j, (S.T j).linear (S.E.component (translate B y b.val) j)
  have h (u : S.D.Inner n F) : ∑' v : S.D.Outer n F, f (S.D.combine u v) =
      ∏ j, (S.T j).covered := by
    let b := fun k => (u (S.D.e.symm k).1).val (S.D.e.symm k).2
    have he := S.comp.unit_product ho hn hζ h1 hy S.T b
    simpa only [b, Grouping.outerTranslate_inner, f] using he
  unfold linear covered
  rw [tsum_mul_left, S.D.weighted_sum hζ h1 hx S.a S.z S.inj f h]

/-- A finite descent expansion at one parameter value, with no limit taken. -/
theorem compare_sum {Λ : Type*} [Fintype Λ] (s : Λ → UnitDescentTerm n c i y)
    (ho : Odd n) (hn : n.Coprime (residueChar F)) (hζ : (primitiveRoots n F).Nonempty)
    (h1 : KPMezoAssumptionOne n r c) (hx : KPPrimaryLevi B x) (hy : KPPrimaryLevi B y) :
    ∑' b, ∑ k, (s k).linear x b = ∑ k, (s k).covered x := by
  let : Fintype (rootsOfUnity n F) := Fintype.ofFinite _
  rw [tsum_fintype, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simpa only [tsum_fintype] using (s k).compare ho hn hζ h1 hx hy

end UnitDescentTerm

/-- Simultaneous descent for both values at a single scalar parameter. The
coefficient and the complementary orbital data are shared term by term. -/
def HasUnitDescent (n : ℕ) (c : ℤ) (i : Fin B.length) (x : B.Levi F) (t : Fˣ)
    (f : relativeRoots B i n F → ℂ) (g : ℂ) : Prop :=
  ∃ m : ℕ, ∃ s : Fin m → UnitDescentTerm n c i (scalarRay B t x),
    (∀ b, f b = ∑ k, (s k).linear x b) ∧ g = ∑ k, (s k).covered x

namespace HasUnitDescent
variable [NeZero n]

theorem compare (ho : Odd n) (hn : n.Coprime (residueChar F))
    (hζ : (primitiveRoots n F).Nonempty) (h1 : KPMezoAssumptionOne n r c)
    (hx : KPPrimaryLevi B x) {t : Fˣ} {f : relativeRoots B i n F → ℂ} {g : ℂ}
    (h : HasUnitDescent n c i x t f g) : ∑' b, f b = g := by
  obtain ⟨m,s,hf,hg⟩ := h
  rw [funext hf, hg]
  exact UnitDescentTerm.compare_sum s ho hn hζ h1 hx (scalarRay_primary B hx t)

variable {l : Filter Fˣ} {f : Fˣ → relativeRoots B i n F → ℂ} {g : Fˣ → ℂ}
  {U : relativeRoots B i n F → ℂ} {V : ℂ}

/-- Convergence on the linear side gives convergence on the covering side.
One only needs descent for parameters with separated power. -/
theorem tendsto (ho : Odd n) (hn : n.Coprime (residueChar F))
    (hζ : (primitiveRoots n F).Nonempty) (h1 : KPMezoAssumptionOne n r c)
    (hx : KPPrimaryLevi B x) (hl : l ≤ cofinite)
    (hd : ∀ᶠ t in l, Separated B (scalarRay B t x ^ n) → HasUnitDescent n c i x t (f t) (g t))
    (hf : ∀ b, Tendsto (fun t => f t b) l (𝓝 (U b))) :
    Tendsto g l (𝓝 (∑' b, U b)) := by
  let : Fintype (rootsOfUnity n F) := Fintype.ofFinite _
  rw [tsum_fintype]
  refine (tendsto_finsetSum Finset.univ (fun b _ => hf b)).congr' ?_
  filter_upwards [hd, (eventually_separated_pow B (n := n) x).filter_mono hl] with t ht hs
  simpa only [tsum_fintype] using (ht hs).compare ho hn hζ h1 hx

theorem compare_limits [l.NeBot] (ho : Odd n) (hn : n.Coprime (residueChar F))
    (hζ : (primitiveRoots n F).Nonempty) (h1 : KPMezoAssumptionOne n r c)
    (hx : KPPrimaryLevi B x) (hl : l ≤ cofinite)
    (hd : ∀ᶠ t in l, Separated B (scalarRay B t x ^ n) → HasUnitDescent n c i x t (f t) (g t))
    (hf : ∀ b, Tendsto (fun t => f t b) l (𝓝 (U b))) (hg : Tendsto g l (𝓝 V)) :
    ∑' b, U b = V :=
  tendsto_nhds_unique (tendsto ho hn hζ h1 hx hl hd hf) hg

end HasUnitDescent
end Langlands.KazhdanPatterson.KPLeviClass
