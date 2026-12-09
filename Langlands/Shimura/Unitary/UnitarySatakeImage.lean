import Langlands.Shimura.Unitary.UnitarySatakeImageStatement
import Langlands.Shimura.Unitary.UnitaryCartanLift
import Langlands.Shimura.Satake.CartanOrbitElimination
import Langlands.Shimura.Satake.ChartCartanDatum
import Langlands.Shimura.Satake.ChartSatakeWeyl

/-! # The twisted Weyl subspace in the image of the unitary Satake transform -/

noncomputable section

open NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzUnramified KottwitzUnramified.Satake SatakeAlgebra LevelHecke

variable {E K : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  {p : Langlands.Global.FinitePlace ℚ} {n : ℕ}
  {A : Type} [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {D : CentralSimpleUnitaryData E K A n} (c : UnramifiedChart D.toSecondKindInvolution p n)

local notation "Λ" => localCocharacters E K p n
local notation "Λ₀" => unitaryCocharacters E K p n

/-- Lift the triangular Cartan tests and apply orbit elimination. -/
theorem unitarySatakeImage (hp : IsUnramifiedAt p K) : UnitarySatakeImageStatement c hp := by
  intro P hP
  let hn : 0 < n := Nat.zero_lt_of_lt D.rank_gt_one
  let ν := chartValuation c hp hn
  let C := chartCartanDatum c hp hn
  let S := Set.range ((↑) : Λ₀ → Λ)
  let T := (unitaryChartValuation c hp).satake ℂ
  let i : AddMonoidAlgebra ℂ Λ₀ →ₐ[ℂ] AddMonoidAlgebra ℂ Λ :=
    unitaryCocharacterAlgebraInclusion
  let R := LinearMap.range (i.toLinearMap.comp T.toLinearMap)
  have supported (Q : AddMonoidAlgebra ℂ Λ₀) {l : Λ} (hl : (i Q).coeff l ≠ 0) : l ∈ S := by
    change Finsupp.mapDomain ((↑) : Λ₀ → Λ) Q.coeff l ≠ 0 at hl
    exact Finsupp.mem_range_of_mapDomain_ne_zero hl
  have dominant_translate (l : Λ) : ∃ s, weylAct s l ∈ C.D := by
    obtain ⟨s, hs⟩ := exists_smul_mem_dominant l
    exact ⟨s.1, hs⟩
  have triangular (m₀ : Λ) (hm₀ : m₀ ∈ C.D) (hm₀S : m₀ ∈ S) :
      ∃ Q ∈ R, HasTwistedCoefficients weylAct chartWeylFactor Q ∧ Q.coeff m₀ ≠ 0 ∧
        ∀ l, Q.coeff l ≠ 0 → l ∈ S ∧ C.le l m₀ := by
    obtain ⟨m, rfl⟩ := hm₀S
    let t := (c.cocharPoint m.1).1
    let hfin := finite_doubleCosets c hp m.1
    let Q := ν.satake ℂ (doubleCosetElement ℂ c.level t hfin)
    obtain ⟨a, ha⟩ := unitaryCartanLift c hp m
    have hQ : i (T a) = Q := ha
    refine ⟨Q, ⟨a, hQ⟩, chartSatakeWeyl c hp hn t hfin, ?_, ?_⟩
    · have hval : ν t = m.1 := C.val_t m.1 hm₀
      rw [← hval]
      exact ν.satake_doubleCosetElement_coeff_self_ne_zero ℂ t hfin
    · intro l hl
      obtain ⟨q, hq, hql⟩ := ν.exists_of_satake_doubleCosetElement_coeff_ne_zero ℂ t hfin hl
      refine ⟨supported (T a) (by rwa [hQ]), ?_⟩
      rw [← hql]
      exact C.le_of_mem m.1 hm₀ q hq
  obtain ⟨a, ha⟩ :=
    cartanOrbitElimination C weylAct chartWeylFactor dominant_translate S R triangular
      (i P) hP (fun l => supported P)
  have hi : Function.Injective i :=
    AddMonoidAlgebra.mapDomain_injective Subtype.val_injective
  exact ⟨a, hi (show i (T a) = i P from ha)⟩

end Langlands.Shimura.CentralSimpleUnitaryData
