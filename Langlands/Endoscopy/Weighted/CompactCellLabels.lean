import Langlands.Endoscopy.Weighted.TwistedCellCounts
import Langlands.Endoscopy.Weighted.LocalChamberCells
import Langlands.Endoscopy.Weighted.LocalMassSupport
import Langlands.Endoscopy.Weighted.DistinguishedBase

/-! # Compact centralizer quotients on integral chamber cells -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open GroupScheme Nonstandard InvariantCut GMFamily MeasureTheory MulAction
open StableOrbit QuotientIntegration ActionOrbital Plancherel
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer
open scoped ValuativeRel RationalLie CategoryTheory.MonObj ENNReal
universe u v w x y
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 16000

namespace HeightBlock.ChamberCells
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a : Submodule ℝ E} {R : Finset E} {B : HeightBlock.{u,v,w} a}

/-- A finite multiplicity space for each cell and a factorization of its density. -/
structure Labels (A : B.ChamberCells R) where
  X : ∀ c, A.I c → Type w
  [finite : ∀ c j, Finite (X c j)]
  [nonempty : ∀ c j, Nonempty (X c j)]
  coeff : B.C → ℂ
  factor : ℝ
  pos : 0 < factor
  volume : ∀ c j, B.ν c (A.region c j) = (Nat.card (X c j) : ℝ≥0∞)
  density : ∀ c j, B.f c (A.sample c j) = coeff c * (factor : ℂ)

namespace Labels
attribute [instance] finite nonempty
variable {A : B.ChamberCells R} (D : A.Labels)

def point (a : Submodule ℝ E) (R : Finset E) (z : ℂ) :
    (ChamberCells.point.{u,v,w} a R z).Labels where
  X _ _ := PUnit
  coeff _ := z
  factor := 1
  pos := one_pos
  volume _ _ := by simp [ChamberCells.point, HeightBlock.point]
  density _ _ := by simp [ChamberCells.point, HeightBlock.point]

def product {C : HeightBlock.{u,x,y} a} {A' : C.ChamberCells R} (D' : A'.Labels)
    (hs : ∀ c, SFinite (C.ν c)) : (A.product A' hs).Labels where
  X c j := D.X c.1 j.1 × D'.X c.2 j.2
  coeff c := D.coeff c.1 * D'.coeff c.2
  factor := D.factor * D'.factor
  pos := mul_pos D.pos D'.pos
  volume c j := by
    have := hs c.2
    simp only [ChamberCells.product, HeightBlock.product, Measure.prod_prod, D.volume,
      D'.volume, Nat.card_prod, Nat.cast_mul]
  density c j := by
    simp only [ChamberCells.product, HeightBlock.product, D.density, D'.density, Complex.ofReal_mul]
    ring

def restrict {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] {b : Submodule ℝ E'} {S : Finset E'}
    (C : ChamberRestriction S b R a) (d : ℝ) : (A.restrict C d).Labels where
  X := D.X
  coeff := D.coeff
  factor := D.factor
  pos := D.pos
  volume := D.volume
  density := D.density

theorem mass (c : B.C) (j : A.I c) :
    A.mass c j = (Nat.card (D.X c j) : ℂ) * (D.coeff c * D.factor) := by
  rw [ChamberCells.mass, measureReal_def, D.volume, D.density, ENNReal.toReal_natCast,
    Complex.ofReal_natCast]

theorem residual {S : Type*} [AddCommGroup S] (i : B.C → S) (χ : AddChar S ℂ)
    (h : ∀ c, D.coeff c = χ (i c)) (b : ℂ) (q r : ℕ) (c : B.C) (j : A.I c) :
    A.residual i χ b q r c j = b * (q : ℂ) ^ r * D.factor * Nat.card (D.X c j) := by
  rw [ChamberCells.residual, D.mass, h]
  have he : χ (-i c) * χ (i c) = 1 := by rw [← χ.map_add_eq_mul, neg_add_cancel, χ.map_zero_eq_one]
  linear_combination (b * (q : ℂ) ^ r * (D.factor : ℂ) * Nat.card (D.X c j)) * he

end Labels
end HeightBlock.ChamberCells

namespace LieSumData.UnitCosets
variable {F : Type u} [Field F] {D : LieSumData F} {c : D.C} (P : D.UnitCosets c)

/-- The orbit of the largest compact subgroup on a chosen right coset. -/
abbrev CompactOrbit (g : D.G) :=
  P.T ⧸ (cosetStabilizer D.G (stabilizer D.G (D.point c)) P.K.toSubgroup g).subgroupOf P.T

theorem finite_compactOrbit (g : D.G) : Finite (P.CompactOrbit g) := by
  let H := stabilizer D.G (D.point c)
  let J := cosetStabilizer D.G H P.K.toSubgroup g
  have ho : IsOpen (J : Set H) := by
    have he : (J : Set H) = {h : H | g⁻¹ * (h : D.G) * g ∈ P.K} := by
      ext h
      change g⁻¹ * h.val * (g⁻¹)⁻¹ ∈ P.K ↔ _
      rw [inv_inv]
      rfl
    rw [he]
    exact P.K.isOpen.preimage (show Continuous (fun a : H => g⁻¹ * a.val * g) by fun_prop)
  have := Langlands.Haar.finiteIndex_subgroupOf_compact_open P.T J P.compactT ho
  exact inferInstanceAs (Finite (P.T ⧸ J.subgroupOf P.T))

variable {P}

theorem Normalized.volume {m : D.Measures} (h : P.Normalized m)
    (d : DoubleCoset.Quotient (stabilizer D.G (D.point c) : Set D.G) (P.K : Set D.G)) :
    m.ν c (compactOpenDoubleCoset _ P.K d) = (Nat.card (P.CompactOrbit d.out) : ℝ≥0∞) := by
  let := h.separated
  let := h.second
  have hd := mass_eq_index _ P.K (D.closed c) P.compact D.dg (m.dt c) (m.ν c) (m.compatible c)
    h.group P.T P.compactT P.maximal h.centralizer d.out
  rw [DoubleCoset.out_eq'] at hd
  exact hd

end LieSumData.UnitCosets

namespace LocalLieFamily
attribute [local instance] actualDescentPointTop descentPointGroup actualDescentLieTop
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)
    (x : RegularParameter π ρ S)

local notation "X₀" => U.family.data x

def halfDensity : ℝ := lieDiscriminantFactor F ((X₀).point (U.distinguished x))

theorem halfDensity_eq (c : (X₀).C) :
    U.halfDensity x = lieDiscriminantFactor F ((X₀).point c) := by
  obtain ⟨Z, hz, hr⟩ := x.property.1
  obtain ⟨A⟩ := OrdinaryChart.nonempty U (GeometricLie.weylUnitCentralizer _ C.P.toSplitPinning) x Z hz
  have hd := (algebraMap F (SeparableClosure F)).injective
    ((A.discriminant hr (U.distinguished x)).trans (A.discriminant hr c).symm)
  unfold halfDensity lieDiscriminantFactor
  rw [hd]

/-- Compact orbit labels for the actual integral cells. -/
def localLabels (χ : LeviClasses (U.y x) → ℂ) (hs : U.Standard) : (U.localCells x χ).Labels where
  X c j := (U.normalizedCosets x c hs).CompactOrbit j.val.out
  finite c j := (U.normalizedCosets x c hs).finite_compactOrbit j.val.out
  nonempty _ _ := inferInstance
  coeff := χ
  factor := U.halfDensity x
  pos := U.discriminantFactor_pos x _
  volume c j := (U.normalizedCosets_normalized x c hs).volume j.val
  density c j := by
    have h : orbitFunction (X₀).G ((X₀).point c) id
        (leftQuotientMap (stabilizer (X₀).G ((X₀).point c)) j.val.out) ∈ RationalLie.lattice C.B :=
      j.property
    rw [U.localBlock_density, U.halfDensity_eq x c]
    change _ * (_ * (RationalLie.lattice C.B).indicator (fun _ => (1 : ℂ))
      (orbitFunction (X₀).G ((X₀).point c) id
        (leftQuotientMap (stabilizer (X₀).G ((X₀).point c)) j.val.out))) = _
    rw [Set.indicator_of_mem h, mul_one]

def globalLabels {Δ : Type*} [Group Δ] [Finite Δ] {δ : UnramifiedQuotient F Δ}
    (h : InvariantCut ρ S) (f : Δ →* Γ) (d : ℕ) {B : LocalLevi δ (ρ.comp f) S}
    (W : LocalLieFamily B e) (b : RegularParameter δ (ρ.comp f) S) (χ : LeviClasses (W.y b) → ℂ)
    (hs : W.Standard) : (globalCells h f d W b χ).Labels :=
  (W.localLabels b χ hs).restrict (h.decompositionRestriction e f) d

end LocalLieFamily
end Langlands.Endoscopy.Weighted
