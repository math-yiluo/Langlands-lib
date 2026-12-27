import Langlands.Endoscopy.Weighted.ChamberCells
import Langlands.TraceFormula.CompactOpenOrbitalIntegral

/-! # Integral double cosets as chamber cells -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open GroupScheme Nonstandard InvariantCut GMFamily MeasureTheory MulAction
open StableOrbit QuotientIntegration ActionOrbital Plancherel
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer
open scoped ValuativeRel RealInnerProductSpace RationalLie CategoryTheory.MonObj
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 16000

namespace HeightBlock
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H : Subgroup G) (K : OpenSubgroup G)

/-- The double cosets whose standard representatives map into `S`. -/
abbrev CosetsIn (S : Set (LeftQuotient H)) :=
  {d : DoubleCoset.Quotient (H : Set G) (K : Set G) // leftQuotientMap H d.out ∈ S}

theorem finite_cosetsIn {S : Set (LeftQuotient H)} (hs : IsCompact S) :
    Finite (CosetsIn H K S) := by
  have cover : S ⊆ ⋃ d, compactOpenDoubleCoset H K d := by
    intro q _
    induction q using Quotient.inductionOn with
    | h g =>
      exact Set.mem_iUnion.mpr ⟨_, (leftQuotientMap_mem_compactOpenDoubleCoset H K g _).mpr rfl⟩
  obtain ⟨s, h⟩ := hs.elim_finite_subcover _ (isOpen_compactOpenDoubleCoset H K) cover
  suffices ∀ d : CosetsIn H K S, d.val ∈ s from
    Finite.of_injective (fun d => (⟨d.val, this d⟩ : ↥s)) (fun _ _ he =>
      Subtype.ext (congrArg (fun z : ↥s => z.val) he))
  intro d
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h d.property)
  obtain ⟨hi, he⟩ := Set.mem_iUnion.mp hi
  have hd := (leftQuotientMap_mem_compactOpenDoubleCoset H K d.val.out i).mp he
  rw [DoubleCoset.out_eq'] at hd
  exact hd.symm ▸ hi

theorem compact_coset (hk : IsCompact (K : Set G))
    (d : DoubleCoset.Quotient (H : Set G) (K : Set G)) :
    IsCompact (compactOpenDoubleCoset H K d) := by
  rw [← DoubleCoset.out_eq' d, compactOpenDoubleCoset_mk]
  exact hk.image ((leftQuotient_isOpenQuotientMap H).continuous.comp (continuous_const.mul continuous_id))

omit [IsTopologicalGroup G] in
theorem eq_on_coset {Y : Type*} (f : LeftQuotient H → Y)
    (hk : ∀ g k : G, k ∈ K → f (leftQuotientMap H (g * k)) = f (leftQuotientMap H g))
    (d : DoubleCoset.Quotient (H : Set G) (K : Set G)) {q : LeftQuotient H}
    (hq : q ∈ compactOpenDoubleCoset H K d) :
    f q = f (leftQuotientMap H d.out) := by
  rw [← DoubleCoset.out_eq' d, compactOpenDoubleCoset_mk] at hq
  obtain ⟨k, h, rfl⟩ := hq
  exact hk _ k h

end HeightBlock

namespace LocalLieFamily
attribute [local instance] actualDescentPointTop descentPointGroup actualDescentLieTop

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)
    (x : RegularParameter π ρ S)

local notation "X" => U.family.data x
local notation "R" => InvariantCut.relativeRoots e ρ Set.univ

/-- The compact open subgroup in the group of the local orbit data. -/
abbrev localCompact : OpenSubgroup (X).G :=
  ⟨C.B.integralPoints, C.B.isOpen_integralPoints_localField⟩

local notation "K₀" => U.localCompact x
local notation "H₀" c:max => stabilizer (LieSumData.G X) (LieSumData.point X c)

/-- The index set of the local cells is independent of the class character. -/
abbrev IntegralCosets (c : (X).C) :=
  HeightBlock.CosetsIn (H₀ c) K₀
    (orbitFunction (X).G ((X).point c) id ⁻¹' RationalLie.lattice C.B)

theorem finite_integralCosets (c : (X).C) : Finite (U.IntegralCosets x c) :=
  HeightBlock.finite_cosetsIn _ _ (RationalLie.compact_orbit_lattice C.B C.smooth
    ((X).point c) (U.closedOrbit x c))

private theorem orbit_unit_cell (c : (X).C)
    (d : DoubleCoset.Quotient ((H₀ c) : Set (X).G) (K₀ : Set (X).G))
    {t : LeftQuotient (H₀ c)} (ht : t ∈ compactOpenDoubleCoset (H₀ c) K₀ d) :
    orbitFunction (X).G ((X).point c) id t ∈ RationalLie.lattice C.B ↔
    orbitFunction (X).G ((X).point c) id (leftQuotientMap (H₀ c) d.out) ∈ RationalLie.lattice C.B := by
  apply Iff.of_eq
  refine HeightBlock.eq_on_coset (H₀ c) K₀
    (fun q => orbitFunction (X).G ((X).point c) id q ∈ RationalLie.lattice C.B) ?_ d ht
  intro g k hk
  let g' : rationalPoints C.G := g
  let k' : rationalPoints C.G := k
  let y : RationalLie.Space C.G := (X).point c
  have hk' : k' ∈ C.B.integralPoints := hk
  change ((g' * k')⁻¹ • y ∈ RationalLie.lattice C.B) =
    (g'⁻¹ • y ∈ RationalLie.lattice C.B)
  rw [mul_inv_rev, mul_smul, RationalLie.smul_mem_lattice C.B (C.B.integralPoints.inv_mem hk')]

theorem localBlock_density (χ : LeviClasses (U.y x) → ℂ) (c : (X).C)
    (t : LeftQuotient (H₀ c)) :
    (U.localBlock x χ).f c t =
      χ c * ((lieDiscriminantFactor F ((X).point c) : ℂ) *
        (RationalLie.lattice C.B).indicator (fun _ => (1 : ℂ))
          (orbitFunction (X).G ((X).point c) id t)) := by
  induction t using Quotient.inductionOn with
  | h g => rfl

/-- Cells in the measured local block, with the original quotient measure. -/
def localCells (χ : LeviClasses (U.y x) → ℂ) : (U.localBlock x χ).ChamberCells R where
  I := U.IntegralCosets x
  finite c := @Fintype.ofFinite _ (U.finite_integralCosets x c)
  region c i := compactOpenDoubleCoset (H₀ c) K₀ i.val
  sample c i := leftQuotientMap (H₀ c) i.val.out
  mem c i := (leftQuotientMap_mem_compactOpenDoubleCoset _ K₀ _ _).mpr (DoubleCoset.out_eq' _)
  measurable c i := (isOpen_compactOpenDoubleCoset (H₀ c) K₀ i.val).measurableSet
  disjoint c := by
    intro i j h
    exact pairwiseDisjoint_compactOpenDoubleCoset (H₀ c) K₀ (fun he => h (Subtype.ext he))
  volume c i := by
    have := leftQuotient_locallyCompactSpace (H₀ c)
    have := ((U.measures x).compatible c).regular
    change (U.measures x).ν c (compactOpenDoubleCoset (H₀ c) K₀ i.val) ≠ ⊤
    exact (HeightBlock.compact_coset (H₀ c) K₀
      C.B.isCompact_integralPoints_localField i.val).measure_ne_top
  cover c t ht := by
    let d := DoubleCoset.mk (H₀ c) (K₀).toSubgroup t.out
    have htd : t ∈ compactOpenDoubleCoset (H₀ c) K₀ d := by
      have h := (leftQuotientMap_mem_compactOpenDoubleCoset (H₀ c) K₀ t.out d).mpr rfl
      exact (Quotient.out_eq t) ▸ h
    refine ⟨⟨d, (U.orbit_unit_cell x c d htd).mp ?_⟩, htd⟩
    by_contra hn
    apply ht
    rw [U.localBlock_density, Set.indicator_of_notMem hn, mul_zero, mul_zero]
  density c i t ht := by
    have h := (U.orbit_unit_cell x c i.val ht).mpr i.property
    have h' : orbitFunction (X).G ((X).point c) id
        (leftQuotientMap (H₀ c) i.val.out) ∈ RationalLie.lattice C.B := i.property
    rw [U.localBlock_density, U.localBlock_density, Set.indicator_of_mem h, Set.indicator_of_mem h']
  differences c i t ht P Q := by
    refine (U.orbitDifference_out x c P Q t).trans (Eq.trans ?_
      (U.orbitDifference_out x c P Q (leftQuotientMap (H₀ c) i.val.out)).symm)
    refine HeightBlock.eq_on_coset (H₀ c) K₀ (U.orbitDifference x c P Q) ?_ i.val ht
    intro g k hk
    let g' : rationalPoints C.G := g
    let k' : rationalPoints C.G := k
    have hk' : k' ∈ C.B.integralPoints := hk
    change U.chamberHeight (C.chamberEquiv e) (g' * k') P.val -
      U.chamberHeight (C.chamberEquiv e) (g' * k') Q.val =
      U.chamberHeight (C.chamberEquiv e) g' P.val - U.chamberHeight (C.chamberEquiv e) g' Q.val
    have hh (Z : parabolics R (inside e ρ S)) :
        U.chamberHeight (C.chamberEquiv e) (g' * k') Z.val =
          U.chamberHeight (C.chamberEquiv e) g' Z.val := by
      rw [chamberHeight_apply, chamberHeight_apply]
      exact congrArg (fun y => insidePoint e ρ S (LeviHeight.lift C.P C.L ρ e U.height y))
        ((C.parabolics.chart (C.chamberEquiv e Z)).height_mul_of_mem_integralPoints g' hk')
    exact congrArg₂ (· - ·) (hh P) (hh Q)

theorem localCells_mass (χ : LeviClasses (U.y x) → ℂ) (c : (X).C) (i : U.IntegralCosets x c) :
    (U.localCells x χ).mass c i =
      (((U.measures x).ν c).real (compactOpenDoubleCoset (H₀ c) K₀ i.val) : ℂ) *
        (χ c * (lieDiscriminantFactor F ((X).point c) : ℂ)) := by
  have h : orbitFunction (X).G ((X).point c) id
      (leftQuotientMap (H₀ c) i.val.out) ∈ RationalLie.lattice C.B := i.property
  unfold HeightBlock.ChamberCells.mass
  rw [U.localBlock_density]
  change _ * (_ * (_ * (RationalLie.lattice C.B).indicator (fun _ => (1 : ℂ))
    (orbitFunction (X).G ((X).point c) id (leftQuotientMap (H₀ c) i.val.out)))) = _
  rw [Set.indicator_of_mem h, mul_one]
  rfl

def globalCells {Δ : Type*} [Group Δ] [Finite Δ] {δ : UnramifiedQuotient F Δ}
    (h : InvariantCut ρ S) (f : Δ →* Γ) (d : ℕ) {B : LocalLevi δ (ρ.comp f) S}
    (W : LocalLieFamily B e) (b : RegularParameter δ (ρ.comp f) S) (χ : LeviClasses (W.y b) → ℂ) :
    (W.globalBlock h f d b χ).ChamberCells R :=
  (W.localCells b χ).restrict (h.decompositionRestriction e f) d

end LocalLieFamily
end Langlands.Endoscopy.Weighted
