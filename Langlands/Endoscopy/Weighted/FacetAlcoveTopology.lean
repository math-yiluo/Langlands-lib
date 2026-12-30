import Langlands.Endoscopy.Weighted.FacetAlcoveLattice
import Langlands.Endoscopy.Weighted.FacetKernelOpenProof
import Langlands.Endoscopy.Weighted.FacetFixerOpenCompact
import Langlands.Endoscopy.Weighted.FacetFixesRationalProof
import Langlands.Geometry.Building.SplitTorusValuation
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Basic

/-! # Compact openness of the pointwise alcove fixer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {I R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {t : Transport R k} {v w : ToralPoint D ℚ}

attribute [local instance] fixerTopology
private local instance : Fintype R := Fintype.ofFinite R

namespace Chart.Coordinates

variable (f : C.Coordinates)

/-- A scalar of integral order shifts rational lattice depth by that order. -/
theorem smul_mem_lattice_of_order {d e : ℚ} (a : Fˣ)
    (h : e - d ≤ ((Plancherel.fieldOrderUnits F a).toAdd : ℚ))
    {X : RationalLie.Space C.G} (hX : X ∈ f.lattice v d) :
    (a : F) • X ∈ f.lattice v e := by
  rw [← f.splitBound_iff] at hX ⊢
  have he : (GeometricLie.extend (SeparableClosure F) C.G ((a : F) • X)).val =
      algebraMap F (SeparableClosure F) (a : F) •
        (GeometricLie.extend (SeparableClosure F) C.G X).val := by
    exact (lieKernelMapLinear C.G (Algebra.ofId F (SeparableClosure F))).map_smulₛₗ (a : F) X
  rw [he]
  refine FixesRational.splitBound_smul C v _ ?_ hX
  rw [LocalField.algebraicExtensionAddValuation_base_unit, WithTop.coe_le_coe]
  exact_mod_cast h

/-- On a common alcove the lattices in every rational depth differ by at
most one step of the base value group. -/
theorem lattice_le_of_sameAlcove (hC : C.Realizes t) (hv : t.Position v)
    (hw : t.Position w) (h : t.SameAlcove v w) (d : ℚ) :
    f.lattice v d ≤ f.lattice w (d - 1) := by
  let n : ℤ := ⌊-d⌋ + 1
  have hpos : 0 < d + n := by
    dsimp only [n]
    push_cast
    linarith [Int.lt_floor_add_one (-d)]
  have hle : d - 1 ≤ -(n : ℚ) := by
    dsimp only [n]
    push_cast
    linarith [Int.floor_le (-d)]
  let a := SplitTorusValuation.uniformizerUnit F ^ n
  have ha : (Plancherel.fieldOrderUnits F a).toAdd = n := by
    unfold a
    rw [map_zpow, toAdd_zpow,
      SplitTorusValuation.fieldOrderUnits_uniformizerUnit, smul_eq_mul, mul_one]
  intro X hX
  have h₁ : (a : F) • X ∈ f.lattice v (d + n) :=
    f.smul_mem_lattice_of_order a (by rw [ha]; linarith) hX
  have h₂ : (a : F) • X ∈ f.strict v 0 :=
    f.lattice_add_le_strict hpos (by rwa [zero_add])
  have h₃ := f.strict_le w 0 (f.strict_zero_le_of_sameAlcove hC hv hw h h₂)
  have h₄ : (↑(a⁻¹) : F) • (a : F) • X ∈ f.lattice w (d - 1) :=
    f.smul_mem_lattice_of_order a⁻¹ (by rw [map_inv, toAdd_inv, ha, Int.cast_neg, sub_zero]; exact hle) h₃
  rwa [← mul_smul, Units.inv_mul, one_smul] at h₄

end Chart.Coordinates

namespace FixerTopology

local notation "K" => SeparableClosure F
private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
private local instance : CompleteSpace F := LocalGalois.localNormedField_complete F
private local instance : NontriviallyNormedField K := spectralNorm.nontriviallyNormedField F K
private local instance : NormedAlgebra F K := spectralNorm.normedAlgebra F K

/-- An identity neighbourhood preserving all rational lattices for every
position of one alcove. -/
theorem exists_nhds_alcove (f : C.Coordinates) (hC : C.Realizes t) (hv : t.Position v) :
    ∃ U : Set (rationalPoints C.G), IsOpen U ∧ (1 : rationalPoints C.G) ∈ U ∧
      ∀ g ∈ U, ∀ w, t.Position w → t.SameAlcove v w →
        ∀ d, ∀ X ∈ f.lattice w d, g • X ∈ f.lattice w d := by
  obtain ⟨U, hU, h1U, hdiff⟩ := exists_nhds_diff C v (scale_pos (F := F) 2)
  refine ⟨U, hU, h1U, fun g hg w hw h d X hX => ?_⟩
  have hwv : t.SameAlcove w v := by
    intro H hH
    rw [segment_symm]
    exact h H hH
  have h₁ := f.lattice_le_of_sameAlcove hC hw hv hwv d hX
  have h₂ : g • X - X ∈ f.lattice v (d - 1 + 2) := by
    rw [← f.splitBound_iff] at h₁ ⊢
    rw [extend_sub, Chart.extend_smul]
    rw [splitBound_iff] at h₁ ⊢
    intro j
    rw [map_sub, Pi.sub_apply, scale_add, mul_comm (scale F (d - 1)) (scale F 2), mul_assoc]
    exact hdiff g hg _ (scale_nonneg (d - 1)) _ h₁ j
  have h₃ := f.lattice_le_of_sameAlcove hC hv hw h _ h₂
  rw [show d - 1 + 2 - 1 = d by ring] at h₃
  simpa only [sub_add_cancel] using (f.lattice w d).add_mem h₃ hX

end FixerTopology

namespace Chart

variable {W : Words I} {N : ℕ}

/-- The full pointwise fixer of the alcove of a position is open. -/
theorem isOpen_alcoveFixer (hN : WaldspurgerGood N (ringChar k)) (hD : Module.finrank ℤ D.X ≤ N)
    (hW : C.NormalizedBy W) (hC : C.Realizes t) (hv : t.Position v) (f : C.Coordinates) :
    IsOpen (C.alcoveFixer t v : Set (rationalPoints C.G)) := by
  let : IsTopologicalGroup (rationalPoints C.G) := rationalPoint_isTopologicalGroup F C.G
  obtain ⟨U, hU, h1U, hpres⟩ := FixerTopology.exists_nhds_alcove f hC hv
  have h1 : (1 : rationalPoints C.G) ∈ Inv.inv ⁻¹' U := by simpa using h1U
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
    (((FixerTopology.isOpen_fixer C v).inter (hU.inter (hU.preimage continuous_inv))).mem_nhds
      ⟨(C.fixer v).one_mem, h1U, h1⟩) ?_)
  rintro g ⟨hg, hgU, hiU⟩
  change g ∈ C.alcoveFixer t v
  simp only [alcoveFixer, Subgroup.mem_iInf]
  rintro w ⟨hw, h⟩
  refine (FixesRational.fixesRational hN hD hW hC hw g).mpr
    ⟨((C.fixes_iff v g).mp hg).1, fun d X => ?_⟩
  rw [f.splitBound_iff, f.splitBound_iff]
  exact ⟨fun hX => by simpa only [inv_smul_smul] using hpres g⁻¹ hiU w hw h d _ hX,
    hpres g hgU w hw h d X⟩

/-- For a regular position the pointwise fixer is compact, being closed in
the compact fixer of the position itself. -/
theorem isCompact_alcoveFixer (hN : WaldspurgerGood N (ringChar k)) (hD : Module.finrank ℤ D.X ≤ N)
    (hW : C.NormalizedBy W) (hC : C.Realizes t) (hv : t.Regular v) (f : C.Coordinates) :
    IsCompact (C.alcoveFixer t v : Set (rationalPoints C.G)) := by
  let : IsTopologicalGroup (rationalPoints C.G) := rationalPoint_isTopologicalGroup F C.G
  have hself : t.SameAlcove v v := by
    rintro H hH ⟨z, hz, hzH⟩
    rw [segment_same, Set.mem_singleton_iff] at hz
    exact hv.2 H hH (hz ▸ hzH)
  apply (fullFixerTopology hN hD hW hC hv.1).2.of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ (isOpen_alcoveFixer hN hD hW hC hv.1 f))
  exact show C.alcoveFixer t v ≤ C.fixer v from iInf₂_le v ⟨hv.1, hself⟩

/-- The compact open pointwise fixer used to form the alcove convolution corner. -/
def compactOpenAlcoveFixer (hN : WaldspurgerGood N (ringChar k)) (hD : Module.finrank ℤ D.X ≤ N)
    (hW : C.NormalizedBy W) (hC : C.Realizes t) (hv : t.Regular v) (f : C.Coordinates) :
    HarishChandraSchwartz.CompactOpenSubgroup (rationalPoints C.G) :=
  ⟨⟨C.alcoveFixer t v, isOpen_alcoveFixer hN hD hW hC hv.1 f⟩,
    isCompact_alcoveFixer hN hD hW hC hv f⟩

@[simp] theorem compactOpenAlcoveFixer_toSubgroup (hN : WaldspurgerGood N (ringChar k))
    (hD : Module.finrank ℤ D.X ≤ N) (hW : C.NormalizedBy W) (hC : C.Realizes t)
    (hv : t.Regular v) (f : C.Coordinates) :
    (compactOpenAlcoveFixer hN hD hW hC hv f).val.toSubgroup = C.alcoveFixer t v := rfl

end Chart
end Langlands.Endoscopy.Weighted.Facet
