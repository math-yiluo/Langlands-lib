import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitHeightLine
import Langlands.Covering.KazhdanPatterson.KPAdelicTorusLocalTopology
import Langlands.Covering.KazhdanPatterson.KPFactorizableTorusMaximalAbelianProof
import Langlands.Covering.KazhdanPatterson.KPTraceSplitRational
import Langlands.TraceFormula.TwistedOrbital
import Langlands.Global.NormOneIdeleClassCompact

noncomputable section
open Set
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Global Langlands.TraceFormula Langlands.Global.AdelicBlockDeterminantCharacter
  Langlands.Global.NormOneIdeleClass
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits diagonalMatrixUnits_val)

variable (F : Type) [Field F] [NumberField F]
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "Δ" => adelicDeterminantNormOneRational F 2
local notation "δ" => diagonalMatrixUnits (n := Fin 2) (Adeles F)
local notation "δ₀" => diagonalMatrixUnits (n := Fin 2) F
local notation "r₀" => kpTraceNormOneEmbedding F 2
local notation "v" => IdeleAbsoluteValue.full F

/-- The diagonal subgroup inside the determinant-norm-one matrix group. -/
def ordinaryDiagonal : Subgroup (↥N) := (δ).range.comap (N).subtype
local notation "Z" => ordinaryDiagonal F
local notation "Λ" => Subgroup.subgroupOf Δ Z

/-- Both diagonal entries are retained as idèles. -/
def diagonalIdeles : (Z) →* (Fin 2 → Ideles F) :=
  (kpDiagonalTorusEquiv (Adeles F) 2).symm.toMonoidHom.comp
    (((N).subtype.comp (Z).subtype).codRestrict (δ).range (fun x => x.property))

theorem diagonalIdeles_val (x : Z) : δ (diagonalIdeles F x) = x.val.val :=
  congrArg Subtype.val ((kpDiagonalTorusEquiv (Adeles F) 2).apply_symm_apply ⟨x.val.val,x.property⟩)

theorem diagonalIdeles_injective : Function.Injective (diagonalIdeles F) := by
  intro x y h
  exact Subtype.ext (Subtype.ext (by rw [← diagonalIdeles_val F x, ← diagonalIdeles_val F y, h]))

theorem diagonalIdeles_eq {x : Z} {u : Fin 2 → Ideles F} (hu : x.val.val = δ u) :
    diagonalIdeles F x = u := by
  apply (kpDiagonalTorusEquiv (Adeles F) 2).injective
  exact Subtype.ext ((diagonalIdeles_val F x).trans hu)

theorem continuous_diagonalIdeles : Continuous (diagonalIdeles F) :=
  (continuous_kpDiagonalTorusEquiv_symm (Adeles F) 2).comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun x : Z => x.property))

theorem ordinaryDiagonal_commute (x y : Z) : x * y = y * x :=
  diagonalIdeles_injective F (by rw [map_mul, map_mul, mul_comm])

/-- A rational split matrix, indexed by the ordered pair of eigenvalues. -/
def rationalDiagonal (s : Fin 2 → Fˣ) : Z :=
  ⟨r₀ (δ₀ s), ⟨fun i => diagonalUnits F (s i), (rational_diagonalMatrixUnits s).symm⟩⟩

theorem diagonalIdeles_rational (s : Fin 2 → Fˣ) :
    diagonalIdeles F (rationalDiagonal F s) = fun i => diagonalUnits F (s i) :=
  diagonalIdeles_eq F (rational_diagonalMatrixUnits s)

theorem rationalDiagonal_mem (s : Fin 2 → Fˣ) : rationalDiagonal F s ∈ Λ := ⟨δ₀ s, rfl⟩

theorem mem_rationalDiagonal_iff (x : Z) : x ∈ Λ ↔ ∃ s, rationalDiagonal F s = x := by
  constructor
  · rintro ⟨g,hg⟩
    have h : g ∈ (δ₀).range := by
      rw [mem_range_diagonalMatrixUnits_iff]
      intro i j hij
      have hu : AdelicGL.rational F 2 g ∈ (δ).range := hg.symm ▸ (show x.val.val ∈ (δ).range from x.property)
      have hz := (mem_range_diagonalMatrixUnits_iff _).mp hu i j hij
      rw [AdelicGL.rational_apply] at hz
      exact (algebraMap F (Adeles F)).injective (hz.trans (map_zero _).symm)
    obtain ⟨s,rfl⟩ := h
    exact ⟨s, Subtype.ext (Subtype.ext hg)⟩
  · rintro ⟨s,rfl⟩
    exact rationalDiagonal_mem F s

/-- The full adelic centralizer of a rational regular diagonal inside `N`. -/
theorem centralizer_rationalDiagonal (s : Fin 2 → Fˣ) (hs : Function.Injective s) :
    twistedCentralizer (MonoidHom.id _) (r₀ (δ₀ s)) = Z := by
  ext x
  rw [mem_twistedCentralizer, MonoidHom.id_apply, mul_assoc, inv_mul_eq_iff_eq_mul]
  constructor
  · intro h
    change x.val ∈ (δ).range
    rw [mem_range_diagonalMatrixUnits_iff]
    intro i j hij
    have he : ((AdelicGL.rational F 2 (δ₀ s)).val * x.val.val) i j =
        (x.val.val * (AdelicGL.rational F 2 (δ₀ s)).val) i j :=
      congrArg (fun g : N => g.val.val i j) h
    rw [rational_diagonalMatrixUnits, diagonalMatrixUnits_val, Matrix.diagonal_mul,
      Matrix.mul_diagonal, mul_comm (x.val.val i j)] at he
    have hne : (s i : F) - (s j : F) ≠ 0 := sub_ne_zero.mpr fun h' => hij (hs (Units.ext h'))
    have hu := (isUnit_iff_ne_zero.mpr hne).map (algebraMap F (Adeles F))
    rw [map_sub] at hu
    apply hu.mul_left_cancel
    rw [mul_zero, sub_mul]
    exact sub_eq_zero.mpr he
  · intro h
    exact congrArg Subtype.val (ordinaryDiagonal_commute F (rationalDiagonal F s) ⟨x,h⟩)

/-- The logarithmic coordinate on the diagonal measured by its first entry. -/
def diagonalDegree (x : Z) : ℝ := splitLog F (diagonalIdeles F x 0)

theorem continuous_diagonalDegree : Continuous (diagonalDegree F) := by
  have hc := (v).continuous.comp ((continuous_apply (0 : Fin 2)).comp (continuous_diagonalIdeles F))
  exact (continuous_subtype_val.comp (Units.continuous_val.comp hc)).log
    (fun x => (IdeleAbsoluteValue.full_pos F _).ne')

theorem diagonalDegree_mul (x y : Z) :
    diagonalDegree F (x * y) = diagonalDegree F x + diagonalDegree F y := by
  simp only [diagonalDegree, splitLog, map_mul, Pi.mul_apply, Units.val_mul, NNReal.coe_mul]
  exact Real.log_mul (IdeleAbsoluteValue.full_pos F _).ne' (IdeleAbsoluteValue.full_pos F _).ne'

theorem diagonalDegree_rational {x : Z} (hx : x ∈ Λ) : diagonalDegree F x = 0 := by
  obtain ⟨s,rfl⟩ := (mem_rationalDiagonal_iff F x).mp hx
  rw [diagonalDegree, diagonalIdeles_rational, splitLog, IdeleAbsoluteValue.full_diagonalUnits,
    Units.val_one, NNReal.coe_one, Real.log_one]

/-- The coroot line inside the diagonal subgroup. -/
def diagonalFlow (t : ℝ) : Z :=
  ⟨splitAxis F t, ⟨![splitIdele F t, splitIdele F (-t)], rfl⟩⟩

theorem continuous_diagonalFlow : Continuous (diagonalFlow F) :=
  (continuous_splitAxis F).subtype_mk _

theorem diagonalDegree_flow (t : ℝ) : diagonalDegree F (diagonalFlow F t) = t := by
  have he : diagonalIdeles F (diagonalFlow F t) = ![splitIdele F t, splitIdele F (-t)] :=
    diagonalIdeles_eq F rfl
  rw [diagonalDegree, he]
  exact splitLog_splitIdele F t

private theorem full_eq_one_of_degree_zero {x : Z} (h : diagonalDegree F x = 0) (i : Fin 2) :
    v (diagonalIdeles F x i) = 1 := by
  have h0 : v (diagonalIdeles F x 0) = 1 := by
    apply Units.ext
    apply NNReal.eq
    change ((v (diagonalIdeles F x 0) : ℝ≥0) : ℝ) = 1
    rw [← Real.exp_log (IdeleAbsoluteValue.full_pos F _)]
    exact (congrArg Real.exp h).trans Real.exp_zero
  have hd : determinantNorm F 2 x.val.val = 1 := x.val.property
  rw [← diagonalIdeles_val F x, determinantNorm_idele_diagonal, h0, one_mul] at hd
  fin_cases i
  · exact h0
  · exact hd

/-- One compact set of degree-zero representatives suffices at every degree. -/
theorem exists_compact_diagonal_reduction :
    ∃ B : Set (↥Z), IsCompact B ∧ (∀ y ∈ B, diagonalDegree F y = 0) ∧
      ∀ x : Z, ∃ a ∈ Λ, ∃ y ∈ B, a * x = diagonalFlow F (diagonalDegree F x) * y := by
  obtain ⟨C,hC,hC₁,hcov⟩ := exists_isCompact_fundamentalSet F
  let f : (Fin 2 → C) → Z := fun u =>
    ⟨⟨δ (fun i => (u i).val), by
      change determinantNorm F 2 _ = 1
      rw [determinantNorm_idele_diagonal, show v (u 0).val = 1 from hC₁ (u 0).property,
        show v (u 1).val = 1 from hC₁ (u 1).property, one_mul]⟩, ⟨_,rfl⟩⟩
  let := isCompact_iff_compactSpace.mp hC
  have hf : Continuous f := by
    have hu : Continuous (fun u : Fin 2 → C => fun i => (u i).val) :=
      continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
    exact ((continuous_idele_diagonal F).comp hu).subtype_mk _ |>.subtype_mk _
  have he (u : Fin 2 → C) : diagonalIdeles F (f u) = fun i => (u i).val := diagonalIdeles_eq F rfl
  refine ⟨range f, isCompact_range hf, ?_, ?_⟩
  · rintro _ ⟨u,rfl⟩
    rw [diagonalDegree, he, splitLog, show v (u 0).val = 1 from hC₁ (u 0).property,
      Units.val_one, NNReal.coe_one, Real.log_one]
  intro x
  let d := diagonalFlow F (diagonalDegree F x)
  let y := d⁻¹ * x
  have hxy : d * y = x := mul_inv_cancel_left _ _
  have hy : diagonalDegree F y = 0 := by
    have hh := diagonalDegree_mul F d y
    rw [hxy, show diagonalDegree F d = diagonalDegree F x from diagonalDegree_flow F _] at hh
    linarith
  choose s hs using fun i => hcov (diagonalIdeles F y i) (full_eq_one_of_degree_zero F hy i)
  let u : Fin 2 → C := fun i => ⟨_,hs i⟩
  have he' : f u = rationalDiagonal F s * y := by
    apply diagonalIdeles_injective F
    rw [he, map_mul, diagonalIdeles_rational]
    rfl
  refine ⟨rationalDiagonal F s, rationalDiagonal_mem F s, f u, mem_range_self _, ?_⟩
  rw [he', ← mul_assoc, ordinaryDiagonal_commute F d, mul_assoc, hxy]

end Langlands.KazhdanPatterson.RankTwoMoments
