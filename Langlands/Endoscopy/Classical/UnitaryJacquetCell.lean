import Langlands.Endoscopy.Classical.UnitaryWeyl
import Langlands.Endoscopy.Classical.SplitBCOpenCellProof

/-! # Standard p-adic quasi-split unitary parabolics and Jacquet cells

The matrix topology is that of the signed unitary group inside `GL` over the
quadratic extension. All cut sets, including the empty flag, are allowed.
-/

noncomputable section
namespace Langlands.Endoscopy.QuasiSplitUnitary

open GeneralLinear SelfDualBlocks GenericIntertwining MeasureTheory _root_.Topology
open SplitBC (Family size Index cutLabel cutLabel_monotone cutLabel_isSelfDual)
open scoped Langlands.PadicField.CanonicalLocalField

universe u v
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]

attribute [local instance] SplitBC.padic_charZero LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_nonarchimedean

theorem card_aut : Nat.card (E.Carrier ≃ₐ[F.Carrier] E.Carrier) = 2 := by
  rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]

theorem existsUnique_conjugation : ∃! σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier, σ ≠ 1 :=
  (Nat.card_eq_two_iff' 1).mp (card_aut F E)

/-- The nonidentity automorphism of the quadratic extension. -/
def conjugation : E.Carrier ≃ₐ[F.Carrier] E.Carrier :=
  (existsUnique_conjugation F E).exists.choose

theorem conjugation_ne_one : conjugation F E ≠ 1 :=
  (existsUnique_conjugation F E).exists.choose_spec

theorem conjugation_sq : conjugation F E * conjugation F E = 1 := by
  rw [← pow_two, ← card_aut F E, pow_card_eq_one']

variable (b : Family) (n : ℕ)

/-- F-points of the signed unitary group of size `size b n`. -/
def points : Subgroup (GeneralLinear (size b n) E.Carrier) :=
  groupOf (conjugation F E) (size b n)

/-- The upper unitriangular matrices of the unitary group. -/
def unipotent : Subgroup (points F E b n) :=
  (upperUnipotent (size b n) E.Carrier).comap (points F E b n).subtype

variable [IsScalarTower (Padic p) F.Carrier E.Carrier]

theorem continuous_conjugation : Continuous (conjugation F E) :=
  IsModuleTopology.continuous_of_linearMap
    ((conjugation F E).toLinearEquiv.toLinearMap.restrictScalars (Padic p))

theorem isClosed_points :
    IsClosed (points F E b n : Set (GeneralLinear (size b n) E.Carrier)) := by
  have he := isClosed_eq (continuous_glTwist (conjugation F E) (size b n)
    (conjugation_sq F E) (continuous_conjugation F E)) continuous_id
  convert he using 1
  ext g
  exact mem_groupOf_iff_fixed (conjugation F E) (conjugation_sq F E) g

namespace PadicPoints

scoped instance locallyCompactSpace : LocallyCompactSpace (points F E b n) :=
  (isClosed_points F E b n).isClosedEmbedding_subtypeVal.locallyCompactSpace

scoped instance totallyDisconnectedSpace : TotallyDisconnectedSpace (points F E b n) := by
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E.Carrier (size b n)
  infer_instance

scoped instance nonarchimedeanGroup : NonarchimedeanGroup (points F E b n) where
  is_nonarchimedean V hV := by
    rw [IsInducing.subtypeVal.nhds_eq_comap, Filter.mem_comap] at hV
    obtain ⟨W, hW, hWV⟩ := hV
    obtain ⟨L, hL⟩ := NonarchimedeanGroup.is_nonarchimedean W (by simpa using hW)
    exact ⟨OpenSubgroup.comap (points F E b n).subtype continuous_subtype_val L,
      fun x hx => hWV (hL hx)⟩

scoped instance measurableSpace : MeasurableSpace (points F E b n) := _root_.borel _

scoped instance borelSpace : BorelSpace (points F E b n) := ⟨rfl⟩

end PadicPoints
open scoped PadicPoints

variable {n} (c : EvenOrthogonal.Cuts n)

/-- The flag parabolic, its block diagonal Levi and its block unitriangular radical. -/
def standardParabolic : Parabolic (points F E b n) where
  P := ((shape (cutLabel b c)).parabolic E.Carrier).comap (points F E b n).subtype
  M := ((shape (cutLabel b c)).leviSubgroup E.Carrier).comap (points F E b n).subtype
  N := ((shape (cutLabel b c)).unipotentSubgroup E.Carrier).comap (points F E b n).subtype
  split := semidirect (conjugation F E) (conjugation_sq F E)
    (cutLabel_monotone c) (cutLabel_isSelfDual c)
  closed := ((shape (cutLabel b c)).isClosed_unipotentSubgroup E.Carrier).preimage
    continuous_subtype_val

section
omit [IsScalarTower (Padic p) F.Carrier E.Carrier]

theorem mem_standardParabolic (g : points F E b n) :
    g ∈ (standardParabolic F E b c).P ↔ ∀ k ∈ c.ends,
      (SplitBC.flag b n E.Carrier k).map (Matrix.toLin' g.val.val) = SplitBC.flag b n E.Carrier k :=
  flagStabilizer_iff (conjugation F E) (conjugation_sq F E) c g

theorem mem_levi (g : points F E b n) :
    g ∈ (standardParabolic F E b c).M ↔ IsBlockDiagonal (cutLabel b c) g.val.val :=
  mem_leviSubgroup_iff E.Carrier (cutLabel_monotone c) g.val

theorem mem_radical (g : points F E b n) :
    g ∈ (standardParabolic F E b c).N ↔ IsUpper (cutLabel b c) g.val.val ∧
      IsUnitDiagonal (cutLabel b c) g.val.val :=
  mem_unipotentSubgroup_iff E.Carrier (cutLabel_monotone c) g.val

theorem isClosed_standardParabolic :
    IsClosed ((standardParabolic F E b c).P : Set (points F E b n)) :=
  ((shape (cutLabel b c)).isClosed_parabolic E.Carrier).preimage continuous_subtype_val

theorem continuous_standardParabolic_projection :
    Continuous (standardParabolic F E b c).split.projection := by
  refine CellCriteria.continuous_projection_comap
    (shape (cutLabel b c)).generalSemidirectDecomposition
    (fixedLeviFactors (conjugation F E) (conjugation_sq F E)
      (cutLabel_monotone c) (cutLabel_isSelfDual c)) ?_
  have h : (fun g : (shape (cutLabel b c)).parabolic E.Carrier =>
      (((shape (cutLabel b c)).generalSemidirectDecomposition.projection g :
        (shape (cutLabel b c)).leviSubgroup E.Carrier) : GeneralLinear (size b n) E.Carrier)) =
      fun g => (shape (cutLabel b c)).leviEmbedding E.Carrier
        ((shape (cutLabel b c)).leviProjection E.Carrier g) := by
    funext g
    rw [BlockShape.generalSemidirectDecomposition_projection]
    rfl
  rw [h]
  exact ((shape (cutLabel b c)).leviEmbeddingContinuous E.Carrier).continuous.comp
    ((shape (cutLabel b c)).leviProjectionContinuous E.Carrier).continuous

end

/-- The cell with any Haar normalization on the radical. -/
def jacquetCellWithHaar (μ : Measure (standardParabolic F E b c).N) (hμ : μ.IsHaarMeasure) :
    JacquetCell (unipotent F E b n) where
  opp := ((shape (cutLabel b c)).oppositeUnipotentSubgroup E.Carrier).comap (points F E b n).subtype
  long := ⟨long E (cutLabel b c) (cutLabel_monotone c) (cutLabel_isSelfDual c),
    long_mem_groupOf E _ _ _ (conjugation F E) (conjugation_sq F E)⟩
  domain := (standardParabolic F E b c).N
  mem_domain g := by
    have h := long_isReversing E (cutLabel b c) (cutLabel_monotone c) (cutLabel_isSelfDual c)
    exact (h.conj_mem_oppositeUnipotentSubgroup_iff (cutLabel_monotone c) g.val).symm
  le := fun _ hg => SplitBC.unipotentSubgroup_le_upperUnipotent (cutLabel_monotone c) hg
  μ := μ
  haar := hμ

/-- The Jacquet cell with the Library's default Haar measure. -/
def jacquetCell : JacquetCell (unipotent F E b n) :=
  haveI := (standardParabolic F E b c).closed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  jacquetCellWithHaar F E b c Measure.haar (Measure.isHaarMeasure_haarMeasure _)

theorem domain_eq : (jacquetCell F E b c).domain = (standardParabolic F E b c).N := rfl

theorem mem_opp (g : points F E b n) :
    g ∈ (jacquetCell F E b c).opp ↔ IsLower (cutLabel b c) g.val.val ∧
      IsUnitDiagonal (cutLabel b c) g.val.val :=
  mem_oppositeUnipotentSubgroup_iff E.Carrier (cutLabel_monotone c) g.val

theorem isOpenEmbedding_parabolic_mul_opposite :
    IsOpenEmbedding (fun q : (standardParabolic F E b c).P × (jacquetCell F E b c).opp =>
      q.1.val * q.2.val) :=
  CellCriteria.isOpenEmbedding_mul_comap
    (parabolic_inf_oppositeUnipotentSubgroup E.Carrier (cutLabel_monotone c))
    (fixedCellFactors (conjugation F E) (conjugation_sq F E)
      (cutLabel_monotone c) (cutLabel_isSelfDual c))
    (SplitBC.exists_parabolic_mul_opposite (b := b) E c)

/-- The coordinates used for the Jacquet integral parametrize an open cell. -/
theorem isOpenEmbedding_cell :
    IsOpenEmbedding (fun q : (standardParabolic F E b c).P × (jacquetCell F E b c).domain =>
      q.1.val * (jacquetCell F E b c).long⁻¹ * q.2.val) :=
  CellCriteria.isOpenEmbedding_conj_cell _ (jacquetCell F E b c).mem_domain
    (isOpenEmbedding_parabolic_mul_opposite F E b c)

variable (n)

/-- Stabilizer of the standard integral lattice in the unitary group. -/
def integralModel : Subgroup (points F E b n) :=
  (GeneralLinearGroup.integralSubgroup (Index b n)
    (ValuativeRel.valuation E.Carrier).integer).comap (points F E b n).subtype

omit [IsScalarTower (Padic p) F.Carrier E.Carrier] in
theorem isOpen_integralModel :
    IsOpen (integralModel F E b n : Set (points F E b n)) := by
  have hO : IsOpen ((ValuativeRel.valuation E.Carrier).integer : Set E.Carrier) :=
    (ValuativeRel.valuation E.Carrier).isOpen_integer
  exact (GeneralLinearGroup.isOpen_integralSubgroup (Index b n) _ hO).preimage
    continuous_subtype_val

theorem isCompact_integralModel :
    IsCompact (integralModel F E b n : Set (points F E b n)) := by
  have hO : IsCompact ((ValuativeRel.valuation E.Carrier).integer : Set E.Carrier) :=
    IsNonarchimedeanLocalField.isCompact_closedBall E.Carrier 1
  exact (isClosed_points F E b n).isClosedEmbedding_subtypeVal.isCompact_preimage
    (GeneralLinearGroup.isCompact_integralSubgroup (Index b n) _ hO)

variable {n}

theorem long_mem_integralModel :
    (jacquetCell F E b c).long ∈ integralModel F E b n :=
  long_mem_integral E (cutLabel b c) (cutLabel_monotone c) (cutLabel_isSelfDual c)
    (ValuativeRel.valuation E.Carrier).integer

end Langlands.Endoscopy.QuasiSplitUnitary
