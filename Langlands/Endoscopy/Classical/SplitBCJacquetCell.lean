import Langlands.Endoscopy.Classical.SplitBCParabolic
import Langlands.Endoscopy.GenericIntertwining.Jacquet
import Langlands.Group.GL.LocalFieldTopology
import Langlands.Group.GL.IntegralSubgroup
import Langlands.LocalField.PadicBridge

/-! # Parabolic and Jacquet data for p-adic `Sp_{2n}` and `SO_{2n+1}`

Over a p-adic field with its canonical topology, `SplitBC.points b n F` is a closed
subgroup of `GL_N(F)`. The scope `Langlands.Endoscopy.SplitBC.PadicPoints` gives it the
subspace topology, its Borel measurable structure and the instances required by
`GenericIntertwining.JacquetCell`. For each set of cuts the standard parabolic, its block Levi
and its unipotent radical form a `GenericIntertwining.Parabolic`, and the opposite radical
with the long representative `long` form a `GenericIntertwining.JacquetCell` for the
maximal unipotent subgroup `unipotent b n F`. The subgroup `integralModel` is the
stabilizer of the lattice `𝒪ⁿ ⊕ 𝒪 ⊕ (2𝒪)ⁿ` for `SO_{2n+1}` and of `𝒪^{2n}` for
`Sp_{2n}`.
-/

noncomputable section

namespace Langlands.Endoscopy.SplitBC

open GeneralLinear SelfDualBlocks GenericIntertwining MeasureTheory _root_.Topology
open scoped _root_.Matrix Langlands.PadicField.CanonicalLocalField

universe u

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_nonarchimedean

/-- A p-adic field has characteristic zero. -/
theorem padic_charZero : CharZero F.Carrier :=
  charZero_of_injective_algebraMap (algebraMap (Padic p) F.Carrier).injective

attribute [local instance] padic_charZero

instance padic_neZero_two : NeZero (2 : F.Carrier) := ⟨two_ne_zero⟩

variable (b : Family) (n : ℕ)

/-- `Sp_{2n}` and `SO_{2n+1}` are closed in `GL_N(F)`. -/
theorem isClosed_points :
    IsClosed (points b n F.Carrier : Set (GeneralLinear (size b n) F.Carrier)) := by
  have hform : IsClosed (UnitaryGroup.ofForm (AlgHom.id F.Carrier F.Carrier)
      (gram b n F.Carrier) : Set (GeneralLinear (size b n) F.Carrier)) := by
    have hc : Continuous fun g : GeneralLinear (size b n) F.Carrier =>
        (g : Matrix (Index b n) (Index b n) F.Carrier)ᵀ * gram b n F.Carrier *
          (g : Matrix (Index b n) (Index b n) F.Carrier) :=
      ((Units.continuous_val.matrix_transpose).matrix_mul continuous_const).matrix_mul
        Units.continuous_val
    convert (isClosed_singleton (x := gram b n F.Carrier)).preimage hc using 1
    ext g
    simp [UnitaryGroup.mem_ofForm_iff]
  have hdet : IsClosed (detCut b n F.Carrier : Set (GeneralLinear (size b n) F.Carrier)) := by
    unfold detCut
    split_ifs
    · have hc : Continuous fun g : GeneralLinear (size b n) F.Carrier =>
          (g : Matrix (Index b n) (Index b n) F.Carrier).det :=
        Units.continuous_val.matrix_det
      convert (isClosed_singleton (x := (1 : F.Carrier))).preimage hc using 1
      ext g
      simp [MonoidHom.mem_ker, Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply]
    · exact isClosed_univ
  exact hform.inter hdet

namespace PadicPoints

/-- The subspace topology makes the points a locally compact group. -/
scoped instance locallyCompactSpace : LocallyCompactSpace (points b n F.Carrier) :=
  (isClosed_points F b n).isClosedEmbedding_subtypeVal.locallyCompactSpace

scoped instance totallyDisconnectedSpace : TotallyDisconnectedSpace (points b n F.Carrier) := by
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F.Carrier (size b n)
  infer_instance

scoped instance nonarchimedeanGroup : NonarchimedeanGroup (points b n F.Carrier) where
  is_nonarchimedean V hV := by
    rw [IsInducing.subtypeVal.nhds_eq_comap, Filter.mem_comap] at hV
    obtain ⟨W, hW, hWV⟩ := hV
    obtain ⟨L, hL⟩ := NonarchimedeanGroup.is_nonarchimedean W (by simpa using hW)
    exact ⟨OpenSubgroup.comap (points b n F.Carrier).subtype continuous_subtype_val L,
      fun x hx => hWV (hL hx)⟩

scoped instance measurableSpace : MeasurableSpace (points b n F.Carrier) := _root_.borel _

scoped instance borelSpace : BorelSpace (points b n F.Carrier) := ⟨rfl⟩

end PadicPoints

open scoped PadicPoints

example : IsTopologicalGroup (points b n F.Carrier) := inferInstance
example : T2Space (points b n F.Carrier) := inferInstance

variable {b n}

/-- The standard parabolic subgroup of the flag of cuts `c`, its block Levi and its
unipotent radical, cut out of the block subgroups of `GL_N(F)`. -/
def standardParabolic (c : EvenOrthogonal.Cuts n) : Parabolic (points b n F.Carrier) where
  P := ((shape (cutLabel b c)).parabolic F.Carrier).comap (points b n F.Carrier).subtype
  M := ((shape (cutLabel b c)).leviSubgroup F.Carrier).comap (points b n F.Carrier).subtype
  N := ((shape (cutLabel b c)).unipotentSubgroup F.Carrier).comap (points b n F.Carrier).subtype
  split := (isFormGroup c).semidirect
  closed := ((shape (cutLabel b c)).isClosed_unipotentSubgroup F.Carrier).preimage
    continuous_subtype_val

/-- The unipotent radical of a standard parabolic lies in the maximal unipotent subgroup. -/
theorem unipotentSubgroup_comap_le_unipotent (c : EvenOrthogonal.Cuts n) :
    ((shape (cutLabel b c)).unipotentSubgroup F.Carrier).comap (points b n F.Carrier).subtype ≤
      unipotent b n F.Carrier := fun _ hg =>
  unipotentSubgroup_le_upperUnipotent (cutLabel_monotone c) hg

/-- The unipotent radical of a standard parabolic is locally compact. -/
theorem locallyCompactSpace_unipotentComap (c : EvenOrthogonal.Cuts n) :
    LocallyCompactSpace (((shape (cutLabel b c)).unipotentSubgroup F.Carrier).comap
      (points b n F.Carrier).subtype) :=
  (standardParabolic F c).closed.isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- The Haar measure on the unipotent radical of a standard parabolic. -/
def unipotentHaar (c : EvenOrthogonal.Cuts n) :
    Measure (((shape (cutLabel b c)).unipotentSubgroup F.Carrier).comap
      (points b n F.Carrier).subtype) :=
  haveI := locallyCompactSpace_unipotentComap (b := b) F c
  Measure.haar

theorem isHaarMeasure_unipotentHaar (c : EvenOrthogonal.Cuts n) :
    (unipotentHaar (b := b) F c).IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure _

/-- The Jacquet cell of the standard parabolic of `c`: the opposite radical, the long
representative of `w₀ w₀^M`, the radical `N = {u | long⁻¹ u long ∈ N̄}` and a Haar measure on
it. -/
def jacquetCell (c : EvenOrthogonal.Cuts n) : JacquetCell (unipotent b n F.Carrier) where
  opp := ((shape (cutLabel b c)).oppositeUnipotentSubgroup F.Carrier).comap
    (points b n F.Carrier).subtype
  long := ⟨long b F.Carrier c, long_mem_points c⟩
  domain := ((shape (cutLabel b c)).unipotentSubgroup F.Carrier).comap
    (points b n F.Carrier).subtype
  mem_domain g := by
    simp only [Subgroup.mem_comap, Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv]
    exact ((long_isReversing c).conj_mem_oppositeUnipotentSubgroup_iff
      (cutLabel_monotone c) g.1).symm
  le := unipotentSubgroup_comap_le_unipotent F c
  μ := unipotentHaar F c
  haar := isHaarMeasure_unipotentHaar F c

variable (b n)

/-- The stabilizer in `G` of the lattice `latticeScale · 𝒪^N`. -/
def integralModel : Subgroup (points b n F.Carrier) :=
  ((GeneralLinearGroup.integralSubgroup (Index b n) (ValuativeRel.valuation F.Carrier).integer).comap
    (MulAut.conj (latticeScale b F.Carrier : GeneralLinear (size b n) F.Carrier)⁻¹).toMonoidHom).comap
      (points b n F.Carrier).subtype

end Langlands.Endoscopy.SplitBC
