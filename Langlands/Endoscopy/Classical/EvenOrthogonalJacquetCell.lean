import Langlands.Endoscopy.Classical.EvenOrthogonalMatrixModel
import Langlands.Endoscopy.Classical.SplitBCJacquetCell

/-! # Parabolic and Jacquet data for p-adic quasi-split `SO_{2m+2}`

Over a p-adic field with its canonical topology, the matrix model `points m d` of the
quasi-split even special orthogonal group is a closed subgroup of `GL_{2m+2}(F)`. The scope
`Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints` gives it the subspace topology,
its Borel measurable structure and the instances required by
`GenericIntertwining.JacquetCell`. For each standard flag `s` the conjugates by `basis s` of the
block parabolic, Levi and unipotent radical of the label shape of `s` form a
`GenericIntertwining.Parabolic`. The conjugated opposite radical and the representative
`long s` form a `GenericIntertwining.JacquetCell` for the maximal unipotent subgroup
`unipotent m d`.
-/

noncomputable section

namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel

open GeneralLinear SelfDualBlocks GenericIntertwining MeasureTheory _root_.Topology
open scoped _root_.Matrix Langlands.PadicField.CanonicalLocalField

universe u

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_nonarchimedean

variable (m : ℕ) (d : F.Carrierˣ)

/-- The matrix model of `SO_{2m+2}` is closed in `GL_{2m+2}(F)`. -/
theorem isClosed_points :
    IsClosed (points m d : Set (GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier)) := by
  have hform : IsClosed (UnitaryGroup.ofForm (AlgHom.id F.Carrier F.Carrier)
      ((gramUnit m d : GeneralLinear _ F.Carrier) : Matrix (Coord m) (Coord m) F.Carrier) :
        Set (GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier)) := by
    have hc : Continuous fun g : GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier =>
        (g : Matrix (Coord m) (Coord m) F.Carrier)ᵀ *
          ((gramUnit m d : GeneralLinear _ F.Carrier) : Matrix (Coord m) (Coord m) F.Carrier) *
          (g : Matrix (Coord m) (Coord m) F.Carrier) :=
      ((Units.continuous_val.matrix_transpose).matrix_mul continuous_const).matrix_mul
        Units.continuous_val
    convert (isClosed_singleton (x := ((gramUnit m d : GeneralLinear _ F.Carrier) :
      Matrix (Coord m) (Coord m) F.Carrier))).preimage hc using 1
    ext g
    simp [UnitaryGroup.mem_ofForm_iff]
  have hdet : IsClosed {g : GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier |
      (g : Matrix (Coord m) (Coord m) F.Carrier).det = 1} :=
    isClosed_eq Units.continuous_val.matrix_det continuous_const
  convert hform.inter hdet using 1
  ext g
  simp [points, MonoidHom.mem_ker, Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply]

namespace PadicPoints

/-- The subspace topology makes the points a locally compact group. -/
scoped instance locallyCompactSpace : LocallyCompactSpace (points m d) :=
  (isClosed_points F m d).isClosedEmbedding_subtypeVal.locallyCompactSpace

scoped instance totallyDisconnectedSpace : TotallyDisconnectedSpace (points m d) := by
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F.Carrier
    (SplitBC.size .sp (m + 1))
  infer_instance

scoped instance nonarchimedeanGroup : NonarchimedeanGroup (points m d) where
  is_nonarchimedean V hV := by
    rw [IsInducing.subtypeVal.nhds_eq_comap, Filter.mem_comap] at hV
    obtain ⟨W, hW, hWV⟩ := hV
    obtain ⟨L, hL⟩ := NonarchimedeanGroup.is_nonarchimedean W (by simpa using hW)
    exact ⟨OpenSubgroup.comap (points m d).subtype continuous_subtype_val L,
      fun x hx => hWV (hL hx)⟩

scoped instance measurableSpace : MeasurableSpace (points m d) := _root_.borel _

scoped instance borelSpace : BorelSpace (points m d) := ⟨rfl⟩

end PadicPoints

open scoped PadicPoints

example : IsTopologicalGroup (points m d) := inferInstance
example : T2Space (points m d) := inferInstance

variable {m d}

/-- The standard parabolic subgroup of the flag `s`, its block Levi and its unipotent radical:
the block subgroups of the label shape of `s`, conjugated by `basis s` and cut out of
`GL_{2m+2}(F)`. -/
def standardParabolic (s : StandardFlag m d) : Parabolic (points m d) where
  P := (Aubert.General.conjugateSubgroup (basis s)
    ((shape (SplitBC.cutLabel .sp (cells s))).parabolic F.Carrier)).comap (points m d).subtype
  M := (Aubert.General.conjugateSubgroup (basis s)
    ((shape (SplitBC.cutLabel .sp (cells s))).leviSubgroup F.Carrier)).comap (points m d).subtype
  N := (Aubert.General.conjugateSubgroup (basis s)
    ((shape (SplitBC.cutLabel .sp (cells s))).unipotentSubgroup F.Carrier)).comap
      (points m d).subtype
  split := semidirect s
  closed := (Aubert.General.isClosed_conjugateSubgroup (basis s)
    ((shape (SplitBC.cutLabel .sp (cells s))).isClosed_unipotentSubgroup F.Carrier)).preimage
      continuous_subtype_val

/-- The domain of the Jacquet integral of `s`: the unipotent radical of the label shape of `s`,
conjugated by `basis s * turn s`. -/
def cellDomain (s : StandardFlag m d) : Subgroup (points m d) :=
  (Aubert.General.conjugateSubgroup (basis s * turn s)
    ((shape (SplitBC.cutLabel .sp (cells s))).unipotentSubgroup F.Carrier)).comap
      (points m d).subtype

theorem isClosed_cellDomain (s : StandardFlag m d) :
    IsClosed (cellDomain F s : Set (points m d)) :=
  (Aubert.General.isClosed_conjugateSubgroup (basis s * turn s)
    ((shape (SplitBC.cutLabel .sp (cells s))).isClosed_unipotentSubgroup F.Carrier)).preimage
      continuous_subtype_val

/-- The domain of the Jacquet integral is locally compact. -/
theorem locallyCompactSpace_cellDomain (s : StandardFlag m d) :
    LocallyCompactSpace (cellDomain F s) :=
  (isClosed_cellDomain F s).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- The Haar measure on the domain of the Jacquet integral. -/
def cellHaar (s : StandardFlag m d) : Measure (cellDomain F s) :=
  haveI := locallyCompactSpace_cellDomain F s
  Measure.haar

theorem isHaarMeasure_cellHaar (s : StandardFlag m d) : (cellHaar F s).IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure _

/-- The domain of the Jacquet integral lies in the maximal unipotent subgroup. -/
theorem cellDomain_le_unipotent (s : StandardFlag m d) : cellDomain F s ≤ unipotent m d :=
  fun n hn => mem_upperUnipotent_of_conj s n.2
    ((Aubert.General.mem_conjugateSubgroup _ _ _).mp hn)

/-- The Jacquet cell of the standard parabolic of `s`: the conjugated opposite radical, the
representative `long s` of `w₀ w₀^M`, the domain `{n | long⁻¹ n long ∈ opp}` and a Haar measure
on it. -/
def jacquetCell (s : StandardFlag m d) : JacquetCell (unipotent m d) where
  opp := (Aubert.General.conjugateSubgroup (basis s)
    ((shape (SplitBC.cutLabel .sp (cells s))).oppositeUnipotentSubgroup F.Carrier)).comap
      (points m d).subtype
  long := ⟨long s, long_mem_points s⟩
  domain := cellDomain F s
  mem_domain n := by
    simp only [cellDomain, Subgroup.mem_comap, Subgroup.coe_subtype, Subgroup.coe_mul,
      Subgroup.coe_inv, Aubert.General.mem_conjugateSubgroup]
    have heq : (basis s)⁻¹ * ((long s)⁻¹ * (n : GeneralLinear _ F.Carrier) * long s) *
        basis s = (longMatrix F.Carrier (cells s))⁻¹ *
          ((basis s * turn s)⁻¹ * (n : GeneralLinear _ F.Carrier) * (basis s * turn s)) * longMatrix F.Carrier (cells s) := by
      rw [long_eq]
      group
    rw [heq, (longMatrix_isReversing (cells s)).conj_mem_oppositeUnipotentSubgroup_iff
      (SplitBC.cutLabel_monotone _)]
  le := cellDomain_le_unipotent F s
  μ := cellHaar F s
  haar := isHaarMeasure_cellHaar F s

/-- The stabilizer in `G` of the lattice `basis s · 𝒪^{2m+2}`. -/
def integralModel (s : StandardFlag m d) : Subgroup (points m d) :=
  (Aubert.General.conjugateSubgroup (basis s)
    (GeneralLinearGroup.integralSubgroup (Coord m)
      (ValuativeRel.valuation F.Carrier).integer)).comap (points m d).subtype

end Langlands.Endoscopy.EvenOrthogonal.MatrixModel
