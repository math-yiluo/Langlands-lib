import Langlands.Endoscopy.Classical.TitsEvenFull
import Langlands.Endoscopy.Classical.EvenOrthogonalJacquetCell
import Langlands.Endoscopy.GenericIntertwining.ComponentModel
import Langlands.Endoscopy.Classical.EvenOrthogonalParabolicComponentProof

/-! # The p-adic group `O_{2m+2}` and its identity component

Over a p-adic field with its canonical topology, the matrix group `fullPoints m d` is closed in
`GL_{2m+2}(F)`. The scope `Langlands.Endoscopy.ClassicalTits.Even.PadicFull` gives it and its
subgroup `special m d` the subspace topology, their Borel measurable structures and the instances
used by normalized parabolic induction. The subgroup `special m d` is open, and it is
isomorphic as a topological group to the matrix model `points m d` of `SO_{2m+2}`. The unipotent
radical of every standard parabolic of `O_{2m+2}` lies in `special m d`; the restricted
parabolic `specialParabolic hf s` of `special m d` corresponds under this isomorphism to the
standard parabolic of `stableFlag s` in `points m d`. Given `FullComparisonStatement`, the
standard parabolic of a flag with a wing not following the last cut lies in `special m d`; given
`EpsilonStatement`, the standard Levi of every other flag contains one involution exchanging the
two cosets of `special m d`. -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.Even

open GenericIntertwining
open EvenOrthogonal (StandardFlag)
open EvenOrthogonal.MatrixModel (points standardParabolic gramUnit)
open _root_.Topology
open scoped _root_.Matrix
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ)

attribute [local instance] LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_nonarchimedean

theorem points_le_fullPoints : points m d ≤ fullPoints m d := inf_le_left

/-- The isometry group of the form is closed in `GL_{2m+2}(F)`. -/
theorem isClosed_fullPoints :
    IsClosed (fullPoints m d : Set (GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier)) := by
  have hc : Continuous fun g : GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier =>
      (g : Matrix (EvenOrthogonal.MatrixModel.Coord m) (EvenOrthogonal.MatrixModel.Coord m) F.Carrier)ᵀ *
        ((gramUnit m d : GeneralLinear _ F.Carrier) : Matrix (EvenOrthogonal.MatrixModel.Coord m) (EvenOrthogonal.MatrixModel.Coord m) F.Carrier) *
        (g : Matrix (EvenOrthogonal.MatrixModel.Coord m) (EvenOrthogonal.MatrixModel.Coord m) F.Carrier) :=
    ((Units.continuous_val.matrix_transpose).matrix_mul continuous_const).matrix_mul
      Units.continuous_val
  convert (isClosed_singleton (x := ((gramUnit m d : GeneralLinear _ F.Carrier) :
    Matrix (EvenOrthogonal.MatrixModel.Coord m) (EvenOrthogonal.MatrixModel.Coord m) F.Carrier))).preimage hc using 1
  ext g
  simp [fullPoints, UnitaryGroup.mem_ofForm_iff]

/-- An isometry of the form has determinant `1` or `-1`. -/
theorem det_sq_eq_one {g : GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier}
    (hg : g ∈ fullPoints m d) : (g : Matrix (EvenOrthogonal.MatrixModel.Coord m) (EvenOrthogonal.MatrixModel.Coord m) F.Carrier).det ^ 2 = 1 := by
  have h : (g : Matrix (EvenOrthogonal.MatrixModel.Coord m) (EvenOrthogonal.MatrixModel.Coord m) F.Carrier)ᵀ *
      ((gramUnit m d : GeneralLinear _ F.Carrier) : Matrix (EvenOrthogonal.MatrixModel.Coord m) (EvenOrthogonal.MatrixModel.Coord m) F.Carrier) *
      (g : Matrix (EvenOrthogonal.MatrixModel.Coord m) (EvenOrthogonal.MatrixModel.Coord m) F.Carrier) =
      ((gramUnit m d : GeneralLinear _ F.Carrier) : Matrix (EvenOrthogonal.MatrixModel.Coord m) (EvenOrthogonal.MatrixModel.Coord m) F.Carrier) := by
    simpa [fullPoints, UnitaryGroup.mem_ofForm_iff] using hg
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
  have hJ : ((gramUnit m d : GeneralLinear _ F.Carrier) :
      Matrix (EvenOrthogonal.MatrixModel.Coord m) (EvenOrthogonal.MatrixModel.Coord m) F.Carrier).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det _).mp (gramUnit m d).isUnit |>.ne_zero
  have : ((g : Matrix (EvenOrthogonal.MatrixModel.Coord m) (EvenOrthogonal.MatrixModel.Coord m) F.Carrier).det ^ 2 - 1) *
      ((gramUnit m d : GeneralLinear _ F.Carrier) : Matrix (EvenOrthogonal.MatrixModel.Coord m) (EvenOrthogonal.MatrixModel.Coord m) F.Carrier).det
        = 0 := by
    rw [sub_mul, one_mul, sq]
    linear_combination hd
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hJ)

namespace PadicFull

/-- The subspace topology makes `O_{2m+2}(F)` a locally compact group. -/
scoped instance locallyCompactSpace : LocallyCompactSpace (fullPoints m d) :=
  (isClosed_fullPoints F m d).isClosedEmbedding_subtypeVal.locallyCompactSpace

scoped instance totallyDisconnectedSpace : TotallyDisconnectedSpace (fullPoints m d) := by
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F.Carrier
    (SplitBC.size .sp (m + 1))
  infer_instance

scoped instance nonarchimedeanGroup : NonarchimedeanGroup (fullPoints m d) where
  is_nonarchimedean V hV := by
    rw [IsInducing.subtypeVal.nhds_eq_comap, Filter.mem_comap] at hV
    obtain ⟨W, hW, hWV⟩ := hV
    obtain ⟨L, hL⟩ := NonarchimedeanGroup.is_nonarchimedean W (by simpa using hW)
    exact ⟨OpenSubgroup.comap (fullPoints m d).subtype continuous_subtype_val L,
      fun x hx => hWV (hL hx)⟩

scoped instance measurableSpace : MeasurableSpace (fullPoints m d) := _root_.borel _

scoped instance borelSpace : BorelSpace (fullPoints m d) := ⟨rfl⟩

end PadicFull

open scoped PadicFull

/-- `SO_{2m+2}(F)` is open in `O_{2m+2}(F)`: on isometries the determinant is `1` or `-1`, so
`special m d` is the preimage of the open set of matrices of determinant different from `-1`. -/
theorem isOpen_special : IsOpen (special m d : Set (fullPoints m d)) := by
  have hU : IsOpen {g : GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier |
      (g : Matrix (EvenOrthogonal.MatrixModel.Coord m) (EvenOrthogonal.MatrixModel.Coord m) F.Carrier).det ≠ -1} :=
    isOpen_ne_fun Units.continuous_val.matrix_det continuous_const
  refine isOpen_induced_iff.mpr ⟨_, hU, ?_⟩
  ext g
  have hsq := det_sq_eq_one F m d g.property
  have hne : (1 : F.Carrier) ≠ -1 := by
    intro h
    have h2 : (2 : F.Carrier) = 0 := by linear_combination h
    exact two_ne_zero h2
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, SetLike.mem_coe, special, Subgroup.mem_comap,
    Subgroup.coe_subtype, points, Subgroup.mem_inf, MonoidHom.mem_ker]
  constructor
  · intro h
    refine ⟨g.property, Units.ext ?_⟩
    rw [Matrix.GeneralLinearGroup.val_det_apply]
    have hm : (g.val : Matrix (EvenOrthogonal.MatrixModel.Coord m)
        (EvenOrthogonal.MatrixModel.Coord m) F.Carrier).det *
        (g.val : Matrix (EvenOrthogonal.MatrixModel.Coord m)
          (EvenOrthogonal.MatrixModel.Coord m) F.Carrier).det = 1 := by
      rw [← sq]; exact hsq
    rcases mul_self_eq_one_iff.mp hm with h1 | h1
    · exact h1
    · exact absurd h1 h
  · rintro ⟨-, h⟩ h1
    have h2 := congrArg Units.val h
    rw [Matrix.GeneralLinearGroup.val_det_apply] at h2
    exact hne (h2.symm.trans h1)

/-- The identity component, as a topological group, is the matrix model of `SO_{2m+2}`. -/
def specialEquiv : special m d ≃ₜ* points m d where
  toFun h := ⟨h.val.val, h.property⟩
  invFun g := ⟨⟨g.val, points_le_fullPoints F m d g.property⟩, g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

@[simp]
theorem specialEquiv_apply (h : special m d) :
    ((specialEquiv F m d h : points m d) : GeneralLinear _ F.Carrier) = h.val.val := rfl

namespace PadicFull

scoped instance specialLocallyCompactSpace : LocallyCompactSpace (special m d) :=
  ((special m d).isClosed_of_isOpen (isOpen_special F m d)).isClosedEmbedding_subtypeVal
    |>.locallyCompactSpace

scoped instance specialTotallyDisconnectedSpace : TotallyDisconnectedSpace (special m d) :=
  inferInstance

scoped instance specialNonarchimedeanGroup : NonarchimedeanGroup (special m d) where
  is_nonarchimedean V hV := by
    rw [IsInducing.subtypeVal.nhds_eq_comap, Filter.mem_comap] at hV
    obtain ⟨W, hW, hWV⟩ := hV
    obtain ⟨L, hL⟩ := NonarchimedeanGroup.is_nonarchimedean W (by simpa using hW)
    exact ⟨OpenSubgroup.comap (special m d).subtype continuous_subtype_val L,
      fun x hx => hWV (hL hx)⟩

scoped instance specialMeasurableSpace : MeasurableSpace (special m d) := _root_.borel _

scoped instance specialBorelSpace : BorelSpace (special m d) := ⟨rfl⟩

end PadicFull

variable {F m d}

/-- The unipotent radical of every standard parabolic of `O_{2m+2}` lies in `SO_{2m+2}`. -/
theorem fullN_le_special (s : StandardFlag m d) : fullN s ≤ special m d := by
  intro h hh
  rw [fullN, Subgroup.mem_comap, Aubert.General.mem_conjugateSubgroup] at hh
  refine ⟨h.property, ?_⟩
  have h1 := (SelfDualBlocks.shape
    (SplitBC.cutLabel .sp (EvenOrthogonal.MatrixModel.cells (stableFlag s)))).determinant_eq_one_of_mem_unipotentSubgroup hh
  rw [map_mul, map_mul, map_inv, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul] at h1
  exact (MonoidHom.mem_ker).mpr h1

/-- An isometry lies in `SO_{2m+2}` exactly when its determinant is `1`. -/
theorem mem_special_iff (g : fullPoints m d) :
    g ∈ special m d ↔ (g.val : Matrix (EvenOrthogonal.MatrixModel.Coord m)
      (EvenOrthogonal.MatrixModel.Coord m) F.Carrier).det = 1 := by
  change g.val ∈ points m d ↔ _
  rw [points, Subgroup.mem_inf, MonoidHom.mem_ker, Units.ext_iff,
    Matrix.GeneralLinearGroup.val_det_apply]
  exact ⟨fun h => h.2, fun h => ⟨g.property, h⟩⟩

/-- An isometry lies outside `SO_{2m+2}` exactly when its determinant is `-1`. -/
theorem notMem_special_iff (g : fullPoints m d) :
    g ∉ special m d ↔ (g.val : Matrix (EvenOrthogonal.MatrixModel.Coord m)
      (EvenOrthogonal.MatrixModel.Coord m) F.Carrier).det = -1 := by
  have hsq := det_sq_eq_one F m d g.property
  have hne : (1 : F.Carrier) ≠ -1 := by
    intro h
    have h2 : (2 : F.Carrier) = 0 := by linear_combination h
    exact two_ne_zero h2
  rw [mem_special_iff]
  have hm : (g.val : Matrix (EvenOrthogonal.MatrixModel.Coord m)
      (EvenOrthogonal.MatrixModel.Coord m) F.Carrier).det *
      (g.val : Matrix (EvenOrthogonal.MatrixModel.Coord m)
        (EvenOrthogonal.MatrixModel.Coord m) F.Carrier).det = 1 := by
    rw [← sq]; exact hsq
  rcases mul_self_eq_one_iff.mp hm with h1 | h1
  · rw [h1]; exact ⟨fun h => absurd rfl h, fun h => absurd h hne⟩
  · rw [h1]; exact ⟨fun _ => rfl, fun _ h => hne h.symm⟩

/-- An involution of `O_{2m+2}` outside `SO_{2m+2}` exchanges the two cosets. -/
theorem reflection {ε : fullPoints m d} (hε : ε ∉ special m d) (hsq : ε ^ 2 = 1) :
    Component.Reflection (special m d) ε where
  sq := by rw [← sq]; exact hsq
  outside := hε
  coset g hg := by
    rw [mem_special_iff]
    change ((ε.val * g.val : GeneralLinear _ F.Carrier) : Matrix
      (EvenOrthogonal.MatrixModel.Coord m) (EvenOrthogonal.MatrixModel.Coord m) F.Carrier).det = 1
    rw [Units.val_mul, Matrix.det_mul, (notMem_special_iff ε).mp hε,
      (notMem_special_iff g).mp hg]
    ring

/-- The reflection `ε` of `EpsilonStatement` exchanges the two cosets of `SO_{2m+2}` and lies in
the Levi of every flag with no wing or with a wing after the last cut `m`. -/
theorem exists_reflection (he : EpsilonStatement.{u, v}) :
    ∃ ε : fullPoints m d, Component.Reflection (special m d) ε ∧
      ∀ s : StandardFlag m d, s.wing = none ∨ s.cuts.last = m → ε ∈ fullM s := by
  obtain ⟨ε, -, hε, hsq, hm, -⟩ := he F m d
  exact ⟨ε, reflection hε hsq, hm⟩

/-- If the parabolic contains an element outside `SO_{2m+2}` exchanging the cosets, every element
of `O_{2m+2}` is a product of an element of the parabolic and one of `SO_{2m+2}`. -/
theorem exists_eq_mul (hf : FullParabolicStatement.{u}) (s : StandardFlag m d)
    {ε : fullPoints m d} (r : Component.Reflection (special m d) ε)
    (hε : ε ∈ (fullParabolic hf F s).P) (x : fullPoints m d) :
    ∃ a : (fullParabolic hf F s).P, ∃ b : special m d, x = (a : fullPoints m d) * b := by
  by_cases hx : x ∈ special m d
  · exact ⟨1, ⟨x, hx⟩, (one_mul x).symm⟩
  · refine ⟨⟨ε, hε⟩, ⟨ε * x, r.coset x hx⟩, ?_⟩
    change x = ε * (ε * x)
    rw [← mul_assoc, r.sq, one_mul]

/-- For a flag with a wing that does not follow the last cut `m`, the standard parabolic of
`O_{2m+2}` lies in `SO_{2m+2}`, given the comparison of `fullPoints m d` with the rational model
`EvenOrthogonal.full m d`: there the parabolic of an unstable flag is its connected part. -/
theorem fullP_le_special (hc : FullComparisonStatement.{u}) (s : StandardFlag m d)
    (hw : s.wing ≠ none) (hl : s.cuts.last ≠ m) : fullP s ≤ special m d := by
  obtain ⟨e, -, hs, -, hp⟩ := hc F m d
  have : CharZero F.Carrier :=
    charZero_of_injective_algebraMap (algebraMap (Padic p) F.Carrier).injective
  have h := EvenOrthogonal.parabolicComponentStatement F.Carrier m d s
  have hst : ¬s.Stable := fun h' => (h.2.1.mp h').elim hw hl
  rw [← (hp s).1, ← hs, (h.2.2.2.2 hst).1]
  exact Subgroup.map_mono inf_le_left

/-- The parabolic of `SO_{2m+2}` cut out of the standard parabolic of `s` in `O_{2m+2}`. -/
abbrev specialParabolic (hf : FullParabolicStatement.{u}) (s : StandardFlag m d) :
    Parabolic (special m d) :=
  Component.part (D := fullParabolic hf F s) (fullN_le_special s)

theorem mem_specialParabolic_P (hf : FullParabolicStatement.{u}) (s : StandardFlag m d)
    (h : special m d) :
    h ∈ (specialParabolic hf s).P ↔
      specialEquiv F m d h ∈ (standardParabolic F (stableFlag s)).P := Iff.rfl

theorem mem_specialParabolic_M (hf : FullParabolicStatement.{u}) (s : StandardFlag m d)
    (h : special m d) :
    h ∈ (specialParabolic hf s).M ↔
      specialEquiv F m d h ∈ (standardParabolic F (stableFlag s)).M := Iff.rfl

theorem mem_specialParabolic_N (hf : FullParabolicStatement.{u}) (s : StandardFlag m d)
    (h : special m d) :
    h ∈ (specialParabolic hf s).N ↔
      specialEquiv F m d h ∈ (standardParabolic F (stableFlag s)).N := Iff.rfl

end Langlands.Endoscopy.ClassicalTits.Even
