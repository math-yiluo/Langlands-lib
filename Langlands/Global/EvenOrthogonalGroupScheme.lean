import Langlands.Global.ClassicalMatrixModel
import Langlands.Endoscopy.Classical.EvenOrthogonalJacquetCell
import Langlands.Endoscopy.Classical.TitsEvenFull

/-! # The quasi-split even orthogonal groups over a field as group schemes

For a field `K` with `2 ≠ 0` and `d ∈ Kˣ`, `evenSO K m d` and `evenO K m d` are the isometry
group schemes over `Spec K` of the Gram matrix `EvenOrthogonal.MatrixModel.gramUnit m d`, with
and without the determinant cut: the quasi-split `SO_{2m+2}` and the full orthogonal group
`O_{2m+2}` of discriminant `d`. A ring isomorphism `φ : L ≃+* A` onto a `K`-algebra `A`
together with `d' ∈ Lˣ` mapping to the image of `d` in `A` identifies the matrix models
`EvenOrthogonal.MatrixModel.points m d'` and `ClassicalTits.Even.fullPoints m d'` over `L` with
the points over `A`, matching the standard parabolic, Levi and unipotent subgroups of the flags
without wing. At the places of a number field this is an isomorphism of topological groups.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology
open scoped Matrix CategoryTheory.MonObj

namespace Langlands.Global.EvenOrthogonalGroupScheme

open _root_.Langlands.Global _root_.Langlands.GroupScheme _root_.Langlands.GroupScheme.GeneralLinear
  _root_.Langlands.Endoscopy _root_.Langlands.Endoscopy.SelfDualBlocks
open _root_.Langlands.Endoscopy.EvenOrthogonal.MatrixModel (Coord)

section Transport

variable {K : Type u} [Field K]

/-- Transport of matrices along a ring isomorphism `φ : L ≃+* A` onto a `K`-algebra: the image
of `g` is an isometry of `J` over `A` exactly when `g` is an isometry of `J'` over `L`, provided
the two Gram matrices have the same image in `A`. -/
theorem map_mem_formIsometry_iff {n : Type} [Fintype n] [DecidableEq n] {L : Type*} [Field L]
    {A : Type u} [CommRing A] [Algebra K A] (φ : L ≃+* A) {J : Matrix n n K} {J' : Matrix n n L}
    (hJ : J.map (algebraMap K A) = J'.map φ) (sl : Prop) [Decidable sl] (g : GL n L) :
    Matrix.GeneralLinearGroup.map φ.toRingHom g ∈
        FormIsometry.subgroup (R := CommRingCat.of K) J sl A ↔
      (g : Matrix n n L)ᵀ * J' * (g : Matrix n n L) = J' ∧
        (sl → (g : Matrix n n L).det = 1) := by
  rw [FormIsometry.mem_subgroup_iff, hJ]
  have hv : ((Matrix.GeneralLinearGroup.map φ.toRingHom g : GL n A) : Matrix n n A) =
      (g : Matrix n n L).map φ := rfl
  have hinj : Function.Injective (φ.toRingHom.mapMatrix : Matrix n n L →+* Matrix n n A) :=
    fun x y h => by
      ext i j
      exact φ.injective (congrFun (congrFun h i) j)
  rw [hv]
  refine and_congr ?_ (imp_congr_right fun _ => ?_)
  · have h : ((g : Matrix n n L).map φ)ᵀ * φ.toRingHom.mapMatrix J' * (g : Matrix n n L).map φ =
        φ.toRingHom.mapMatrix ((g : Matrix n n L)ᵀ * J' * (g : Matrix n n L)) := by
      rw [map_mul, map_mul]
      rfl
    exact (Eq.congr h rfl).trans hinj.eq_iff
  · have h : ((g : Matrix n n L).map φ).det = φ (g : Matrix n n L).det :=
      (RingHom.map_det φ.toRingHom _).symm
    rw [h, ← map_one φ, φ.injective.eq_iff]

end Transport

variable (K : Type u) [Field K] [NeZero (2 : K)] (m : ℕ) (d : Kˣ)

/-- The Gram matrix `EvenOrthogonal.MatrixModel.gramUnit m d` over `K`. -/
abbrev gram : Matrix (EvenOrthogonal.MatrixModel.Coord m) (EvenOrthogonal.MatrixModel.Coord m) K :=
  (EvenOrthogonal.MatrixModel.gramUnit m d : GeneralLinear _ K)

/-- The isometry group scheme of `gram K m d`, cut by the determinant when `sl` holds. -/
abbrev groupScheme (sl : Prop) [Decidable sl] : GroupScheme (Spec (CommRingCat.of K)) :=
  FormIsometry.groupScheme (R := CommRingCat.of K) (gram K m d) sl

/-- The quasi-split special orthogonal group `SO_{2m+2}` of discriminant `d` over `K`. -/
abbrev evenSO : GroupScheme (Spec (CommRingCat.of K)) :=
  groupScheme K m d True

/-- The full orthogonal group `O_{2m+2}` of discriminant `d` over `K`. -/
abbrev evenO : GroupScheme (Spec (CommRingCat.of K)) :=
  groupScheme K m d False

variable {K m d}

/-- The Gram matrix has entries `0`, `1`, `2` and `-2d`, so its images in `S` agree when the
discriminants do. -/
theorem gram_map_eq {L S : Type*} [Field L] [NeZero (2 : L)] [CommRing S] (f : K →+* S)
    (g : L →+* S) {d' : Lˣ} (hd : g d' = f d) :
    (gram K m d).map f = (gram L m d').map g := by
  ext x y
  simp only [Matrix.map_apply, gram, EvenOrthogonal.MatrixModel.gramUnit, monomial_apply,
    EvenOrthogonal.MatrixModel.gramCoeff]
  have h2 : f 2 = g 2 := by rw [map_ofNat f 2, map_ofNat g 2]
  split_ifs <;> simp [hd, h2]

/-- Membership in the matrix model of `SO_{2m+2}`, unfolded. -/
theorem mem_points_iff {L : Type*} [Field L] [NeZero (2 : L)] (d' : Lˣ)
    (g : GeneralLinear (SplitBC.size .sp (m + 1)) L) :
    g ∈ EvenOrthogonal.MatrixModel.points m d' ↔
      (g : Matrix (Coord m) (Coord m) L)ᵀ * gram L m d' * (g : Matrix (Coord m) (Coord m) L) = gram L m d' ∧
        (True → (g : Matrix (Coord m) (Coord m) L).det = 1) := by
  rw [EvenOrthogonal.MatrixModel.points, Subgroup.mem_inf, UnitaryGroup.mem_ofForm_iff,
    AlgHom.coe_id, Matrix.map_id, MonoidHom.mem_ker, Units.ext_iff, forall_const]
  rfl

/-- Membership in the matrix model of `O_{2m+2}`, unfolded. -/
theorem mem_fullPoints_iff {L : Type*} [Field L] [NeZero (2 : L)] (d' : Lˣ)
    (g : GeneralLinear (SplitBC.size .sp (m + 1)) L) :
    g ∈ ClassicalTits.Even.fullPoints m d' ↔
      (g : Matrix (Coord m) (Coord m) L)ᵀ * gram L m d' * (g : Matrix (Coord m) (Coord m) L) = gram L m d' ∧
        (False → (g : Matrix (Coord m) (Coord m) L).det = 1) := by
  rw [ClassicalTits.Even.fullPoints, UnitaryGroup.mem_ofForm_iff, AlgHom.coe_id, Matrix.map_id,
    false_implies, and_true]

/-- Transport along `φ : L ≃+* A` matches the matrix model of `SO_{2m+2}` over `L`, for a
discriminant `d'` with the same image as `d`, with the points of `evenSO K m d` over `A`. -/
theorem map_mem_subgroup_iff_points {L : Type*} [Field L] [NeZero (2 : L)] {A : Type u}
    [CommRing A] [Algebra K A] (φ : L ≃+* A) {d' : Lˣ} (hd : φ d' = algebraMap K A d)
    (g : GeneralLinear (SplitBC.size .sp (m + 1)) L) :
    Matrix.GeneralLinearGroup.map φ.toRingHom g ∈
        FormIsometry.subgroup (R := CommRingCat.of K) (gram K m d) True A ↔
      g ∈ EvenOrthogonal.MatrixModel.points m d' := by
  rw [map_mem_formIsometry_iff φ (gram_map_eq (algebraMap K A) φ.toRingHom hd), mem_points_iff]

/-- Transport along `φ : L ≃+* A` matches the matrix model of `O_{2m+2}` over `L` with the
points of `evenO K m d` over `A`. -/
theorem map_mem_subgroup_iff_fullPoints {L : Type*} [Field L] [NeZero (2 : L)] {A : Type u}
    [CommRing A] [Algebra K A] (φ : L ≃+* A) {d' : Lˣ} (hd : φ d' = algebraMap K A d)
    (g : GeneralLinear (SplitBC.size .sp (m + 1)) L) :
    Matrix.GeneralLinearGroup.map φ.toRingHom g ∈
        FormIsometry.subgroup (R := CommRingCat.of K) (gram K m d) False A ↔
      g ∈ ClassicalTits.Even.fullPoints m d' := by
  rw [map_mem_formIsometry_iff φ (gram_map_eq (algebraMap K A) φ.toRingHom hd),
    mem_fullPoints_iff]

variable (K m d)

/-- Over a field extension `L` of `K`, the points of `evenSO K m d` form the matrix model of
discriminant the image of `d`. -/
theorem subgroup_eq_points (L : Type u) [Field L] [Algebra K L] [NeZero (2 : L)] :
    FormIsometry.subgroup (R := CommRingCat.of K) (gram K m d) True L =
      EvenOrthogonal.MatrixModel.points m (Units.map (algebraMap K L) d) := by
  ext g
  exact map_mem_subgroup_iff_points (RingEquiv.refl L) rfl g

/-- Over a field extension `L` of `K`, the points of `evenO K m d` form the full orthogonal
group of discriminant the image of `d`. -/
theorem subgroup_eq_fullPoints (L : Type u) [Field L] [Algebra K L] [NeZero (2 : L)] :
    FormIsometry.subgroup (R := CommRingCat.of K) (gram K m d) False L =
      ClassicalTits.Even.fullPoints m (Units.map (algebraMap K L) d) := by
  ext g
  exact map_mem_subgroup_iff_fullPoints (RingEquiv.refl L) rfl g

section Parabolic

variable (sl : Prop) [Decidable sl] (c : EvenOrthogonal.Cuts m)

/-- The standard parabolic subgroup scheme of the flag of cuts `c` without wing: the block
parabolic of the labels `SplitBC.cutLabel .sp c.widen`. -/
abbrev standardParabolic : GroupScheme (Spec (CommRingCat.of K)) :=
  FormIsometry.parabolic (R := CommRingCat.of K) (gram K m d) sl
    (ClassicalMatrixModel.cutWeight .sp (m + 1) c.widen)

/-- Its standard Levi subgroup scheme. -/
abbrev standardLevi : GroupScheme (Spec (CommRingCat.of K)) :=
  FormIsometry.levi (R := CommRingCat.of K) (gram K m d) sl
    (ClassicalMatrixModel.cutWeight .sp (m + 1) c.widen)

/-- Its unipotent radical. -/
abbrev standardUnipotent : GroupScheme (Spec (CommRingCat.of K)) :=
  FormIsometry.unipotent (R := CommRingCat.of K) (gram K m d) sl
    (ClassicalMatrixModel.cutWeight .sp (m + 1) c.widen)

/-- The closed inclusion of the standard parabolic into `groupScheme K m d sl`. -/
abbrev standardParabolicHom : standardParabolic K m d sl c ⟶ groupScheme K m d sl :=
  FormIsometry.parabolicHom _ _ _

/-- The closed inclusion of the standard Levi into the standard parabolic. -/
abbrev standardLeviHom : standardLevi K m d sl c ⟶ standardParabolic K m d sl c :=
  FormIsometry.leviHom _ _ _

/-- The closed inclusion of the unipotent radical into the standard parabolic. -/
abbrev standardUnipotentHom : standardUnipotent K m d sl c ⟶ standardParabolic K m d sl c :=
  FormIsometry.unipotentHom _ _ _

variable {K m d sl c}
variable {A : CommAlgCat.{u} (CommRingCat.of K)} {L : Type u} [CommRing L] (φ : L ≃+* A)
  (y : (groupScheme K m d sl).affinePoints A) (h : GeneralLinear (SplitBC.size .sp (m + 1)) L)

/-- A point whose matrix is the entrywise image of `h` lies in the standard parabolic exactly
when `h` lies in the block parabolic of the labels of `c.widen`. -/
theorem mem_range_parabolic_iff
    (hy : (FormIsometry.affinePointsEquiv _ _ A y : GL _ A) =
      Matrix.GeneralLinearGroup.map φ.toRingHom h) :
    y ∈ ((standardParabolic K m d sl c).affinePointsTarget
        (standardParabolicHom K m d sl c) A).range ↔
      h ∈ (shape (SplitBC.cutLabel .sp c.widen)).parabolic L := by
  rw [FormIsometry.mem_range_parabolicHom_iff, hy, show Matrix.GeneralLinearGroup.map φ.toRingHom h = glRingEquiv φ h from Units.ext rfl,
    glRingEquiv_mem_blockParabolicSubgroup_iff,
    mem_parabolic_iff L (SplitBC.cutLabel_monotone c.widen)]
  simp only [mem_blockParabolicSubgroup, ClassicalMatrixModel.cutWeight, neg_lt_neg_iff,
    SelfDualBlocks.IsUpper]

/-- The Levi version of `mem_range_parabolic_iff`. -/
theorem mem_range_levi_iff
    (hy : (FormIsometry.affinePointsEquiv _ _ A y : GL _ A) =
      Matrix.GeneralLinearGroup.map φ.toRingHom h) :
    y ∈ ((standardLevi K m d sl c).affinePointsTarget
        (standardLeviHom K m d sl c ≫ standardParabolicHom K m d sl c) A).range ↔
      h ∈ (shape (SplitBC.cutLabel .sp c.widen)).leviSubgroup L := by
  rw [FormIsometry.mem_range_levi_iff, hy, show Matrix.GeneralLinearGroup.map φ.toRingHom h = glRingEquiv φ h from Units.ext rfl,
    glRingEquiv_mem_blockLeviSubgroup_iff,
    mem_leviSubgroup_iff L (SplitBC.cutLabel_monotone c.widen)]
  simp only [mem_blockLeviSubgroup, ClassicalMatrixModel.cutWeight, ne_eq, neg_inj,
    SelfDualBlocks.IsBlockDiagonal]

/-- The unipotent version of `mem_range_parabolic_iff`. -/
theorem mem_range_unipotent_iff
    (hy : (FormIsometry.affinePointsEquiv _ _ A y : GL _ A) =
      Matrix.GeneralLinearGroup.map φ.toRingHom h) :
    y ∈ ((standardUnipotent K m d sl c).affinePointsTarget
        (standardUnipotentHom K m d sl c ≫ standardParabolicHom K m d sl c) A).range ↔
      h ∈ (shape (SplitBC.cutLabel .sp c.widen)).unipotentSubgroup L := by
  rw [FormIsometry.mem_range_unipotent_iff, hy, show Matrix.GeneralLinearGroup.map φ.toRingHom h = glRingEquiv φ h from Units.ext rfl,
    glRingEquiv_mem_blockUnipotentSubgroup_iff,
    mem_unipotentSubgroup_iff L (SplitBC.cutLabel_monotone c.widen)]
  simp only [mem_blockUnipotentSubgroup, ClassicalMatrixModel.cutWeight, neg_le_neg_iff]
  constructor
  · intro hg
    refine ⟨fun x z hxz => ?_, fun x z hxz => hg x z hxz.ge⟩
    rw [hg x z hxz.le, Matrix.one_apply_ne
      (fun he => hxz.ne (congrArg (SplitBC.cutLabel .sp c.widen) he.symm))]
  · rintro ⟨hu, hd⟩ x z hzx
    rcases hzx.eq_or_lt with e | l
    · exact hd x z e.symm
    · rw [hu x z l, Matrix.one_apply_ne
        (fun he => l.ne (congrArg (SplitBC.cutLabel .sp c.widen) he.symm))]

end Parabolic

section LocalParabolic

variable {L : Type u} [Field L] [NeZero (2 : L)] {d' : Lˣ} (c : EvenOrthogonal.Cuts m)

omit [NeZero (2 : L)] in
/-- A flag without wing is its own stable flag. -/
theorem stableFlag_none :
    ClassicalTits.Even.stableFlag (⟨c, none⟩ : EvenOrthogonal.StandardFlag m d') = ⟨c, none⟩ := by
  unfold ClassicalTits.Even.stableFlag
  split_ifs <;> rfl

theorem basis_none :
    EvenOrthogonal.MatrixModel.basis (⟨c, none⟩ : EvenOrthogonal.StandardFlag m d') = 1 := rfl

omit [NeZero (2 : L)] in
theorem cells_none :
    EvenOrthogonal.MatrixModel.cells (⟨c, none⟩ : EvenOrthogonal.StandardFlag m d') = c.widen :=
  rfl

/-- The standard parabolic of a flag without wing in `O_{2m+2}` is the block parabolic. -/
theorem mem_fullP_iff (g : ClassicalTits.Even.fullPoints m d') :
    g ∈ ClassicalTits.Even.fullP (⟨c, none⟩ : EvenOrthogonal.StandardFlag m d') ↔
      (g : GeneralLinear _ L) ∈ (shape (SplitBC.cutLabel .sp c.widen)).parabolic L := by
  rw [ClassicalTits.Even.fullP, Subgroup.mem_comap, stableFlag_none,
    Aubert.General.mem_conjugateSubgroup, basis_none, cells_none, inv_one, one_mul, mul_one]
  exact Iff.rfl

/-- The standard Levi of a flag without wing in `O_{2m+2}` is the block Levi. -/
theorem mem_fullM_iff (g : ClassicalTits.Even.fullPoints m d') :
    g ∈ ClassicalTits.Even.fullM (⟨c, none⟩ : EvenOrthogonal.StandardFlag m d') ↔
      (g : GeneralLinear _ L) ∈ (shape (SplitBC.cutLabel .sp c.widen)).leviSubgroup L := by
  rw [ClassicalTits.Even.fullM, Subgroup.mem_comap, stableFlag_none,
    Aubert.General.mem_conjugateSubgroup, basis_none, cells_none, inv_one, one_mul, mul_one]
  exact Iff.rfl

/-- The unipotent radical of a flag without wing in `O_{2m+2}` is the block unipotent
subgroup. -/
theorem mem_fullN_iff (g : ClassicalTits.Even.fullPoints m d') :
    g ∈ ClassicalTits.Even.fullN (⟨c, none⟩ : EvenOrthogonal.StandardFlag m d') ↔
      (g : GeneralLinear _ L) ∈ (shape (SplitBC.cutLabel .sp c.widen)).unipotentSubgroup L := by
  rw [ClassicalTits.Even.fullN, Subgroup.mem_comap, stableFlag_none,
    Aubert.General.mem_conjugateSubgroup, basis_none, cells_none, inv_one, one_mul, mul_one]
  exact Iff.rfl

end LocalParabolic

section Topology

variable {K m d} [NumberField K] {L : Type u} [Field L] [NeZero (2 : L)] [TopologicalSpace L]
  (i : Place K) (φ : L ≃+* placeCompletion K i) (hφ : Continuous φ) (hφ' : Continuous φ.symm)
  {d' : Lˣ} (hd : φ d' = algebraMap K (placeCompletion K i) d)

/-- At a place `i` of the number field `K`, for a ring isomorphism `φ : L ≃+* K_i` that is a
homeomorphism and carries `d'` to the image of `d`: the matrix model of `SO_{2m+2}` of
discriminant `d'` over `L` is topologically isomorphic to the group of `K_i`-points of
`evenSO K m d`, applying `φ` to the matrix entries. -/
def soPointsHomeomorph :
    EvenOrthogonal.MatrixModel.points m d' ≃ₜ* PlaceGroupPoints K (evenSO K m d) i :=
  (QuotientIntegration.subgroupContinuousMulEquiv
    (ClassicalMatrixModel.glEquiv (b := .sp) (n := m + 1) i φ hφ hφ') _ _
    (map_mem_subgroup_iff_points φ hd)).trans (FormIsometry.affinePointsHomeomorph _ _ _).symm

/-- The same for the full orthogonal group: `ClassicalTits.Even.fullPoints m d'` over `L` is
topologically isomorphic to the group of `K_i`-points of `evenO K m d`. -/
def oPointsHomeomorph :
    ClassicalTits.Even.fullPoints m d' ≃ₜ* PlaceGroupPoints K (evenO K m d) i :=
  (QuotientIntegration.subgroupContinuousMulEquiv
    (ClassicalMatrixModel.glEquiv (b := .sp) (n := m + 1) i φ hφ hφ') _ _
    (map_mem_subgroup_iff_fullPoints φ hd)).trans (FormIsometry.affinePointsHomeomorph _ _ _).symm

variable {i}

/-- The matrix of the image of `g` under `soPointsHomeomorph` is the entrywise image of the
matrix of `g`. -/
theorem affinePointsEquiv_soPointsHomeomorph (g : EvenOrthogonal.MatrixModel.points m d') :
    (FormIsometry.affinePointsEquiv _ _ _ (soPointsHomeomorph i φ hφ hφ' hd g) :
        GL (Coord m) (placeCompletion K i)) =
      Matrix.GeneralLinearGroup.map φ.toRingHom
        (g : GeneralLinear (SplitBC.size .sp (m + 1)) L) := by
  have h := (FormIsometry.affinePointsHomeomorph (R := CommRingCat.of K) (gram K m d)
    True (placeCompletion K i)).apply_symm_apply
      (QuotientIntegration.subgroupContinuousMulEquiv
        (ClassicalMatrixModel.glEquiv (b := .sp) (n := m + 1) i φ hφ hφ') _ _
        (map_mem_subgroup_iff_points φ hd) g)
  exact congrArg Subtype.val h

/-- The matrix of the image of `g` under `oPointsHomeomorph` is the entrywise image of the
matrix of `g`. -/
theorem affinePointsEquiv_oPointsHomeomorph (g : ClassicalTits.Even.fullPoints m d') :
    (FormIsometry.affinePointsEquiv _ _ _ (oPointsHomeomorph i φ hφ hφ' hd g) :
        GL (Coord m) (placeCompletion K i)) =
      Matrix.GeneralLinearGroup.map φ.toRingHom
        (g : GeneralLinear (SplitBC.size .sp (m + 1)) L) := by
  have h := (FormIsometry.affinePointsHomeomorph (R := CommRingCat.of K) (gram K m d)
    False (placeCompletion K i)).apply_symm_apply
      (QuotientIntegration.subgroupContinuousMulEquiv
        (ClassicalMatrixModel.glEquiv (b := .sp) (n := m + 1) i φ hφ hφ') _ _
        (map_mem_subgroup_iff_fullPoints φ hd) g)
  exact congrArg Subtype.val h

variable (c : EvenOrthogonal.Cuts m)

/-- `soPointsHomeomorph` carries the block parabolic of the labels of `c.widen` onto the
points of the standard parabolic subgroup scheme of `evenSO K m d`. -/
theorem soPointsHomeomorph_mem_parabolic_iff (g : EvenOrthogonal.MatrixModel.points m d') :
    soPointsHomeomorph i φ hφ hφ' hd g ∈ ((standardParabolic K m d True c).affinePointsTarget
        (standardParabolicHom K m d True c) (placeCompletion K i)).range ↔
      (g : GeneralLinear _ L) ∈ (shape (SplitBC.cutLabel .sp c.widen)).parabolic L :=
  mem_range_parabolic_iff φ _ _ (affinePointsEquiv_soPointsHomeomorph φ hφ hφ' hd g)

/-- The Levi version of `soPointsHomeomorph_mem_parabolic_iff`. -/
theorem soPointsHomeomorph_mem_levi_iff (g : EvenOrthogonal.MatrixModel.points m d') :
    soPointsHomeomorph i φ hφ hφ' hd g ∈ ((standardLevi K m d True c).affinePointsTarget
        (standardLeviHom K m d True c ≫ standardParabolicHom K m d True c)
        (placeCompletion K i)).range ↔
      (g : GeneralLinear _ L) ∈ (shape (SplitBC.cutLabel .sp c.widen)).leviSubgroup L :=
  mem_range_levi_iff φ _ _ (affinePointsEquiv_soPointsHomeomorph φ hφ hφ' hd g)

/-- The unipotent version of `soPointsHomeomorph_mem_parabolic_iff`. -/
theorem soPointsHomeomorph_mem_unipotent_iff (g : EvenOrthogonal.MatrixModel.points m d') :
    soPointsHomeomorph i φ hφ hφ' hd g ∈ ((standardUnipotent K m d True c).affinePointsTarget
        (standardUnipotentHom K m d True c ≫ standardParabolicHom K m d True c)
        (placeCompletion K i)).range ↔
      (g : GeneralLinear _ L) ∈ (shape (SplitBC.cutLabel .sp c.widen)).unipotentSubgroup L :=
  mem_range_unipotent_iff φ _ _ (affinePointsEquiv_soPointsHomeomorph φ hφ hφ' hd g)

/-- `oPointsHomeomorph` carries the block parabolic of the labels of `c.widen` onto the points
of the standard parabolic subgroup scheme of `evenO K m d`. -/
theorem oPointsHomeomorph_mem_parabolic_iff (g : ClassicalTits.Even.fullPoints m d') :
    oPointsHomeomorph i φ hφ hφ' hd g ∈ ((standardParabolic K m d False c).affinePointsTarget
        (standardParabolicHom K m d False c) (placeCompletion K i)).range ↔
      (g : GeneralLinear _ L) ∈ (shape (SplitBC.cutLabel .sp c.widen)).parabolic L :=
  mem_range_parabolic_iff φ _ _ (affinePointsEquiv_oPointsHomeomorph φ hφ hφ' hd g)

/-- The Levi version of `oPointsHomeomorph_mem_parabolic_iff`. -/
theorem oPointsHomeomorph_mem_levi_iff (g : ClassicalTits.Even.fullPoints m d') :
    oPointsHomeomorph i φ hφ hφ' hd g ∈ ((standardLevi K m d False c).affinePointsTarget
        (standardLeviHom K m d False c ≫ standardParabolicHom K m d False c)
        (placeCompletion K i)).range ↔
      (g : GeneralLinear _ L) ∈ (shape (SplitBC.cutLabel .sp c.widen)).leviSubgroup L :=
  mem_range_levi_iff φ _ _ (affinePointsEquiv_oPointsHomeomorph φ hφ hφ' hd g)

/-- The unipotent version of `oPointsHomeomorph_mem_parabolic_iff`. -/
theorem oPointsHomeomorph_mem_unipotent_iff (g : ClassicalTits.Even.fullPoints m d') :
    oPointsHomeomorph i φ hφ hφ' hd g ∈ ((standardUnipotent K m d False c).affinePointsTarget
        (standardUnipotentHom K m d False c ≫ standardParabolicHom K m d False c)
        (placeCompletion K i)).range ↔
      (g : GeneralLinear _ L) ∈ (shape (SplitBC.cutLabel .sp c.widen)).unipotentSubgroup L :=
  mem_range_unipotent_iff φ _ _ (affinePointsEquiv_oPointsHomeomorph φ hφ hφ' hd g)

end Topology

section Finite

open scoped Langlands.PadicField.CanonicalLocalField

variable {K m d} [NumberField K] (v : FinitePlace K) {p : ℕ} [Fact p.Prime]
  (F : PadicField.{u} p) (eF : F.Carrier ≃+* placeCompletion K (.inr v)) (heF : Continuous eF)
  (heF' : Continuous eF.symm) {d' : F.Carrierˣ}
  (hd : eF d' = algebraMap K (placeCompletion K (.inr v)) d) (c : EvenOrthogonal.Cuts m)

/-- At a finite place, the standard parabolic `EvenOrthogonal.MatrixModel.standardParabolic` of
the flag of cuts `c` without wing corresponds to the standard parabolic subgroup scheme of
`evenSO K m d`. -/
theorem soPointsHomeomorph_mem_standardParabolic_iff
    (g : EvenOrthogonal.MatrixModel.points m d') :
    soPointsHomeomorph (.inr v) eF heF heF' hd g ∈
        ((standardParabolic K m d True c).affinePointsTarget
          (standardParabolicHom K m d True c) (placeCompletion K (.inr v))).range ↔
      g ∈ (EvenOrthogonal.MatrixModel.standardParabolic F
        (⟨c, none⟩ : EvenOrthogonal.StandardFlag m d')).P := by
  rw [soPointsHomeomorph_mem_parabolic_iff]
  simp only [EvenOrthogonal.MatrixModel.standardParabolic, Subgroup.mem_comap,
    Subgroup.coe_subtype, Aubert.General.mem_conjugateSubgroup]
  rw [basis_none, cells_none, inv_one, one_mul, mul_one]

/-- The Levi version of `soPointsHomeomorph_mem_standardParabolic_iff`. -/
theorem soPointsHomeomorph_mem_standardLevi_iff
    (g : EvenOrthogonal.MatrixModel.points m d') :
    soPointsHomeomorph (.inr v) eF heF heF' hd g ∈
        ((standardLevi K m d True c).affinePointsTarget
          (standardLeviHom K m d True c ≫ standardParabolicHom K m d True c)
          (placeCompletion K (.inr v))).range ↔
      g ∈ (EvenOrthogonal.MatrixModel.standardParabolic F
        (⟨c, none⟩ : EvenOrthogonal.StandardFlag m d')).M := by
  rw [soPointsHomeomorph_mem_levi_iff]
  simp only [EvenOrthogonal.MatrixModel.standardParabolic, Subgroup.mem_comap,
    Subgroup.coe_subtype, Aubert.General.mem_conjugateSubgroup]
  rw [basis_none, cells_none, inv_one, one_mul, mul_one]

/-- The unipotent version of `soPointsHomeomorph_mem_standardParabolic_iff`. -/
theorem soPointsHomeomorph_mem_standardUnipotent_iff
    (g : EvenOrthogonal.MatrixModel.points m d') :
    soPointsHomeomorph (.inr v) eF heF heF' hd g ∈
        ((standardUnipotent K m d True c).affinePointsTarget
          (standardUnipotentHom K m d True c ≫ standardParabolicHom K m d True c)
          (placeCompletion K (.inr v))).range ↔
      g ∈ (EvenOrthogonal.MatrixModel.standardParabolic F
        (⟨c, none⟩ : EvenOrthogonal.StandardFlag m d')).N := by
  rw [soPointsHomeomorph_mem_unipotent_iff]
  simp only [EvenOrthogonal.MatrixModel.standardParabolic, Subgroup.mem_comap,
    Subgroup.coe_subtype, Aubert.General.mem_conjugateSubgroup]
  rw [basis_none, cells_none, inv_one, one_mul, mul_one]

/-- At a finite place, the standard parabolic `ClassicalTits.Even.fullP` of `O_{2m+2}` of the
flag of cuts `c` without wing corresponds to the standard parabolic subgroup scheme of
`evenO K m d`. -/
theorem oPointsHomeomorph_mem_fullP_iff (g : ClassicalTits.Even.fullPoints m d') :
    oPointsHomeomorph (.inr v) eF heF heF' hd g ∈
        ((standardParabolic K m d False c).affinePointsTarget
          (standardParabolicHom K m d False c) (placeCompletion K (.inr v))).range ↔
      g ∈ ClassicalTits.Even.fullP (⟨c, none⟩ : EvenOrthogonal.StandardFlag m d') := by
  rw [oPointsHomeomorph_mem_parabolic_iff, mem_fullP_iff]

/-- The Levi version of `oPointsHomeomorph_mem_fullP_iff`. -/
theorem oPointsHomeomorph_mem_fullM_iff (g : ClassicalTits.Even.fullPoints m d') :
    oPointsHomeomorph (.inr v) eF heF heF' hd g ∈
        ((standardLevi K m d False c).affinePointsTarget
          (standardLeviHom K m d False c ≫ standardParabolicHom K m d False c)
          (placeCompletion K (.inr v))).range ↔
      g ∈ ClassicalTits.Even.fullM (⟨c, none⟩ : EvenOrthogonal.StandardFlag m d') := by
  rw [oPointsHomeomorph_mem_levi_iff, mem_fullM_iff]

/-- The unipotent version of `oPointsHomeomorph_mem_fullP_iff`. -/
theorem oPointsHomeomorph_mem_fullN_iff (g : ClassicalTits.Even.fullPoints m d') :
    oPointsHomeomorph (.inr v) eF heF heF' hd g ∈
        ((standardUnipotent K m d False c).affinePointsTarget
          (standardUnipotentHom K m d False c ≫ standardParabolicHom K m d False c)
          (placeCompletion K (.inr v))).range ↔
      g ∈ ClassicalTits.Even.fullN (⟨c, none⟩ : EvenOrthogonal.StandardFlag m d') := by
  rw [oPointsHomeomorph_mem_unipotent_iff, mem_fullN_iff]

end Finite

end Langlands.Global.EvenOrthogonalGroupScheme
