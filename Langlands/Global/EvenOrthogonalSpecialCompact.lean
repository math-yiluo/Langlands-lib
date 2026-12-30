import Langlands.Global.EvenOrthogonalGroupScheme
import Langlands.Global.FiniteAdelicGL.LocalFactor
import Langlands.BruhatTits.SpecialCompact.Properties
import Langlands.Geometry.Building.FullValidity.Assignment
import Langlands.Endoscopy.Classical.EvenOrthogonalRationalChart

/-!
# Square classes, special maximal compact subgroups and integral subgroups of the quasi-split even orthogonal groups

For a unit `a` of a field `L`, the diagonal matrix `squareScaling m a` (entry `a⁻¹` at the second
coordinate of the binary plane, `1` elsewhere) conjugates the matrix model
`EvenOrthogonal.MatrixModel.points m d` onto `EvenOrthogonal.MatrixModel.points m (d * a ^ 2)`,
preserving every block upper triangular, block lower triangular and block diagonal pattern.
Composed with `soPointsHomeomorph`, this identifies `points m d_u` with the `K_u`-points of
`evenSO K m d` whenever the image of `d` is `d_u a²` (`scaledPointsHomeomorph`).

At a `p`-adic field `F`, `IsSpecialMaximalCompact F m d K` requires a special vertex whose
compact stabilizer is `K`, adapted to the standard maximal split torus of the matrix model
(the diagonal torus on the outer hyperbolic pairs, together with the split torus of the binary
plane when `d` is a square) and to the generic cocharacter whose parabolic is the standard
minimal parabolic. `IsPlaceSpecialMaximalCompact m d v K` asks this of a subgroup of the
`K_v`-points of `evenSO K m d` at every presentation of the completion. `integralSubgroup K m d v`
is the stabilizer of the identity lattice.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology
open scoped Matrix CategoryTheory.MonObj

namespace Langlands.Global.EvenOrthogonalGroupScheme

open _root_.Langlands.Global _root_.Langlands.GroupScheme _root_.Langlands.GroupScheme.GeneralLinear
  _root_.Langlands.Endoscopy _root_.Langlands.Endoscopy.SelfDualBlocks
open _root_.Langlands.Endoscopy.EvenOrthogonal.MatrixModel (Coord mid mid' pairPerm gramCoeff
  gramUnit)

section Scaling

variable {L : Type u} [Field L] (m : ℕ)

/-- The diagonal entries of the square-class scaling: `a⁻¹` at the second coordinate `mid' m` of
the binary plane and `1` at every other coordinate. -/
def scaleCoeff (a : Lˣ) (y : Coord m) : Lˣ :=
  if y = mid' m then a⁻¹ else 1

/-- The invertible diagonal matrix `h_a = diag (scaleCoeff m a)`. -/
def squareScaling (a : Lˣ) : GeneralLinear (SplitBC.size .sp (m + 1)) L where
  val := Matrix.diagonal fun y => (scaleCoeff m a y : L)
  inv := Matrix.diagonal fun y => (((scaleCoeff m a y)⁻¹ : Lˣ) : L)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext y
    exact Units.mul_inv _
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext y
    exact Units.inv_mul _

theorem squareScaling_val (a : Lˣ) :
    ((squareScaling m a : GeneralLinear _ L) : Matrix (Coord m) (Coord m) L) =
      Matrix.diagonal fun y => (scaleCoeff m a y : L) :=
  rfl

theorem squareScaling_inv_val (a : Lˣ) :
    (((squareScaling m a)⁻¹ : GeneralLinear _ L) : Matrix (Coord m) (Coord m) L) =
      Matrix.diagonal fun y => (((scaleCoeff m a y)⁻¹ : Lˣ) : L) :=
  rfl

variable {m}

/-- Conjugation by `h_a` rescales the entry `(x, y)` by `s_x s_y⁻¹`. -/
theorem squareScaling_conj_apply (a : Lˣ) (g : GeneralLinear (SplitBC.size .sp (m + 1)) L)
    (x y : Coord m) :
    ((squareScaling m a * g * (squareScaling m a)⁻¹ : GeneralLinear _ L) :
        Matrix (Coord m) (Coord m) L) x y =
      (scaleCoeff m a x : L) * (g : Matrix (Coord m) (Coord m) L) x y *
        ((scaleCoeff m a y)⁻¹ : Lˣ) := by
  rw [Units.val_mul, Units.val_mul, squareScaling_val, squareScaling_inv_val,
    Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem squareScaling_conj_apply_eq_zero_iff (a : Lˣ)
    (g : GeneralLinear (SplitBC.size .sp (m + 1)) L) (x y : Coord m) :
    ((squareScaling m a * g * (squareScaling m a)⁻¹ : GeneralLinear _ L) :
        Matrix (Coord m) (Coord m) L) x y = 0 ↔ (g : Matrix (Coord m) (Coord m) L) x y = 0 := by
  rw [squareScaling_conj_apply]
  simp only [mul_eq_zero, Units.ne_zero, false_or, or_false]

theorem squareScaling_conj_apply_eq_one_apply_iff (a : Lˣ)
    (g : GeneralLinear (SplitBC.size .sp (m + 1)) L) (x y : Coord m) :
    ((squareScaling m a * g * (squareScaling m a)⁻¹ : GeneralLinear _ L) :
        Matrix (Coord m) (Coord m) L) x y = (1 : Matrix (Coord m) (Coord m) L) x y ↔
      (g : Matrix (Coord m) (Coord m) L) x y = (1 : Matrix (Coord m) (Coord m) L) x y := by
  by_cases h : x = y
  · subst h
    rw [squareScaling_conj_apply, mul_right_comm, Units.mul_inv, one_mul]
  · rw [Matrix.one_apply_ne h]
    exact squareScaling_conj_apply_eq_zero_iff a g x y

variable (lab : Coord m → ℤ) (a : Lˣ) (g : GeneralLinear (SplitBC.size .sp (m + 1)) L)

theorem isUpper_squareScaling_conj_iff :
    SelfDualBlocks.IsUpper lab ((squareScaling m a * g * (squareScaling m a)⁻¹ : GeneralLinear _ L) :
        Matrix (Coord m) (Coord m) L) ↔ SelfDualBlocks.IsUpper lab (g : Matrix (Coord m) (Coord m) L) := by
  simp only [SelfDualBlocks.IsUpper, squareScaling_conj_apply_eq_zero_iff]

theorem isLower_squareScaling_conj_iff :
    SelfDualBlocks.IsLower lab ((squareScaling m a * g * (squareScaling m a)⁻¹ : GeneralLinear _ L) :
        Matrix (Coord m) (Coord m) L) ↔ SelfDualBlocks.IsLower lab (g : Matrix (Coord m) (Coord m) L) := by
  simp only [SelfDualBlocks.IsLower, squareScaling_conj_apply_eq_zero_iff]

theorem isBlockDiagonal_squareScaling_conj_iff :
    SelfDualBlocks.IsBlockDiagonal lab ((squareScaling m a * g * (squareScaling m a)⁻¹ : GeneralLinear _ L) :
        Matrix (Coord m) (Coord m) L) ↔
      SelfDualBlocks.IsBlockDiagonal lab (g : Matrix (Coord m) (Coord m) L) := by
  simp only [SelfDualBlocks.IsBlockDiagonal, squareScaling_conj_apply_eq_zero_iff]

theorem isUnitDiagonal_squareScaling_conj_iff :
    SelfDualBlocks.IsUnitDiagonal lab ((squareScaling m a * g * (squareScaling m a)⁻¹ : GeneralLinear _ L) :
        Matrix (Coord m) (Coord m) L) ↔
      SelfDualBlocks.IsUnitDiagonal lab (g : Matrix (Coord m) (Coord m) L) := by
  simp only [SelfDualBlocks.IsUnitDiagonal, squareScaling_conj_apply_eq_one_apply_iff]

variable {lab} (hlab : Monotone lab)
include hlab

theorem squareScaling_conj_mem_parabolic_iff :
    squareScaling m a * g * (squareScaling m a)⁻¹ ∈ (shape lab).parabolic L ↔
      g ∈ (shape lab).parabolic L := by
  rw [mem_parabolic_iff L hlab, mem_parabolic_iff L hlab, isUpper_squareScaling_conj_iff]

theorem squareScaling_conj_mem_oppositeParabolic_iff :
    squareScaling m a * g * (squareScaling m a)⁻¹ ∈ (shape lab).oppositeParabolic L ↔
      g ∈ (shape lab).oppositeParabolic L := by
  rw [mem_oppositeParabolic_iff L hlab, mem_oppositeParabolic_iff L hlab,
    isLower_squareScaling_conj_iff]

theorem squareScaling_conj_mem_leviSubgroup_iff :
    squareScaling m a * g * (squareScaling m a)⁻¹ ∈ (shape lab).leviSubgroup L ↔
      g ∈ (shape lab).leviSubgroup L := by
  rw [mem_leviSubgroup_iff L hlab, mem_leviSubgroup_iff L hlab,
    isBlockDiagonal_squareScaling_conj_iff]

theorem squareScaling_conj_mem_unipotentSubgroup_iff :
    squareScaling m a * g * (squareScaling m a)⁻¹ ∈ (shape lab).unipotentSubgroup L ↔
      g ∈ (shape lab).unipotentSubgroup L := by
  rw [mem_unipotentSubgroup_iff L hlab, mem_unipotentSubgroup_iff L hlab,
    isUpper_squareScaling_conj_iff, isUnitDiagonal_squareScaling_conj_iff]

theorem squareScaling_conj_mem_oppositeUnipotentSubgroup_iff :
    squareScaling m a * g * (squareScaling m a)⁻¹ ∈ (shape lab).oppositeUnipotentSubgroup L ↔
      g ∈ (shape lab).oppositeUnipotentSubgroup L := by
  rw [mem_oppositeUnipotentSubgroup_iff L hlab, mem_oppositeUnipotentSubgroup_iff L hlab,
    isLower_squareScaling_conj_iff, isUnitDiagonal_squareScaling_conj_iff]

omit hlab

variable [NeZero (2 : L)]

/-- `h_aᵀ J_{d a²} h_a = J_d` for the Gram matrices `J = gramUnit m _`. -/
theorem gramUnit_scale (d : Lˣ) :
    (Langlands.GeneralLinear.inverseTranspose _ L (squareScaling m a))⁻¹ *
        gramUnit m (d * a ^ 2) * squareScaling m a = gramUnit m d := by
  have ha : (a : L) ≠ 0 := a.ne_zero
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, ← map_inv, Langlands.GeneralLinear.inverseTranspose_coe,
    inv_inv, squareScaling_val, Matrix.diagonal_transpose]
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, gramUnit, gramUnit, monomial_apply,
    monomial_apply]
  by_cases hxy : x = pairPerm m y
  · subst hxy
    simp only [↓reduceIte]
    by_cases hy : y = mid m
    · subst hy
      simp [scaleCoeff, gramCoeff, EvenOrthogonal.MatrixModel.pairPerm_mid,
        EvenOrthogonal.MatrixModel.mid_ne_mid']
    · by_cases hy' : y = mid' m
      · subst hy'
        simp only [scaleCoeff, gramCoeff, EvenOrthogonal.MatrixModel.pairPerm_mid', ↓reduceIte,
          (EvenOrthogonal.MatrixModel.mid_ne_mid' m).symm]
        simp only [Units.val_inv_eq_inv_val, Units.val_neg, Units.val_mul, Units.val_pow_eq_pow_val,
          Units.val_mk0]
        field_simp
      · have hx : pairPerm m y ≠ mid' m := fun h =>
          hy' ((pairPerm m).injective (h.trans (EvenOrthogonal.MatrixModel.pairPerm_mid' m).symm))
        simp [scaleCoeff, gramCoeff, hy, hy', hx]
  · simp only [hxy, ↓reduceIte, mul_zero, zero_mul]

variable (m) in
/-- Conjugation by `h_a` carries `points m d` onto `points m (d * a ^ 2)`. -/
theorem squareScaling_conj_mem_points_iff (d : Lˣ) :
    squareScaling m a * g * (squareScaling m a)⁻¹ ∈
        EvenOrthogonal.MatrixModel.points m (d * a ^ 2) ↔
      g ∈ EvenOrthogonal.MatrixModel.points m d := by
  rw [EvenOrthogonal.MatrixModel.conj_mem_points_iff, gramUnit_scale,
    EvenOrthogonal.MatrixModel.mem_points_iff]

end Scaling

section ConjTopology

variable {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]

/-- Conjugation `x ↦ g x g⁻¹` as an isomorphism of topological groups. -/
def conjContinuousMulEquiv (g : G) : G ≃ₜ* G where
  toMulEquiv := MulAut.conj g
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
  continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const

theorem conjContinuousMulEquiv_apply (g x : G) : conjContinuousMulEquiv g x = g * x * g⁻¹ :=
  rfl

end ConjTopology

section Transport

variable {L : Type u} [Field L] [NeZero (2 : L)] [TopologicalSpace L] [IsTopologicalRing L]
  (m : ℕ)

/-- The square-class isomorphism `points m d ≃ₜ* points m (d * a ^ 2)`, `g ↦ h_a g h_a⁻¹`. -/
def squareClassHomeomorph (d a : Lˣ) :
    EvenOrthogonal.MatrixModel.points m d ≃ₜ* EvenOrthogonal.MatrixModel.points m (d * a ^ 2) :=
  QuotientIntegration.subgroupContinuousMulEquiv (conjContinuousMulEquiv (squareScaling m a)) _ _
    fun g => squareScaling_conj_mem_points_iff m a g d

theorem squareClassHomeomorph_val (d a : Lˣ) (g : EvenOrthogonal.MatrixModel.points m d) :
    ((squareClassHomeomorph m d a g : EvenOrthogonal.MatrixModel.points m (d * a ^ 2)) :
        GeneralLinear (SplitBC.size .sp (m + 1)) L) =
      squareScaling m a * g * (squareScaling m a)⁻¹ :=
  rfl

variable {K : Type u} [Field K] [NumberField K] {m} {d : Kˣ} (i : Place K)
  (φ : L ≃+* placeCompletion K i) (hφ : Continuous φ) (hφ' : Continuous φ.symm) (du a : Lˣ)
  (hd : φ ↑(du * a ^ 2) = algebraMap K (placeCompletion K i) d)

/-- At a place `i` of `K`, for a ring isomorphism `φ : L ≃+* K_i` that is a homeomorphism and
units `d_u, a` of `L` with `φ (d_u a²) = d`: the matrix model `points m d_u` over `L` is
topologically isomorphic to the `K_i`-points of `evenSO K m d`, through `g ↦ h_a g h_a⁻¹`
followed by `soPointsHomeomorph`. -/
def scaledPointsHomeomorph :
    EvenOrthogonal.MatrixModel.points m du ≃ₜ* PlaceGroupPoints K (evenSO K m d) i :=
  (squareClassHomeomorph m du a).trans (soPointsHomeomorph i φ hφ hφ' hd)

variable {i}

/-- The matrix of the image of `g` is the entrywise image of `h_a g h_a⁻¹`. -/
theorem affinePointsEquiv_scaledPointsHomeomorph (g : EvenOrthogonal.MatrixModel.points m du) :
    (FormIsometry.affinePointsEquiv _ _ _ (scaledPointsHomeomorph i φ hφ hφ' du a hd g) :
        GL (Coord m) (placeCompletion K i)) =
      Matrix.GeneralLinearGroup.map φ.toRingHom
        (squareScaling m a * (g : GeneralLinear _ L) * (squareScaling m a)⁻¹) :=
  affinePointsEquiv_soPointsHomeomorph φ hφ hφ' hd _

variable (c : EvenOrthogonal.Cuts m)

/-- `scaledPointsHomeomorph` carries the block parabolic of the labels of `c.widen` onto the
points of the standard parabolic subgroup scheme of `evenSO K m d`. -/
theorem scaledPointsHomeomorph_mem_parabolic_iff (g : EvenOrthogonal.MatrixModel.points m du) :
    scaledPointsHomeomorph i φ hφ hφ' du a hd g ∈
        ((standardParabolic K m d True c).affinePointsTarget
          (standardParabolicHom K m d True c) (placeCompletion K i)).range ↔
      (g : GeneralLinear _ L) ∈ (shape (SplitBC.cutLabel .sp c.widen)).parabolic L := by
  rw [← squareScaling_conj_mem_parabolic_iff a _ (SplitBC.cutLabel_monotone c.widen)]
  exact soPointsHomeomorph_mem_parabolic_iff φ hφ hφ' hd c _

/-- The Levi version of `scaledPointsHomeomorph_mem_parabolic_iff`. -/
theorem scaledPointsHomeomorph_mem_levi_iff (g : EvenOrthogonal.MatrixModel.points m du) :
    scaledPointsHomeomorph i φ hφ hφ' du a hd g ∈
        ((standardLevi K m d True c).affinePointsTarget
          (standardLeviHom K m d True c ≫ standardParabolicHom K m d True c)
          (placeCompletion K i)).range ↔
      (g : GeneralLinear _ L) ∈ (shape (SplitBC.cutLabel .sp c.widen)).leviSubgroup L := by
  rw [← squareScaling_conj_mem_leviSubgroup_iff a _ (SplitBC.cutLabel_monotone c.widen)]
  exact soPointsHomeomorph_mem_levi_iff φ hφ hφ' hd c _

/-- The unipotent version of `scaledPointsHomeomorph_mem_parabolic_iff`. -/
theorem scaledPointsHomeomorph_mem_unipotent_iff (g : EvenOrthogonal.MatrixModel.points m du) :
    scaledPointsHomeomorph i φ hφ hφ' du a hd g ∈
        ((standardUnipotent K m d True c).affinePointsTarget
          (standardUnipotentHom K m d True c ≫ standardParabolicHom K m d True c)
          (placeCompletion K i)).range ↔
      (g : GeneralLinear _ L) ∈ (shape (SplitBC.cutLabel .sp c.widen)).unipotentSubgroup L := by
  rw [← squareScaling_conj_mem_unipotentSubgroup_iff a _ (SplitBC.cutLabel_monotone c.widen)]
  exact soPointsHomeomorph_mem_unipotent_iff φ hφ hφ' hd c _

end Transport

section FiniteTransport

open scoped Langlands.PadicField.CanonicalLocalField

variable {K : Type u} [Field K] [NumberField K] {m : ℕ} {d : Kˣ} (v : FinitePlace K) {p : ℕ}
  [Fact p.Prime] (F : PadicField.{u} p) (eF : F.Carrier ≃+* placeCompletion K (.inr v))
  (heF : Continuous eF) (heF' : Continuous eF.symm) (du a : F.Carrierˣ)
  (hd : eF ↑(du * a ^ 2) = algebraMap K (placeCompletion K (.inr v)) d) (c : EvenOrthogonal.Cuts m)

/-- At a finite place, `scaledPointsHomeomorph` carries the standard parabolic
`EvenOrthogonal.MatrixModel.standardParabolic` of the flag of cuts `c` without wing in
`points m d_u` onto the standard parabolic subgroup scheme of `evenSO K m d`. -/
theorem scaledPointsHomeomorph_mem_standardParabolic_iff
    (g : EvenOrthogonal.MatrixModel.points m du) :
    scaledPointsHomeomorph (.inr v) eF heF heF' du a hd g ∈
        ((standardParabolic K m d True c).affinePointsTarget
          (standardParabolicHom K m d True c) (placeCompletion K (.inr v))).range ↔
      g ∈ (EvenOrthogonal.MatrixModel.standardParabolic F
        (⟨c, none⟩ : EvenOrthogonal.StandardFlag m du)).P := by
  rw [scaledPointsHomeomorph_mem_parabolic_iff]
  simp only [EvenOrthogonal.MatrixModel.standardParabolic, Subgroup.mem_comap,
    Subgroup.coe_subtype, Aubert.General.mem_conjugateSubgroup]
  rw [basis_none, cells_none, inv_one, one_mul, mul_one]

/-- The Levi version of `scaledPointsHomeomorph_mem_standardParabolic_iff`. -/
theorem scaledPointsHomeomorph_mem_standardLevi_iff
    (g : EvenOrthogonal.MatrixModel.points m du) :
    scaledPointsHomeomorph (.inr v) eF heF heF' du a hd g ∈
        ((standardLevi K m d True c).affinePointsTarget
          (standardLeviHom K m d True c ≫ standardParabolicHom K m d True c)
          (placeCompletion K (.inr v))).range ↔
      g ∈ (EvenOrthogonal.MatrixModel.standardParabolic F
        (⟨c, none⟩ : EvenOrthogonal.StandardFlag m du)).M := by
  rw [scaledPointsHomeomorph_mem_levi_iff]
  simp only [EvenOrthogonal.MatrixModel.standardParabolic, Subgroup.mem_comap,
    Subgroup.coe_subtype, Aubert.General.mem_conjugateSubgroup]
  rw [basis_none, cells_none, inv_one, one_mul, mul_one]

/-- The unipotent version of `scaledPointsHomeomorph_mem_standardParabolic_iff`. -/
theorem scaledPointsHomeomorph_mem_standardUnipotent_iff
    (g : EvenOrthogonal.MatrixModel.points m du) :
    scaledPointsHomeomorph (.inr v) eF heF heF' du a hd g ∈
        ((standardUnipotent K m d True c).affinePointsTarget
          (standardUnipotentHom K m d True c ≫ standardParabolicHom K m d True c)
          (placeCompletion K (.inr v))).range ↔
      g ∈ (EvenOrthogonal.MatrixModel.standardParabolic F
        (⟨c, none⟩ : EvenOrthogonal.StandardFlag m du)).N := by
  rw [scaledPointsHomeomorph_mem_unipotent_iff]
  simp only [EvenOrthogonal.MatrixModel.standardParabolic, Subgroup.mem_comap,
    Subgroup.coe_subtype, Aubert.General.mem_conjugateSubgroup]
  rw [basis_none, cells_none, inv_one, one_mul, mul_one]

end FiniteTransport

section Special

open _root_.Langlands.Geometry.Building

/-- A compact stabilizer at a special vertex of the apartment of `i` in available
Bruhat–Tits data, with maximality, Weyl representatives and parabolic factorization. -/
def IsSpecialVertexCompact (L : Type u) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] {G : GroupScheme (Spec (CommRingCat.of L))}
    (hG : IsConnectedReductive G) {S : CommGroupScheme (Spec (CommRingCat.of L))}
    (i : S.toGrp ⟶ G) (ν : cocharacterLattice S) (H : Subgroup (rationalPoints G)) : Prop :=
  haveI : IsAffineHom G.X.hom := hG.isAffineHom
  BruhatTits.SpecialCompact.SpecialCompactProperties L i ν H ∧
    ∃ hi : IsMaximalSplitTorus i,
      haveI : Mono i.hom.hom.left := hi.isSplitSubtorus.mono
      ∃ (𝔅 : KPBuildingAssignment.{u}) (D : KPApartmentData i (localFieldOrder L)),
        𝔅.IsAvailableFor L G hG ∧
          (𝔅.datum L G hG).base.S = S ∧ HEq (𝔅.datum L G hG).base.i i ∧
          HEq (𝔅.datum L G hG).base.apartment D ∧
          ∃ x : D.Apartment, D.IsSpecialApartmentVertex x ∧ H = D.specialCompactSubgroup x

open scoped Langlands.PadicField.CanonicalLocalField

attribute [local instance] SplitBC.padic_charZero

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (dv : F.Carrierˣ)

/-- `Kv` is the compact stabilizer of a special vertex and has the properties
`BruhatTits.SpecialCompact.SpecialCompactProperties` adapted to the standard maximal split
torus of the matrix model and the generic cocharacter of the standard minimal parabolic: if `dv`
is not a square, the torus `GL_1^m` on the outer hyperbolic pairs (`Frame.binary`); if `z² = dv`,
the torus `GL_1^{m+1}` that also contains the split torus of the binary plane (`Frame.wing`). The
subgroup is pulled back to the rational points of `EvenOrthogonal.MatrixModel.scheme m dv` along
`EvenOrthogonal.MatrixModel.equiv`. -/
def IsSpecialMaximalCompact (Kv : Subgroup (EvenOrthogonal.MatrixModel.points m dv)) : Prop :=
  haveI := (EvenOrthogonal.MatrixModel.reductive m dv).isAffineHom
  (¬IsSquare dv.val →
    IsSpecialVertexCompact F.Carrier (EvenOrthogonal.MatrixModel.reductive m dv)
      (EvenOrthogonal.MatrixModel.Frame.binary m dv).torus
      (OuterDiagonal.weight (SplitBC.size .sp (m + 1)) m F.Carrier
        (OuterDiagonal.exponent (SplitBC.size .sp (m + 1)) m)
        (EvenOrthogonal.MatrixModel.Frame.binary m dv).room)
      (Kv.comap (EvenOrthogonal.MatrixModel.equiv m dv).toMulEquiv.toMonoidHom)) ∧
  ∀ z : {z : F.Carrier // z ^ 2 = dv.val},
    IsSpecialVertexCompact F.Carrier (EvenOrthogonal.MatrixModel.reductive m dv)
      (EvenOrthogonal.MatrixModel.Frame.wing m z).torus
      (OuterDiagonal.weight (SplitBC.size .sp (m + 1)) (m + 1) F.Carrier
        (OuterDiagonal.exponent (SplitBC.size .sp (m + 1)) (m + 1))
        (EvenOrthogonal.MatrixModel.Frame.wing m z).room)
      (Kv.comap (EvenOrthogonal.MatrixModel.equiv m dv).toMulEquiv.toMonoidHom)

end Special

section Global

open scoped Langlands.PadicField.CanonicalLocalField

variable (K : Type u) [Field K] [NumberField K] (m : ℕ) (d : Kˣ)

/-- At a finite place `v`, the matrix of a `K_v`-point of `evenSO K m d`. -/
def matrixHom (v : FinitePlace K) :
    PlaceGroupPoints K (evenSO K m d) (.inr v) →* GL (Coord m) (placeCompletion K (.inr v)) :=
  (FormIsometry.subgroup (R := CommRingCat.of K) (gram K m d) True
      (placeCompletion K (.inr v))).subtype.comp
    (FormIsometry.affinePointsEquiv (R := CommRingCat.of K) (gram K m d) True
      (placeCompletion K (.inr v))).toMonoidHom

/-- The integral subgroup of `evenSO K m d (K_v)`: the elements whose matrix lies in
`GL_{2m+2}(𝒪_v)`, that is, the stabilizer of the identity lattice `𝒪_v^{2m+2}`. -/
def integralSubgroup (v : FinitePlace K) :
    Subgroup (PlaceGroupPoints K (evenSO K m d) (.inr v)) :=
  ((FiniteAdelicGL.localIntegral K (SplitBC.size .sp (m + 1)) v).toSubgroup :
      Subgroup (GL (Coord m) (placeCompletion K (.inr v)))).comap
    (matrixHom K m d v)

theorem mem_integralSubgroup_iff (v : FinitePlace K)
    (g : PlaceGroupPoints K (evenSO K m d) (.inr v)) :
    g ∈ integralSubgroup K m d v ↔
      (∀ i j, matrixHom K m d v g i j ∈ v.adicCompletionIntegers K) ∧
        ∀ i j, (matrixHom K m d v g)⁻¹ i j ∈ v.adicCompletionIntegers K :=
  Iff.rfl

variable {K}

/-- A subgroup `Kv` of `evenSO K m d (K_v)` at a finite place `v` is special maximal compact in
every presentation of the completion: for every `p`-adic field `F`, ring isomorphism
`eF : F ≃+* K_v` that is a homeomorphism and unit `dv` of `F` with `eF dv = d`, the preimage of
`Kv` in `points m dv` under `soPointsHomeomorph` satisfies `IsSpecialMaximalCompact`. -/
def IsPlaceSpecialMaximalCompact (v : FinitePlace K)
    (Kv : Subgroup (PlaceGroupPoints K (evenSO K m d) (.inr v))) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (eF : F.Carrier ≃+* placeCompletion K (.inr v))
    (heF : Continuous eF) (heF' : Continuous eF.symm) (dv : F.Carrierˣ)
    (hd : eF dv = algebraMap K (placeCompletion K (.inr v)) d),
    IsSpecialMaximalCompact F m dv
      (Kv.comap (soPointsHomeomorph (.inr v) eF heF heF' hd).toMulEquiv.toMonoidHom)

end Global

end Langlands.Global.EvenOrthogonalGroupScheme
