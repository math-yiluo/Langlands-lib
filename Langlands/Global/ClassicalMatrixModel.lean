import Langlands.GroupScheme.FormIsometry
import Langlands.Global.AdelicGroupLocalPoints
import Langlands.Endoscopy.Classical.SplitBCParabolic
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.GroupScheme.Dynamic.GeneralLinearRationalPoints
import Langlands.Global.CompletionPadic
import Langlands.Endoscopy.Classical.SplitBCJacquetCell

/-! # Bilinear models of the split groups `Sp_{2n}` and `SO_{2n+1}` in characteristic zero

For a field `K`, `splitBC K b n` is the isometry group scheme over `Spec K` of the antidiagonal
Gram matrix `SplitBC.gram b n K`, cut by the determinant for the odd orthogonal family. Over
every field extension `A` of `K` its points are the matrix model `SplitBC.points b n A`, and its
intersections with the GL block subgroups for the weights `-SplitBC.cutLabel b c` use the
same matrix conditions as the local models. The classical group and standard subgroup
interpretations below are in Arthur's characteristic-zero setting. In characteristic two
the odd bilinear equations need not give the split odd quadratic group scheme.
For a number field `K`, a ring
isomorphism `φ : L ≃+* K_i` onto the completion at a place `i` that is a homeomorphism induces
a topological group isomorphism from `SplitBC.points b n L` onto the `K_i`-points of
`splitBC K b n`, matching the standard parabolic, Levi and unipotent subgroups; at a finite
place this applies to the local matrix models over `p`-adic fields.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology
open scoped Matrix CategoryTheory.MonObj

namespace Langlands.Global.ClassicalMatrixModel

open _root_.Langlands.Global _root_.Langlands.GroupScheme _root_.Langlands.GroupScheme.GeneralLinear
  _root_.Langlands.Endoscopy _root_.Langlands.Endoscopy.SelfDualBlocks

variable (K : Type u) [Field K] (b : SplitBC.Family) (n : ℕ)

/-- Bilinear isometry scheme of `SplitBC.gram b n K`, with the determinant cut for `.oddSO`.
In characteristic zero this is split `Sp_{2n}` (`.sp`) or `SO_{2n+1}` (`.oddSO`). -/
abbrev splitBC : GroupScheme (Spec (CommRingCat.of K)) :=
  FormIsometry.groupScheme (R := CommRingCat.of K) (SplitBC.gram b n K) (b = .oddSO)

variable {K b n}

/-- The Gram matrix has entries `0` and `±1`, so its images under ring maps agree. -/
theorem gram_map_eq {L S : Type*} [Field L] [CommRing S] (f : K →+* S) (g : L →+* S) :
    (SplitBC.gram b n K).map f = (SplitBC.gram b n L).map g := by
  ext i j
  simp only [Matrix.map_apply, SplitBC.gram, Matrix.of_apply]
  split_ifs <;> simp

/-- Membership in the matrix model, unfolded. -/
theorem mem_points_iff {L : Type*} [Field L] (g : GeneralLinear (SplitBC.size b n) L) :
    g ∈ SplitBC.points b n L ↔
      (g : SplitBC.Mat b n L)ᵀ * SplitBC.gram b n L * (g : SplitBC.Mat b n L) =
          SplitBC.gram b n L ∧ (b = .oddSO → (g : SplitBC.Mat b n L).det = 1) := by
  rw [SplitBC.points, Subgroup.mem_inf, UnitaryGroup.mem_ofForm_iff, AlgHom.coe_id, Matrix.map_id]
  split_ifs with h
  · simp only [MonoidHom.mem_ker, Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply,
      Units.val_one, h, forall_const]
  · simp only [Subgroup.mem_top, h, false_implies, and_true]

/-- Transport of matrices along a ring isomorphism `φ : L ≃+* A` matches the matrix model over
`L` with the points of `splitBC K b n` over the `K`-algebra `A`. -/
theorem map_mem_subgroup_iff {L : Type*} [Field L] {A : Type u} [CommRing A] [Algebra K A]
    (φ : L ≃+* A) (g : GeneralLinear (SplitBC.size b n) L) :
    Matrix.GeneralLinearGroup.map φ.toRingHom g ∈
        FormIsometry.subgroup (R := CommRingCat.of K) (SplitBC.gram b n K) (b = .oddSO) A ↔
      g ∈ SplitBC.points b n L := by
  rw [FormIsometry.mem_subgroup_iff, mem_points_iff,
    gram_map_eq (L := L) (algebraMap K A) φ.toRingHom]
  have hv : ((Matrix.GeneralLinearGroup.map φ.toRingHom g : GL (SplitBC.Index b n) A) :
      Matrix (SplitBC.Index b n) (SplitBC.Index b n) A) = (g : SplitBC.Mat b n L).map φ := rfl
  have hinj : Function.Injective (φ.toRingHom.mapMatrix :
      SplitBC.Mat b n L →+* Matrix (SplitBC.Index b n) (SplitBC.Index b n) A) :=
    fun x y h => by
      ext i j
      exact φ.injective (congrFun (congrFun h i) j)
  rw [hv]
  refine and_congr ?_ (imp_congr_right fun _ => ?_)
  · have h : ((g : SplitBC.Mat b n L).map φ)ᵀ * φ.toRingHom.mapMatrix (SplitBC.gram b n L) *
        (g : SplitBC.Mat b n L).map φ = φ.toRingHom.mapMatrix
          ((g : SplitBC.Mat b n L)ᵀ * SplitBC.gram b n L * (g : SplitBC.Mat b n L)) := by
      rw [map_mul, map_mul]
      rfl
    exact (Eq.congr h rfl).trans hinj.eq_iff
  · have h : ((g : SplitBC.Mat b n L).map φ).det = φ (g : SplitBC.Mat b n L).det :=
      (RingHom.map_det φ.toRingHom _).symm
    rw [h, ← map_one φ, φ.injective.eq_iff]

variable (K b n)

/-- Over a field extension `A` of `K`, the points of `splitBC K b n` form the matrix model. -/
theorem subgroup_eq_points (L : Type u) [Field L] [Algebra K L] :
    FormIsometry.subgroup (R := CommRingCat.of K) (SplitBC.gram b n K) (b = .oddSO) L =
      SplitBC.points b n L := by
  ext g
  exact map_mem_subgroup_iff (K := K) (RingEquiv.refl L) g

/-- The weights `-SplitBC.cutLabel b c` of the standard parabolic of the cuts `c`: a matrix
entry `(i, j)` of the block parabolic vanishes when the label of `j` is smaller than that of
`i`. -/
def cutWeight (c : EvenOrthogonal.Cuts n) (i : SplitBC.Index b n) : ℤ :=
  -SplitBC.cutLabel b c i

/-- The standard parabolic subgroup scheme of the cuts `c`. -/
abbrev standardParabolic (c : EvenOrthogonal.Cuts n) : GroupScheme (Spec (CommRingCat.of K)) :=
  FormIsometry.parabolic (R := CommRingCat.of K) (SplitBC.gram b n K) (b = .oddSO) (cutWeight b n c)

/-- Its standard Levi subgroup scheme. -/
abbrev standardLevi (c : EvenOrthogonal.Cuts n) : GroupScheme (Spec (CommRingCat.of K)) :=
  FormIsometry.levi (R := CommRingCat.of K) (SplitBC.gram b n K) (b = .oddSO) (cutWeight b n c)

/-- Intersection with the GL block unipotent subgroup, the radical in characteristic zero. -/
abbrev standardUnipotent (c : EvenOrthogonal.Cuts n) : GroupScheme (Spec (CommRingCat.of K)) :=
  FormIsometry.unipotent (R := CommRingCat.of K) (SplitBC.gram b n K) (b = .oddSO)
    (cutWeight b n c)

/-- The closed inclusion of the standard parabolic into `splitBC K b n`. -/
abbrev standardParabolicHom (c : EvenOrthogonal.Cuts n) :
    standardParabolic K b n c ⟶ splitBC K b n :=
  FormIsometry.parabolicHom _ _ _

/-- The closed inclusion of the standard Levi into the standard parabolic. -/
abbrev standardLeviHom (c : EvenOrthogonal.Cuts n) :
    standardLevi K b n c ⟶ standardParabolic K b n c :=
  FormIsometry.leviHom _ _ _

/-- The closed inclusion of the unipotent radical into the standard parabolic. -/
abbrev standardUnipotentHom (c : EvenOrthogonal.Cuts n) :
    standardUnipotent K b n c ⟶ standardParabolic K b n c :=
  FormIsometry.unipotentHom _ _ _

section Topology

variable {K b n} [NumberField K] {L : Type u} [Field L] [TopologicalSpace L] (i : Place K)

/-- The entrywise topological group isomorphism `GL_N(L) ≃ GL_N(A)` of a ring isomorphism that
is a homeomorphism. -/
def glEquiv (φ : L ≃+* placeCompletion K i) (hφ : Continuous φ) (hφ' : Continuous φ.symm) :
    GeneralLinear (SplitBC.size b n) L ≃ₜ* GL (SplitBC.Index b n) (placeCompletion K i) where
  toFun := Matrix.GeneralLinearGroup.map φ.toRingHom
  invFun := Matrix.GeneralLinearGroup.map φ.symm.toRingHom
  left_inv g := by ext i j; simp
  right_inv g := by ext i j; simp
  map_mul' := map_mul _
  continuous_toFun := Continuous.generalLinearGroup_map (f := φ.toRingHom) hφ
  continuous_invFun := Continuous.generalLinearGroup_map (f := φ.symm.toRingHom) hφ'

/-- The topological group isomorphism from the matrix model over `L` onto the points of
`splitBC K b n` over `A`, applying `φ` to the matrix entries. -/
def pointsHomeomorph (φ : L ≃+* placeCompletion K i) (hφ : Continuous φ)
    (hφ' : Continuous φ.symm) :
    SplitBC.points b n L ≃ₜ* PlaceGroupPoints K (splitBC K b n) i :=
  (QuotientIntegration.subgroupContinuousMulEquiv (glEquiv i φ hφ hφ') _ _
    (map_mem_subgroup_iff φ)).trans (FormIsometry.affinePointsHomeomorph _ _ _).symm

variable {i}

/-- The matrix of the image of `g` is the entrywise image of the matrix of `g`. -/
theorem affinePointsEquiv_pointsHomeomorph (φ : L ≃+* placeCompletion K i) (hφ : Continuous φ)
    (hφ' : Continuous φ.symm) (g : SplitBC.points b n L) :
    (FormIsometry.affinePointsEquiv _ _ _ (pointsHomeomorph i φ hφ hφ' g) :
        GL (SplitBC.Index b n) (placeCompletion K i)) =
      Matrix.GeneralLinearGroup.map φ.toRingHom (g : GeneralLinear (SplitBC.size b n) L) := by
  have h := (FormIsometry.affinePointsHomeomorph (R := CommRingCat.of K) (SplitBC.gram b n K)
    (b = .oddSO) (placeCompletion K i)).apply_symm_apply
      (QuotientIntegration.subgroupContinuousMulEquiv (glEquiv i φ hφ hφ') _ _
        (map_mem_subgroup_iff φ) g)
  exact congrArg Subtype.val h

omit [TopologicalSpace L] in
/-- Entrywise transport along `φ` is `glRingEquiv φ`. -/
theorem map_eq_glRingEquiv {A : Type u} [CommRing A] (φ : L ≃+* A)
    (g : GL (SplitBC.Index b n) L) :
    Matrix.GeneralLinearGroup.map φ.toRingHom g = glRingEquiv φ g :=
  Units.ext rfl

variable (c : EvenOrthogonal.Cuts n) (φ : L ≃+* placeCompletion K i) (hφ : Continuous φ)
  (hφ' : Continuous φ.symm)

/-- The isomorphism carries the standard parabolic of the matrix model onto the points of the
standard parabolic subgroup scheme. -/
theorem pointsHomeomorph_mem_parabolic_iff (g : SplitBC.points b n L) :
    pointsHomeomorph i φ hφ hφ' g ∈ ((standardParabolic K b n c).affinePointsTarget
        (standardParabolicHom K b n c) (placeCompletion K i)).range ↔
      (g : GeneralLinear (SplitBC.size b n) L) ∈ (shape (SplitBC.cutLabel b c)).parabolic L := by
  rw [FormIsometry.mem_range_parabolicHom_iff, affinePointsEquiv_pointsHomeomorph,
    map_eq_glRingEquiv, glRingEquiv_mem_blockParabolicSubgroup_iff,
    mem_parabolic_iff L (SplitBC.cutLabel_monotone c)]
  simp only [mem_blockParabolicSubgroup, cutWeight, neg_lt_neg_iff, SelfDualBlocks.IsUpper]

/-- The isomorphism carries the standard Levi subgroup of the matrix model onto the points of
the standard Levi subgroup scheme, viewed in `splitBC K b n`. -/
theorem pointsHomeomorph_mem_levi_iff (g : SplitBC.points b n L) :
    pointsHomeomorph i φ hφ hφ' g ∈ ((standardLevi K b n c).affinePointsTarget
        (standardLeviHom K b n c ≫ standardParabolicHom K b n c) (placeCompletion K i)).range ↔
      (g : GeneralLinear (SplitBC.size b n) L) ∈ (shape (SplitBC.cutLabel b c)).leviSubgroup L := by
  rw [FormIsometry.mem_range_levi_iff, affinePointsEquiv_pointsHomeomorph,
    map_eq_glRingEquiv, glRingEquiv_mem_blockLeviSubgroup_iff,
    mem_leviSubgroup_iff L (SplitBC.cutLabel_monotone c)]
  simp only [mem_blockLeviSubgroup, cutWeight, ne_eq, neg_inj, SelfDualBlocks.IsBlockDiagonal]

/-- The isomorphism carries the unipotent radical of the standard parabolic of the matrix model
onto the points of the standard unipotent subgroup scheme, viewed in `splitBC K b n`. -/
theorem pointsHomeomorph_mem_unipotent_iff (g : SplitBC.points b n L) :
    pointsHomeomorph i φ hφ hφ' g ∈ ((standardUnipotent K b n c).affinePointsTarget
        (standardUnipotentHom K b n c ≫ standardParabolicHom K b n c) (placeCompletion K i)).range ↔
      (g : GeneralLinear (SplitBC.size b n) L) ∈
        (shape (SplitBC.cutLabel b c)).unipotentSubgroup L := by
  rw [FormIsometry.mem_range_unipotent_iff, affinePointsEquiv_pointsHomeomorph,
    map_eq_glRingEquiv, glRingEquiv_mem_blockUnipotentSubgroup_iff,
    mem_unipotentSubgroup_iff L (SplitBC.cutLabel_monotone c)]
  simp only [mem_blockUnipotentSubgroup, cutWeight, neg_le_neg_iff]
  constructor
  · intro hg
    refine ⟨fun x y hxy => ?_, fun x y hxy => hg x y hxy.ge⟩
    rw [hg x y hxy.le, Matrix.one_apply_ne
      (fun he => hxy.ne (congrArg (SplitBC.cutLabel b c) he.symm))]
  · rintro ⟨hu, hd⟩ x y hyx
    rcases hyx.eq_or_lt with e | l
    · exact hd x y e.symm
    · rw [hu x y l, Matrix.one_apply_ne (fun he => l.ne (congrArg (SplitBC.cutLabel b c) he.symm))]

end Topology

section Finite

open scoped Langlands.PadicField.CanonicalLocalField

variable {K b n} [NumberField K] (v : FinitePlace K)

/-- The `p`-adic field `CompletionPadic.padicField v` has the completion `K_v` as carrier; this
is the identity of `K_v`. -/
def finiteCompletionEquiv :
    (CompletionPadic.padicField v).Carrier ≃+* placeCompletion K (.inr v) :=
  RingEquiv.refl (v.adicCompletion K)

/-- The identity of `K_v` is continuous from the canonical topology of the `p`-adic field
`CompletionPadic.padicField v` to the completion topology. -/
theorem continuous_finiteCompletionEquiv :
    @Continuous _ _ (CompletionPadic.padicField v).canonicalTopologicalData.topology _
      (finiteCompletionEquiv v) := by
  rw [← CompletionPadic.completion_topology_eq v]
  exact continuous_id

/-- The identity of `K_v` is continuous from the completion topology to the canonical topology
of the `p`-adic field `CompletionPadic.padicField v`. -/
theorem continuous_finiteCompletionEquiv_symm :
    @Continuous _ _ _ (CompletionPadic.padicField v).canonicalTopologicalData.topology
      (finiteCompletionEquiv v).symm := by
  rw [← CompletionPadic.completion_topology_eq v]
  exact continuous_id

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (eF : F.Carrier ≃+* placeCompletion K (.inr v))
  (heF : Continuous eF) (heF' : Continuous eF.symm)

/-- At a finite place `v`, a `p`-adic field `F` identified with the completion `K_v` by a ring
isomorphism `eF` that is a homeomorphism: the matrix model over `F` is topologically isomorphic
to the group of `K_v`-points of `splitBC K b n`. For `F = CompletionPadic.padicField v` one may
take `eF = finiteCompletionEquiv v`. -/
def finitePointsHomeomorph :
    SplitBC.points b n F.Carrier ≃ₜ* PlaceGroupPoints K (splitBC K b n) (.inr v) :=
  pointsHomeomorph (.inr v) eF heF heF'

variable (c : EvenOrthogonal.Cuts n)

/-- At a finite place, the standard parabolic `SplitBC.standardParabolic` of the local matrix
model corresponds to the standard parabolic subgroup scheme. -/
theorem finitePointsHomeomorph_mem_parabolic_iff (g : SplitBC.points b n F.Carrier) :
    finitePointsHomeomorph v F eF heF heF' g ∈ ((standardParabolic K b n c).affinePointsTarget
        (standardParabolicHom K b n c) (placeCompletion K (.inr v))).range ↔
      g ∈ (SplitBC.standardParabolic F c).P :=
  pointsHomeomorph_mem_parabolic_iff c eF heF heF' g

/-- At a finite place, the standard Levi subgroup of the local matrix model corresponds to the
standard Levi subgroup scheme. -/
theorem finitePointsHomeomorph_mem_levi_iff (g : SplitBC.points b n F.Carrier) :
    finitePointsHomeomorph v F eF heF heF' g ∈ ((standardLevi K b n c).affinePointsTarget
        (standardLeviHom K b n c ≫ standardParabolicHom K b n c)
        (placeCompletion K (.inr v))).range ↔
      g ∈ (SplitBC.standardParabolic F c).M :=
  pointsHomeomorph_mem_levi_iff c eF heF heF' g

/-- At a finite place, the unipotent radical of the standard parabolic of the local matrix
model corresponds to the standard unipotent subgroup scheme. -/
theorem finitePointsHomeomorph_mem_unipotent_iff (g : SplitBC.points b n F.Carrier) :
    finitePointsHomeomorph v F eF heF heF' g ∈ ((standardUnipotent K b n c).affinePointsTarget
        (standardUnipotentHom K b n c ≫ standardParabolicHom K b n c)
        (placeCompletion K (.inr v))).range ↔
      g ∈ (SplitBC.standardParabolic F c).N :=
  pointsHomeomorph_mem_unipotent_iff c eF heF heF' g

end Finite

end Langlands.Global.ClassicalMatrixModel
