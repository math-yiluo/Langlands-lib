import Langlands.Global.ClassicalMatrixModel
import Langlands.Endoscopy.Classical.SplitBCLeviProof
import Langlands.Global.AdelicGroupLocalPoints

/-!
# The standard Levi subgroups of split `Sp_{2n}` and `SO_{2n+1}` as products

For cuts `c` of `n`, the standard Levi subgroup `M = standardLevi K b n c` of the split group
`G = splitBC K b n` over a number field `K` is `GL_{n_1} × ⋯ × GL_{n_r} × G_-`, with
`G_- = splitBC K b (n - c.last)`: a family `a` of blocks and a point `h` of `G_-` give the block
diagonal matrix with the blocks `a_k`, then `h`, then the inverse transposed blocks, in the
coordinates of the Library's local Levi decomposition `SplitBC.LeviBlocks.leviHom`.

This module defines the block matrix over every commutative ring (`leviBlockHom`), shows that it
is the Library's `leviHom` over a field and that it commutes with ring homomorphisms, and builds
the homomorphism of adelic points
`(∏_k GL_{n_k}(𝔸_K)) × G_-(𝔸_K) → M(𝔸_K)` (`adelicLeviHom`). The isometry property over the
adeles is checked at every place, through the coordinate projections `adeleProjection`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Matrix

set_option autoImplicit false

namespace Langlands.Global.ClassicalMatrixModel

open _root_.Langlands.Global _root_.Langlands.GroupScheme
open _root_.Langlands.Endoscopy _root_.Langlands.Endoscopy.SplitBC.LeviBlocks

section Matrices

variable {b : SplitBC.Family} {n : ℕ} (c : EvenOrthogonal.Cuts n)

variable (R : Type*) [CommRing R]

/-- A family of general linear blocks for the cuts `c` over a commutative ring `R`: one
invertible matrix of size `c.width k` for every cut `k`. Over a field this is `c.Blocks R`. -/
abbrev LeviBlockFamily := ∀ k : c.ends, GL (Fin (c.width k)) R

variable {R}

/-- The block diagonal matrix of a family of blocks, in the cell coordinates. -/
def leviCellMatrix (a : LeviBlockFamily c R) : Matrix (Cell c) (Cell c) R :=
  Matrix.blockDiagonal' fun k => (a k : Matrix (Fin (c.width k)) (Fin (c.width k)) R)

theorem leviCellMatrix_mul (a a' : LeviBlockFamily c R) :
    leviCellMatrix c (a * a') = leviCellMatrix c a * leviCellMatrix c a' := by
  rw [leviCellMatrix, leviCellMatrix, leviCellMatrix, ← Matrix.blockDiagonal'_mul]
  rfl

theorem leviCellMatrix_one : leviCellMatrix c (1 : LeviBlockFamily c R) = 1 := by
  rw [leviCellMatrix, ← Matrix.blockDiagonal'_one]
  rfl

variable (b) in
/-- The Levi matrix in the Levi coordinates: the blocks, the matrix `h` and the inverse
transposed blocks. -/
def leviCoordMatrix (a : LeviBlockFamily c R) (h : GL (SplitBC.Index b (n - c.last)) R) :
    Matrix (Coord b c) (Coord b c) R :=
  Matrix.fromBlocks (leviCellMatrix c a) 0 0
    (Matrix.fromBlocks
      (h : Matrix (SplitBC.Index b (n - c.last)) (SplitBC.Index b (n - c.last)) R) 0 0
      (leviCellMatrix c a⁻¹)ᵀ)

theorem leviCoordMatrix_mul (a a' : LeviBlockFamily c R)
    (h h' : GL (SplitBC.Index b (n - c.last)) R) :
    leviCoordMatrix b c (a * a') (h * h') = leviCoordMatrix b c a h * leviCoordMatrix b c a' h' := by
  simp only [leviCoordMatrix, Matrix.fromBlocks_multiply, leviCellMatrix_mul, mul_inv_rev,
    Matrix.transpose_mul, Units.val_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

theorem leviCoordMatrix_one :
    leviCoordMatrix b c (1 : LeviBlockFamily c R) (1 : GL (SplitBC.Index b (n - c.last)) R) = 1 := by
  simp only [leviCoordMatrix, inv_one, leviCellMatrix_one, Matrix.transpose_one, Units.val_one,
    Matrix.fromBlocks_one]

variable (b R) in
/-- The Levi matrices in the Levi coordinates, as a monoid homomorphism. -/
def leviCoordHom :
    LeviBlockFamily c R × GL (SplitBC.Index b (n - c.last)) R →*
      Matrix (Coord b c) (Coord b c) R where
  toFun p := leviCoordMatrix b c p.1 p.2
  map_one' := leviCoordMatrix_one c
  map_mul' p q := leviCoordMatrix_mul c p.1 q.1 p.2 q.2

variable (b R) in
/-- The block embedding `∏_k GL_{width k}(R) × GL_{size b (n - c.last)}(R) → GL_{size b n}(R)`
over a commutative ring `R`: the Levi matrix moved to the coordinates of `SplitBC.Index b n` by
`cellEquiv c`. -/
def leviBlockHom :
    LeviBlockFamily c R × GL (SplitBC.Index b (n - c.last)) R →* GL (SplitBC.Index b n) R :=
  (Units.map (Matrix.reindexAlgEquiv R R (cellEquiv c)).toRingEquiv.toMonoidHom).comp
    (leviCoordHom b c R).toHomUnits

theorem coe_leviBlockHom (p : LeviBlockFamily c R × GL (SplitBC.Index b (n - c.last)) R) :
    (leviBlockHom b c R p : Matrix (SplitBC.Index b n) (SplitBC.Index b n) R) =
      Matrix.reindex (cellEquiv c) (cellEquiv c) (leviCoordMatrix b c p.1 p.2) := rfl

theorem leviBlockHom_apply (p : LeviBlockFamily c R × GL (SplitBC.Index b (n - c.last)) R)
    (x y : Coord b c) :
    (leviBlockHom b c R p : Matrix (SplitBC.Index b n) (SplitBC.Index b n) R)
        (cellPos c x) (cellPos c y) = leviCoordMatrix b c p.1 p.2 x y := by
  rw [coe_leviBlockHom, Matrix.reindex_apply, Matrix.submatrix_apply, ← cellEquiv_apply,
    ← cellEquiv_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Over a field, the block embedding is the Library's `SplitBC.LeviBlocks.leviHom`. -/
theorem leviBlockHom_eq_leviHom (L : Type u) [Field L] :
    leviBlockHom b c L = SplitBC.LeviBlocks.leviHom b c L := rfl

/-- The block embedding commutes with ring homomorphisms. -/
theorem map_leviBlockHom {S : Type*} [CommRing S] (f : R →+* S)
    (p : LeviBlockFamily c R × GL (SplitBC.Index b (n - c.last)) R) :
    Matrix.GeneralLinearGroup.map f (leviBlockHom b c R p) =
      leviBlockHom b c S
        (fun k => Matrix.GeneralLinearGroup.map f (p.1 k), Matrix.GeneralLinearGroup.map f p.2) := by
  ext x y
  obtain ⟨u, rfl⟩ := (cellEquiv c).surjective x
  obtain ⟨v, rfl⟩ := (cellEquiv c).surjective y
  have hmap : ∀ (g : GL (SplitBC.Index b n) R) (x y : SplitBC.Index b n),
      ((Matrix.GeneralLinearGroup.map f g : GL (SplitBC.Index b n) S) :
        Matrix (SplitBC.Index b n) (SplitBC.Index b n) S) x y =
        f ((g : Matrix (SplitBC.Index b n) (SplitBC.Index b n) R) x y) := fun _ _ _ => rfl
  rw [hmap, cellEquiv_apply, cellEquiv_apply, leviBlockHom_apply, leviBlockHom_apply]
  obtain ⟨a, h⟩ := p
  rcases u with s | p | s <;> rcases v with t | q | t
  · simp only [leviCoordMatrix, leviCellMatrix, Matrix.fromBlocks_apply₁₁,
      Matrix.blockDiagonal'_apply]
    split_ifs with hst
    · rfl
    · exact map_zero f
  · simp [leviCoordMatrix]
  · simp [leviCoordMatrix]
  · simp [leviCoordMatrix]
  · simp only [leviCoordMatrix, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁]
    rfl
  · simp [leviCoordMatrix]
  · simp [leviCoordMatrix]
  · simp [leviCoordMatrix]
  · simp only [leviCoordMatrix, leviCellMatrix, Matrix.fromBlocks_apply₂₂,
      Matrix.transpose_apply, Matrix.blockDiagonal'_apply]
    split_ifs with hst
    · rw [Pi.inv_apply, Pi.inv_apply, ← map_inv]
      rfl
    · exact map_zero f

/-- The block matrix vanishes at the entries whose cut labels differ. -/
theorem leviBlockHom_apply_eq_zero
    (p : LeviBlockFamily c R × GL (SplitBC.Index b (n - c.last)) R) {x y : SplitBC.Index b n}
    (hxy : SplitBC.cutLabel b c x ≠ SplitBC.cutLabel b c y) :
    (leviBlockHom b c R p : Matrix (SplitBC.Index b n) (SplitBC.Index b n) R) x y = 0 := by
  obtain ⟨u, rfl⟩ := (cellEquiv c).surjective x
  obtain ⟨v, rfl⟩ := (cellEquiv c).surjective y
  rw [cellEquiv_apply, cellEquiv_apply, cutLabel_cellPos, cutLabel_cellPos] at hxy
  rw [cellEquiv_apply, cellEquiv_apply, leviBlockHom_apply]
  rcases u with s | p' | s <;> rcases v with t | q | t
  · simp only [leviCoordMatrix, leviCellMatrix, Matrix.fromBlocks_apply₁₁]
    refine Matrix.blockDiagonal'_apply_ne _ _ _ fun hst => hxy ?_
    simp only [coordLabel, hst]
  · simp [leviCoordMatrix]
  · simp [leviCoordMatrix]
  · simp [leviCoordMatrix]
  · exact absurd rfl hxy
  · simp [leviCoordMatrix]
  · simp [leviCoordMatrix]
  · simp [leviCoordMatrix]
  · simp only [leviCoordMatrix, leviCellMatrix, Matrix.fromBlocks_apply₂₂,
      Matrix.transpose_apply]
    refine Matrix.blockDiagonal'_apply_ne _ _ _ fun hst => hxy ?_
    simp only [coordLabel, hst]

end Matrices

section Isometries

variable {K : Type u} [Field K] {b : SplitBC.Family} {n : ℕ} (c : EvenOrthogonal.Cuts n)

/-- A point of `splitBC K b n` over a `K`-algebra `A` maps to the matrix model over every field
`L` receiving a ring homomorphism from `A`. -/
theorem map_mem_points_of_mem_subgroup {A : Type u} [CommRing A] [Algebra K A] {L : Type*}
    [Field L] (f : A →+* L) {g : GL (SplitBC.Index b n) A}
    (hg : g ∈ FormIsometry.subgroup (R := CommRingCat.of K) (SplitBC.gram b n K) (b = .oddSO) A) :
    Matrix.GeneralLinearGroup.map f g ∈ SplitBC.points b n L := by
  rw [FormIsometry.mem_subgroup_iff] at hg
  rw [mem_points_iff]
  have hv : ((Matrix.GeneralLinearGroup.map f g : GL (SplitBC.Index b n) L) :
      SplitBC.Mat b n L) = (g : Matrix (SplitBC.Index b n) (SplitBC.Index b n) A).map f := rfl
  have hG : ((SplitBC.gram b n K).map (algebraMap K A)).map f = SplitBC.gram b n L := by
    rw [Matrix.map_map]
    exact (gram_map_eq (f.comp (algebraMap K A)) (RingHom.id L)).trans (by simp)
  refine ⟨?_, fun hb => ?_⟩
  · have h1 := congrArg f.mapMatrix hg.1
    simp only [map_mul, RingHom.mapMatrix_apply, Matrix.transpose_map] at h1
    rw [hG] at h1
    rw [hv]
    exact h1
  · rw [hv, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hg.2 hb, map_one]

variable (K) [NumberField K]

/-- Evaluation of an adele at an archimedean place. -/
def infiniteEval (w : InfinitePlace K) : AdeleRing (𝓞 K) K →+* w.Completion :=
  (adeleProjection K (.inl w)).toRingHom

/-- Evaluation of an adele at a finite place. -/
def finiteEval (v : FinitePlace K) : AdeleRing (𝓞 K) K →+* v.adicCompletion K :=
  (adeleProjection K (.inr v)).toRingHom

/-- Adeles with the same components at every place are equal. -/
theorem adele_ext {x y : AdeleRing (𝓞 K) K} (h1 : ∀ w, infiniteEval K w x = infiniteEval K w y)
    (h2 : ∀ v, finiteEval K v x = finiteEval K v y) : x = y :=
  Prod.ext (funext h1) (RestrictedProduct.ext _ _ fun v => h2 v)

/-- An invertible adelic matrix is a point of `splitBC K b n` when its components at all places
lie in the matrix models over the completions. -/
theorem mem_subgroup_of_forall_places {g : GL (SplitBC.Index b n) (AdeleRing (𝓞 K) K)}
    (h1 : ∀ w, Matrix.GeneralLinearGroup.map (infiniteEval K w) g ∈
      SplitBC.points b n w.Completion)
    (h2 : ∀ v, Matrix.GeneralLinearGroup.map (finiteEval K v) g ∈
      SplitBC.points b n (v.adicCompletion K)) :
    g ∈ FormIsometry.subgroup (R := CommRingCat.of K) (SplitBC.gram b n K) (b = .oddSO)
      (AdeleRing (𝓞 K) K) := by
  have key : ∀ {L : Type u} [Field L] (f : AdeleRing (𝓞 K) K →+* L),
      Matrix.GeneralLinearGroup.map f g ∈ SplitBC.points b n L →
      f.mapMatrix ((g : Matrix (SplitBC.Index b n) (SplitBC.Index b n) (AdeleRing (𝓞 K) K))ᵀ *
          (SplitBC.gram b n K).map (algebraMap K (AdeleRing (𝓞 K) K)) *
          (g : Matrix (SplitBC.Index b n) (SplitBC.Index b n) (AdeleRing (𝓞 K) K))) =
        f.mapMatrix ((SplitBC.gram b n K).map (algebraMap K (AdeleRing (𝓞 K) K))) ∧
      (b = .oddSO →
        f (g : Matrix (SplitBC.Index b n) (SplitBC.Index b n) (AdeleRing (𝓞 K) K)).det = 1) := by
    intro L _ f hf
    rw [mem_points_iff] at hf
    have hv : ((Matrix.GeneralLinearGroup.map f g : GL (SplitBC.Index b n) L) :
        SplitBC.Mat b n L) =
          (g : Matrix (SplitBC.Index b n) (SplitBC.Index b n) (AdeleRing (𝓞 K) K)).map f := rfl
    have hG : ((SplitBC.gram b n K).map (algebraMap K (AdeleRing (𝓞 K) K))).map f =
        SplitBC.gram b n L := by
      rw [Matrix.map_map]
      exact (gram_map_eq (f.comp (algebraMap K _)) (RingHom.id L)).trans (by simp)
    refine ⟨?_, fun hb => ?_⟩
    · simp only [map_mul, RingHom.mapMatrix_apply, Matrix.transpose_map]
      rw [hG, ← hv]
      exact hf.1
    · rw [RingHom.map_det, RingHom.mapMatrix_apply, ← hv]
      exact hf.2 hb
  rw [FormIsometry.mem_subgroup_iff]
  refine ⟨?_, fun hb => ?_⟩
  · ext x y
    refine adele_ext K (fun w => ?_) (fun v => ?_)
    · exact congrFun (congrFun (key (infiniteEval K w) (h1 w)).1 x) y
    · exact congrFun (congrFun (key (finiteEval K v) (h2 v)).1 x) y
  · refine adele_ext K (fun w => ?_) (fun v => ?_)
    · rw [map_one]
      exact (key _ (h1 w)).2 hb
    · rw [map_one]
      exact (key _ (h2 v)).2 hb

variable {K}

/-- Over the adeles, the block matrix of a family of blocks and of a point of
`splitBC K b (n - c.last)` is a point of `splitBC K b n`. -/
theorem leviBlockHom_mem_subgroup (a : LeviBlockFamily c (AdeleRing (𝓞 K) K))
    {h : GL (SplitBC.Index b (n - c.last)) (AdeleRing (𝓞 K) K)}
    (hh : h ∈ FormIsometry.subgroup (R := CommRingCat.of K) (SplitBC.gram b (n - c.last) K)
      (b = .oddSO) (AdeleRing (𝓞 K) K)) :
    leviBlockHom b c (AdeleRing (𝓞 K) K) (a, h) ∈
      FormIsometry.subgroup (R := CommRingCat.of K) (SplitBC.gram b n K) (b = .oddSO)
        (AdeleRing (𝓞 K) K) := by
  refine mem_subgroup_of_forall_places K (fun w => ?_) (fun v => ?_)
  · rw [map_leviBlockHom, leviBlockHom_eq_leviHom, leviHom_mem_points_iff]
    exact map_mem_points_of_mem_subgroup _ hh
  · rw [map_leviBlockHom, leviBlockHom_eq_leviHom, leviHom_mem_points_iff]
    exact map_mem_points_of_mem_subgroup _ hh

variable (K b) in
/-- The block embedding over the adeles, as a homomorphism from `∏_k GL_{width k}(𝔸_K)` times
the isometries of `splitBC K b (n - c.last)` over `𝔸_K` to the points of the standard Levi
subgroup of the cuts `c`. -/
def leviFamilyHom :
    LeviBlockFamily c (AdeleRing (𝓞 K) K) ×
        FormIsometry.subgroup (R := CommRingCat.of K) (SplitBC.gram b (n - c.last) K)
          (b = .oddSO) (AdeleRing (𝓞 K) K) →*
      FormIsometry.leviFamily (R := CommRingCat.of K) (SplitBC.gram b n K) (b = .oddSO)
        (cutWeight b n c) (CommAlgCat.of K (AdeleRing (𝓞 K) K)) where
  toFun p :=
    ⟨⟨⟨leviBlockHom b c (AdeleRing (𝓞 K) K)
          (p.1, (p.2 : GL (SplitBC.Index b (n - c.last)) (AdeleRing (𝓞 K) K))),
          leviBlockHom_mem_subgroup c p.1 p.2.2⟩,
        (GeneralLinear.mem_blockParabolicSubgroup _ _).2 fun i j hij =>
          leviBlockHom_apply_eq_zero c _ fun h => by
            unfold cutWeight at hij
            rw [h] at hij
            exact lt_irrefl _ hij⟩,
      (GeneralLinear.mem_blockLeviSubgroup _ _).2 fun i j hij =>
        leviBlockHom_apply_eq_zero c _ fun h => by
          unfold cutWeight at hij
          rw [h] at hij
          exact hij rfl⟩
  map_one' := Subtype.ext <| Subtype.ext <| Subtype.ext <|
    map_one (leviBlockHom b c (AdeleRing (𝓞 K) K))
  map_mul' p q := Subtype.ext <| Subtype.ext <| Subtype.ext <|
    map_mul (leviBlockHom b c (AdeleRing (𝓞 K) K))
      (p.1, (p.2 : GL (SplitBC.Index b (n - c.last)) (AdeleRing (𝓞 K) K)))
      (q.1, (q.2 : GL (SplitBC.Index b (n - c.last)) (AdeleRing (𝓞 K) K)))

variable (K b) in
/-- **The standard Levi subgroup over the adeles as a product.** The homomorphism
`(∏_k GL_{width k}(𝔸_K)) × G_-(𝔸_K) → M(𝔸_K)`, `G_- = splitBC K b (n - c.last)` and
`M = standardLevi K b n c`, sending `(a, h)` to the block diagonal matrix with blocks `a_k`, `h`
and the inverse transposed blocks (`leviBlockHom`), read on adelic points through the point
comparisons of `GL` and of the isometry group schemes. -/
def adelicLeviHom :
    ((∀ k : c.ends,
        AdelicGroupPoints K (GeneralLinear.groupScheme (Fin (c.width k)) (CommRingCat.of K))) ×
      AdelicGroupPoints K (splitBC K b (n - c.last))) →*
      AdelicGroupPoints K (standardLevi K b n c) :=
  (FormIsometry.leviPointsEquiv (R := CommRingCat.of K) (SplitBC.gram b n K) (b = .oddSO)
      (cutWeight b n c) (CommAlgCat.of K (AdeleRing (𝓞 K) K))).symm.toMonoidHom.comp
    ((leviFamilyHom (K := K) (b := b) c).comp
      (MonoidHom.prodMap
        (MonoidHom.pi fun k =>
          (GeneralLinear.affinePointsEquiv (Fin (c.width k)) (CommRingCat.of K)
            (CommAlgCat.of K (AdeleRing (𝓞 K) K))).toMonoidHom.comp (Pi.evalMonoidHom _ k))
        (FormIsometry.affinePointsEquiv (R := CommRingCat.of K) (SplitBC.gram b (n - c.last) K)
          (b = .oddSO) (CommAlgCat.of K (AdeleRing (𝓞 K) K))).toMonoidHom))

end Isometries

end Langlands.Global.ClassicalMatrixModel
