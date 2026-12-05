import Langlands.GroupScheme.Reductive.GeneralLinearDiagonalPinningStatement
import Langlands.GroupScheme.Reductive.GeneralLinearRootDatumProof
import Langlands.GroupScheme.Reductive.GeneralLinearMaximal
import Langlands.GroupScheme.Reductive.GeneralLinear
import Langlands.GroupScheme.Reductive.RootPinningFromSplitTorus
import Langlands.LinearAlgebra.RootDatumCoweightFace

/-! # `GL_r` has a split pinning in diagonal coordinates

The root datum `GeneralLinear.rootDatum (Fin r) k` of the diagonal torus, with roots
`e_a^* − e_b^*` and coroots `e_a − e_b`, is reindexed into universe `u` by `ULift`. A base is
cut out by the regular cocharacter with coordinates `a ↦ r − a`: its simple roots are the
positive roots that are not sums of two positive roots, which are the `e_a^* − e_{a+1}^*`.
The pinning is the diagonal torus with this root datum and base, and the diagonal coordinates
are `GeneralLinear.cocharacterCoordEquiv`. Since the roots are indexed by the pairs `(a, b)`
with `a ≠ b`, every difference `e_a − e_b` is the coroot of the index `(a, b)`.

* `DiagonalPinning.rootDatumULift`: the reindexed root datum, with
  `isRootDatumOf_rootDatumULift` and `rootDatumULift_isReduced`.
* `DiagonalPinning.exists_base`: a base whose simple roots are adjacent differences.
* `DiagonalPinning.diagonal_formula`: `y(a) = diag(a^{e(y)_i})`.
* `generalLinearDiagonalPinning`: the proof of `GeneralLinearDiagonalPinningStatement`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsAddIndecomposable
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.GeneralLinear

namespace DiagonalPinning

variable {k : Type u} [Field k] {r : ℕ}

local notation "𝔻" => splitTorus.commGroupScheme (Spec (CommRingCat.of k)) (ULift (Fin r))

/-! ### The root datum, reindexed into universe `u` -/

variable (k r) in
/-- The root datum `GeneralLinear.rootDatum (Fin r) k` of the diagonal torus, with its index set
`{(a, b) | a ≠ b}` lifted to universe `u`. -/
def rootDatumULift :
    RootDatum (ULift.{u} {p : Fin r × Fin r // p.1 ≠ p.2}) (characterLattice 𝔻)
      (cocharacterLattice 𝔻) :=
  (rootDatum (Fin r) k).map Equiv.ulift.symm (LinearEquiv.refl ℤ _) (LinearEquiv.refl ℤ _)

theorem rootDatumULift_root (j : ULift.{u} {p : Fin r × Fin r // p.1 ≠ p.2}) :
    (rootDatumULift k r).root j = (rootDatum (Fin r) k).root j.down :=
  rfl

theorem rootDatumULift_coroot (j : ULift.{u} {p : Fin r × Fin r // p.1 ≠ p.2}) :
    (rootDatumULift k r).coroot j = (rootDatum (Fin r) k).coroot j.down :=
  rfl

theorem rootDatumULift_toLinearMap : (rootDatumULift k r).toLinearMap = latticePairing 𝔻 :=
  LinearMap.ext fun _ => LinearMap.ext fun _ => rfl

theorem rootDatumULift_reflection (j : ULift.{u} {p : Fin r × Fin r // p.1 ≠ p.2}) :
    (rootDatumULift k r).reflection j = (rootDatum (Fin r) k).reflection j.down := by
  apply LinearEquiv.ext
  intro χ
  rw [RootPairing.reflection_apply, RootPairing.reflection_apply]
  rfl

/-- The reindexed root datum is the root datum of the diagonal torus of `GL_r`. -/
theorem isRootDatumOf_rootDatumULift :
    IsRootDatumOf (diagonalTorus (Fin r) (CommRingCat.of k)) (rootDatumULift k r) := by
  obtain ⟨h1, h2, h3⟩ := isRootDatumOf_rootDatum (n := Fin r) k
  refine ⟨rootDatumULift_toLinearMap, ?_, fun j => ?_⟩
  · rw [← h2]
    ext χ
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j.down, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨ULift.up p, rfl⟩
  · obtain ⟨n, σ, hn, hσ⟩ := h3 j.down
    exact ⟨n, σ, hn, hσ.trans (rootDatumULift_reflection j).symm⟩

/-- The reindexed root datum is reduced. -/
theorem rootDatumULift_isReduced : (rootDatumULift k r).IsReduced := by
  have h := rootDatum_isReduced (n := Fin r) k
  constructor
  intro i j hij
  exact h.eq_or_eq_neg i.down j.down hij

/-- The coroot of `(a, b)` is `e_a − e_b` in the diagonal coordinates. -/
theorem cocharacterCoordEquiv_coroot (j : ULift.{u} {p : Fin r × Fin r // p.1 ≠ p.2}) :
    cocharacterCoordEquiv (Fin r) k ((rootDatumULift k r).coroot j) =
      Pi.single j.down.1.1 1 - Pi.single j.down.1.2 1 :=
  cocharacterCoordEquiv_rootDatum_coroot j.down

/-- The root of `(a, b)` takes the value `y_a − y_b` on a cocharacter with diagonal
coordinates `y`. -/
theorem root'_rootDatumULift (j : ULift.{u} {p : Fin r × Fin r // p.1 ≠ p.2})
    (y : cocharacterLattice 𝔻) :
    (rootDatumULift k r).root' j y =
      cocharacterCoordEquiv (Fin r) k y j.down.1.1 -
        cocharacterCoordEquiv (Fin r) k y j.down.1.2 := by
  change latticePairing 𝔻 ((rootDatum (Fin r) k).root j.down) y = _
  rw [latticePairing_coord, characterCoordEquiv_rootDatum_root, sum_rootCoord_mul]

/-! ### The base -/

variable (k r) in
/-- The regular cocharacter with diagonal coordinates `a ↦ r − a`. -/
def regularCochar : cocharacterLattice 𝔻 :=
  (cocharacterCoordEquiv (Fin r) k).symm fun a => (r : ℤ) - ((a : ℕ) : ℤ)

theorem root'_regularCochar (j : ULift.{u} {p : Fin r × Fin r // p.1 ≠ p.2}) :
    (rootDatumULift k r).root' j (regularCochar k r) =
      ((j.down.1.2 : ℕ) : ℤ) - ((j.down.1.1 : ℕ) : ℤ) := by
  rw [root'_rootDatumULift, regularCochar, LinearEquiv.apply_symm_apply]
  ring

theorem root'_regularCochar_ne_zero (j : ULift.{u} {p : Fin r × Fin r // p.1 ≠ p.2}) :
    (rootDatumULift k r).root' j (regularCochar k r) ≠ 0 := by
  rw [root'_regularCochar]
  have : (j.down.1.1 : ℕ) ≠ j.down.1.2 := Fin.val_ne_of_ne j.down.2
  omega

/-- **Simple roots are adjacent.** A positive root `e_a^* − e_b^*` (for the regular cocharacter
`a ↦ r − a`) that is not a sum of two positive roots has `b = a + 1`. -/
theorem val_snd_eq_of_mem_baseOf {j : ULift.{u} {p : Fin r × Fin r // p.1 ≠ p.2}}
    (hj : j ∈ baseOf (rootDatumULift k r).root
      (((rootDatumULift k r).flip.toLinearMap (regularCochar k r)) :
        characterLattice 𝔻 →+ ℤ)) :
    (j.down.1.2 : ℕ) = j.down.1.1 + 1 := by
  obtain ⟨hpos, hind⟩ := hj
  have hpos' : 0 < (rootDatumULift k r).root' j (regularCochar k r) := hpos
  rw [root'_regularCochar] at hpos'
  by_contra hne
  have hz : (j.down.1.1 : ℕ) + 1 < r := by
    have := j.down.1.2.isLt
    omega
  let z : Fin r := ⟨j.down.1.1 + 1, hz⟩
  have haz : j.down.1.1 ≠ z := fun h => by
    have := congrArg Fin.val h
    simp [z] at this
  have hzb : z ≠ j.down.1.2 := fun h => hne (by rw [← h])
  let j₁ : ULift.{u} {p : Fin r × Fin r // p.1 ≠ p.2} := ⟨⟨(j.down.1.1, z), haz⟩⟩
  let j₂ : ULift.{u} {p : Fin r × Fin r // p.1 ≠ p.2} := ⟨⟨(z, j.down.1.2), hzb⟩⟩
  have h₁ : 0 < (rootDatumULift k r).root' j₁ (regularCochar k r) := by
    rw [root'_regularCochar]
    simp [j₁, z]
  have h₂ : 0 < (rootDatumULift k r).root' j₂ (regularCochar k r) := by
    rw [root'_regularCochar]
    simp only [j₂, z]
    omega
  have hsum : (rootDatumULift k r).root j =
      (rootDatumULift k r).root j₁ + (rootDatumULift k r).root j₂ := by
    apply (characterCoordEquiv (Fin r) k).injective
    rw [map_add, rootDatumULift_root, rootDatumULift_root, rootDatumULift_root,
      characterCoordEquiv_rootDatum_root, characterCoordEquiv_rootDatum_root,
      characterCoordEquiv_rootDatum_root]
    simp only [rootCoord, j₁, j₂, sub_add_sub_cancel]
  rcases hind j₁ h₁ j₂ h₂ hsum with h | h
  · exact (rootDatumULift k r).ne_zero j₁ h
  · exact (rootDatumULift k r).ne_zero j₂ h

variable (k r) in
/-- **The base.** The reindexed root datum has a base whose simple roots are the adjacent
differences `e_a^* − e_{a+1}^*`. -/
theorem exists_base :
    ∃ B : (rootDatumULift k r).Base,
      ∀ j ∈ B.support, (j.down.1.2 : ℕ) = j.down.1.1 + 1 := by
  classical
  have : (rootDatumULift k r).IsReduced := rootDatumULift_isReduced
  obtain ⟨B, hB⟩ := Langlands.LinearAlgebra.RootDatumCoweightFace.exists_base_support
    (rootDatumULift k r) (regularCochar k r) root'_regularCochar_ne_zero
  refine ⟨B, fun j hj => val_snd_eq_of_mem_baseOf (k := k) ?_⟩
  rw [← hB]
  exact Finset.mem_coe.mpr hj

/-! ### The pinning -/

variable (k r) in
/-- The split pinning of `GL_r` on the diagonal torus with the reindexed root datum and the
base `B`. -/
def splitPinning (B : (rootDatumULift k r).Base) :
    SplitPinning (groupScheme (Fin r) (CommRingCat.of k)) where
  isConnectedReductive := isConnectedReductive_generalLinear k (Fin r)
  torus := 𝔻
  inclusion := diagonalTorus (Fin r) (CommRingCat.of k)
  isSplitTorus := isSplitTorus_splitTorus _
  isMaximalTorus := isMaximalTorus_diagonalTorus k
  rootIndex := ULift.{u} {p : Fin r × Fin r // p.1 ≠ p.2}
  rootDatum := rootDatumULift k r
  isRootDatum := isRootDatumOf_rootDatumULift
  isReduced := rootDatumULift_isReduced
  base := B
  pinning := RootPinning.ofSplitMaximalTorus (isConnectedReductive_generalLinear k (Fin r))
    (isSplitTorus_splitTorus _) _ (isMaximalTorus_diagonalTorus k) _
    isRootDatumOf_rootDatumULift B

/-! ### The diagonal formula -/

/-- **Diagonal formula.** For a cocharacter `y` of the diagonal torus with diagonal
coordinates `m` and a unit `a`, the matrix of the point `y(a)` of `GL_r(k)` is
`diag(a^{m_1}, …, a^{m_r})`. -/
theorem diagonal_formula (y : cocharacterLattice 𝔻) (a : kˣ) :
    ((rationalPointsEquiv r (CommRingCat.of k)
        (rationalPoints.map (diagonalTorus (Fin r) (CommRingCat.of k))
          (TorusSymbol.cocharacterPoint y a)) : Matrix (Fin r) (Fin r) k)) =
      Matrix.diagonal fun i => ((a ^ cocharacterCoordEquiv (Fin r) k y i : kˣ) : k) := by
  let g := (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of k)))).symm a
  change ((glRingEquiv (globalSectionsEquiv (CommRingCat.of k))
      (pointsEquiv (Fin r) (CommRingCat.of k) _
        ((g ≫ (CommGroupScheme.groupHom y).hom.hom) ≫
          (diagonalTorus (Fin r) (CommRingCat.of k)).hom.hom)) : GL (Fin r) k) :
          Matrix (Fin r) (Fin r) k) = _
  rw [pointsEquiv_diagonalTorus]
  have h := splitTorus.pointsEquiv_cocharacterLatticeEquiv_symm k (ULift.{u} (Fin r))
    (splitTorus.cocharacterLatticeEquiv k (ULift.{u} (Fin r)) y)
    (T := Over.mk (𝟙 (Spec (CommRingCat.of k)))) g
  rw [AddEquiv.symm_apply_apply] at h
  rw [h]
  have ha : Units.map (globalSectionsEquiv (CommRingCat.of k)).toRingHom.toMonoidHom
      (Gm.pointsEquiv (Spec (CommRingCat.of k)) (Over.mk (𝟙 (Spec (CommRingCat.of k)))) g) =
        a :=
    (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of k)))).apply_symm_apply a
  ext i j
  rw [glRingEquiv_apply, coe_diagonalTorusUnits, Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs
  · rw [← ha, ← map_zpow (Units.map (globalSectionsEquiv (CommRingCat.of k)).toRingHom.toMonoidHom)]
    rfl
  · exact map_zero _

/-! ### The statement -/

variable (k r) in
/-- **`GL_r` has a split pinning in diagonal coordinates.** -/
theorem exists_diagonalPinning :
    ∃ (p : SplitPinning (groupScheme (Fin r) (CommRingCat.of k)))
      (e : cocharacterLattice p.torus ≃+ (Fin r → ℤ)),
      IsDiagonalCoordinates p e ∧
        ∀ j ∈ p.base.support, ∃ (a : Fin r) (h : (a : ℕ) + 1 < r),
          e (p.rootDatum.coroot j) = Pi.single a 1 - Pi.single ⟨(a : ℕ) + 1, h⟩ 1 := by
  obtain ⟨B, hB⟩ := exists_base k r
  refine ⟨splitPinning k r B, (cocharacterCoordEquiv (Fin r) k).toAddEquiv,
    ⟨fun y a => diagonal_formula y a, fun j => ⟨j.down.1.1, j.down.1.2, j.down.2,
      cocharacterCoordEquiv_coroot j, fun y => root'_rootDatumULift j y⟩,
      fun a b hab => ⟨⟨⟨(a, b), hab⟩⟩, cocharacterCoordEquiv_coroot _⟩⟩, fun j hj => ?_⟩
  have h := hB j hj
  have hlt : (j.down.1.1 : ℕ) + 1 < r := by
    have := j.down.1.2.isLt
    omega
  refine ⟨j.down.1.1, hlt, ?_⟩
  have hb : (⟨(j.down.1.1 : ℕ) + 1, hlt⟩ : Fin r) = j.down.1.2 := Fin.ext h.symm
  rw [hb]
  exact cocharacterCoordEquiv_coroot j

end DiagonalPinning

end Langlands.GroupScheme.GeneralLinear

namespace Langlands.GroupScheme

/-- **`GL_r` has a split pinning in diagonal coordinates** (Milne, Examples 17.88, 21.6, 21.16
and 21.40): over every field and for every `r`, the diagonal torus of `GL_r` carries a split
pinning whose cocharacters `y` act by `y(a) = diag(a^{e(y)_i})`, whose roots and coroots are
`e_a^* − e_b^*` and `e_a − e_b` (every difference `e_a − e_b` with `a ≠ b` occurring as a
coroot), and whose simple coroots are adjacent differences `e_a − e_{a+1}`. -/
theorem generalLinearDiagonalPinning : GeneralLinearDiagonalPinningStatement.{u} := by
  intro k _ r
  exact GeneralLinear.DiagonalPinning.exists_diagonalPinning k r

end Langlands.GroupScheme
