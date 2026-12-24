import Langlands.GroupScheme.Dynamic.UnitriangularEmbedding
import Langlands.GroupScheme.Lie.ElementCentralizerRepresentability
import Langlands.GroupScheme.IntegralModel.AffineWeilPoints
import Langlands.GroupScheme.IntegralModel.OrderedCellLemmas
import Langlands.GroupScheme.Absolute.RegularPerturbation

/-! # Unipotent adjoint action of dynamic unipotent points -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.GroupScheme

namespace GeneralLinear

/-- A block identity-limit matrix minus the identity is nilpotent. -/
theorem isNilpotent_sub_one_of_mem_blockUnipotentSubgroup {n : Type} [Fintype n]
    [DecidableEq n] {A : Type u} [CommRing A] (e : n → ℤ) {g : GL n A}
    (hg : g ∈ blockUnipotentSubgroup A e) :
    IsNilpotent ((g : Matrix n n A) - 1) := by
  set N : Matrix n n A := (g : Matrix n n A) - 1 with hNdef
  have hN : ∀ i j, e i ≤ e j → N i j = 0 := fun i j h => by
    rw [hNdef, Matrix.sub_apply, hg i j h, sub_self]
  have key : ∀ k : ℕ, ∀ i j, e i < e j + k → (N ^ k) i j = 0 := by
    intro k
    induction k with
    | zero =>
      intro i j h
      rw [pow_zero, Matrix.one_apply_ne]
      rintro rfl
      simp at h
    | succ k ih =>
      intro i j h
      rw [pow_succ', Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro l _
      by_cases hil : e i ≤ e l
      · rw [hN i l hil, zero_mul]
      · rw [ih l j (by push_cast at h; omega), mul_zero]
  let M : ℕ := Finset.univ.sup fun i => (e i).natAbs
  have hM : ∀ i, (e i).natAbs ≤ M := fun i =>
    Finset.le_sup (f := fun i => (e i).natAbs) (Finset.mem_univ i)
  refine ⟨2 * M + 1, Matrix.ext fun i j => key _ i j ?_⟩
  have hi := hM i
  have hj := hM j
  push_cast
  omega

end GeneralLinear

namespace Dynamic

open _root_.Langlands.GroupScheme.GeneralLinear

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}

/-- Over a field, a dynamic unipotent point acts unipotently in every matrix
representation, on points over an arbitrary test scheme. -/
theorem isNilpotent_pointMatrix_sub_one_of_mem_unipotent
    (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) {n : Type} [Fintype n] [DecidableEq n]
    (ρ : MatrixRepresentation G n) {T : Over (Spec (CommRingCat.of k))} {x : T ⟶ G.X}
    (hx : x ∈ (unipotent χ).carrier T) :
    IsNilpotent ((ρ.pointMatrix T x : Matrix n n Γ(T.left, ⊤)) - 1) := by
  obtain ⟨P, e, hP⟩ := exists_matrix_innerIso_comp_eq_diagonalCocharacter (χ ≫ ρ)
  set c := innerIso (groupScheme n (CommRingCat.of k)) (baseOfMatrix (CommRingCat.of k) P)
  have h1 : x ≫ ρ.hom.hom ∈ (unipotent (χ ≫ ρ)).carrier T := unipotent_le_comap χ ρ T hx
  have h2 : (x ≫ ρ.hom.hom) ≫ c.hom.hom.hom ∈ (unipotent ((χ ≫ ρ) ≫ c.hom)).carrier T :=
    unipotent_le_comap (χ ≫ ρ) c.hom T h1
  rw [hP, unipotent_diagonalCocharacter, comp_innerIso_hom] at h2
  set u := (groupScheme n (CommRingCat.of k)).constantPoint
    (baseOfMatrix (CommRingCat.of k) P) T
  set U : GL n Γ(T.left, ⊤) := pointsEquiv n (CommRingCat.of k) T u
  have h3 : U * ρ.pointMatrix T x * U⁻¹ ∈ blockUnipotentSubgroup Γ(T.left, ⊤) e := by
    have h := (mem_blockUnipotent e).1 h2
    rw [map_mul, map_mul, map_inv] at h
    exact h
  obtain ⟨m, hm⟩ := isNilpotent_sub_one_of_mem_blockUnipotentSubgroup e h3
  refine ⟨m, ?_⟩
  set X : Matrix n n Γ(T.left, ⊤) := (ρ.pointMatrix T x : Matrix n n Γ(T.left, ⊤))
  have hconj : ((U * ρ.pointMatrix T x * U⁻¹ : GL n Γ(T.left, ⊤)) :
      Matrix n n Γ(T.left, ⊤)) - 1 = (U : Matrix n n Γ(T.left, ⊤)) * (X - 1) *
        ((U⁻¹ : GL n Γ(T.left, ⊤)) : Matrix n n Γ(T.left, ⊤)) := by
    rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
  rw [hconj, Units.conj_pow] at hm
  have := congrArg (fun Y => ((U⁻¹ : GL n Γ(T.left, ⊤)) : Matrix n n Γ(T.left, ⊤)) * Y *
    (U : Matrix n n Γ(T.left, ⊤))) hm
  simpa [mul_assoc] using this

/-- Unipotence of the point matrix over an affine test is unipotence of its affine matrix. -/
theorem isNilpotent_affineMatrix_sub_one {n : Type} [Fintype n] [DecidableEq n]
    (ρ : MatrixRepresentation G n) {A : CommAlgCat.{u} (CommRingCat.of k)}
    (y : G.affinePoints A)
    (h : IsNilpotent ((ρ.pointMatrix ((algSpec (CommRingCat.of k)).obj (op A)) y).val - 1)) :
    IsNilpotent ((ρ.affineMatrix A y).val - 1) := by
  rw [MatrixRepresentation.pointMatrix_eq_affineMatrix] at h
  have hφ : Function.Injective (Corepresented.affineSectionsIso A).inv.hom.toRingHom :=
    (ConcreteCategory.bijective_of_isIso (Corepresented.affineSectionsIso A).inv).1
  have h' : IsNilpotent ((Corepresented.affineSectionsIso A).inv.hom.toRingHom.mapMatrix
      ((ρ.affineMatrix A y).val - 1)) := by
    rw [map_sub, map_one]
    exact h
  exact (IsNilpotent.map_iff (Matrix.map_injective hφ)).1 h'

variable [IsAffineHom G.X.hom]

/-- In natural finite Lie coordinates, unipotence of the adjoint matrix of an affine point
is unipotence of its adjoint action on the Lie kernel. -/
theorem isNilpotent_adjoint_sub_one_of_affineMatrix {d : ℕ} (c : Lie.FiniteCoordinates G d)
    {A : Type u} [CommRing A] [Algebra (CommRingCat.of k) A] (y : Lie.AffinePoints G A)
    (h : IsNilpotent (((Lie.adjointRepresentation c).affineMatrix
      (CommAlgCat.of (CommRingCat.of k) A) y).val - 1)) :
    IsNilpotent (adjoint G A y - 1) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  have hstep : ∀ X, c.equiv (CommAlgCat.of (CommRingCat.of k) A) ((adjoint G A y - 1) X) =
      (((Lie.adjointRepresentation c).affineMatrix (CommAlgCat.of (CommRingCat.of k) A) y).val
        - 1) *ᵥ c.equiv (CommAlgCat.of (CommRingCat.of k) A) X := by
    intro X
    rw [LinearMap.sub_apply, map_sub, ← Lie.adjointRepresentation_affineAction,
      MatrixRepresentation.affineAction_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
    rfl
  have hpow : ∀ j : ℕ, ∀ X, c.equiv (CommAlgCat.of (CommRingCat.of k) A)
      (((adjoint G A y - 1) ^ j) X) =
      ((((Lie.adjointRepresentation c).affineMatrix (CommAlgCat.of (CommRingCat.of k) A)
        y).val - 1) ^ j) *ᵥ c.equiv (CommAlgCat.of (CommRingCat.of k) A) X := by
    intro j
    induction j with
    | zero => intro X; simp
    | succ j ih =>
      intro X
      rw [pow_succ', Module.End.mul_apply, hstep, ih, Matrix.mulVec_mulVec, ← pow_succ']
  refine LinearMap.ext fun X => (c.equiv (CommAlgCat.of (CommRingCat.of k) A)).injective ?_
  rw [hpow, hm, Matrix.zero_mulVec, LinearMap.zero_apply, map_zero]

variable [LocallyOfFiniteType G.X.hom]

/-- Over a field, the adjoint action of a rational dynamic unipotent point on the Lie
algebra is unipotent. -/
theorem isNilpotent_adjoint_sub_one_of_mem_unipotent
    (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) {g : rationalPoints G}
    (hg : g ∈ (unipotent χ).carrier (Over.mk (𝟙 _))) :
    IsNilpotent (adjoint G k (AffineWeil.sectionsCoeffEquiv k G g) - 1) := by
  have hy : AffineWeil.sectionsCoeffEquiv k G g ∈ (unipotent χ).carrier
      ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))) :=
    (unipotent χ).comp_mem (Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso k).hom hg
  have h1 := isNilpotent_pointMatrix_sub_one_of_mem_unipotent χ
    (Lie.adjointRepresentation (Lie.finiteCoordinates G)) hy
  have h2 := isNilpotent_affineMatrix_sub_one _ _ h1
  exact isNilpotent_adjoint_sub_one_of_affineMatrix (Lie.finiteCoordinates G) _ h2

/-- A rational point of the root subgroup of a nonzero character of a split torus acts
unipotently on the Lie algebra. -/
theorem isNilpotent_adjoint_sub_one_of_mem_rootSubgroup
    {S : CommGroupScheme (Spec (CommRingCat.of k))} (i : S.toGrp ⟶ G)
    (hS : IsSplitTorus S.toGrp) {a : characterLattice S} (ha : a ≠ 0) {g : rationalPoints G}
    (hg : g ∈ (RelativeRoot.subgroup i a).carrier (Over.mk (𝟙 _))) :
    IsNilpotent (adjoint G k (AffineWeil.sectionsCoeffEquiv k G g) - 1) := by
  obtain ⟨ν, hν⟩ : ∃ ν : cocharacterLattice S, 0 < latticePairing S a ν := by
    by_contra h
    simp only [not_exists, not_lt] at h
    apply ha
    apply hS.isPerfPair_latticePairing.separatingLeft a
    intro ν
    have h1 := h ν
    have h2 := h (-ν)
    rw [map_neg] at h2
    omega
  exact isNilpotent_adjoint_sub_one_of_mem_unipotent (CommGroupScheme.groupHom ν ≫ i)
    (RelativeRoot.subgroup_le_dynamicUnipotent_of_isDomain i ν hν _ hg)

end Dynamic

end Langlands.GroupScheme
