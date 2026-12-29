import Langlands.GroupScheme.CorepresentedClosedSubgroup
import Langlands.GroupScheme.GeneralLinearPointTopology
import Langlands.GroupScheme.AffinePointClosedImmersion
import Langlands.Group.Unitary.Basic

/-! # The isometry group scheme of a Gram matrix

For a commutative ring `R`, a finite index type `n`, a matrix `J` over `R` and a proposition
`sl`, the closed subgroup scheme of `GL_n` over `Spec R` whose points over an `R`-algebra `A`
are the invertible matrices `g` with `gᵀ J g = J`, and with `det g = 1` when `sl` holds.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry MvPolynomial Topology
open scoped Matrix CategoryTheory.MonObj

namespace Langlands.GroupScheme.Corepresented

variable {R : CommRingCat.{u}} {F : CommAlgCat.{u} R ⥤ GrpCat.{u}} {B : CommAlgCat.{u} R}
  {e : (F ⋙ forget GrpCat).CorepresentableBy B}
  {H H' : ∀ A : CommAlgCat.{u} R, Subgroup (F.obj A)} {I I' : Ideal B}

/-- If `H` is cut out by `I` and `H'` by `I'`, then inside the cut group scheme of `H` the
subgroups `H' A ∩ H A` are cut out by the image of `I'` in `B ⧸ I`. -/
theorem IsCutOutBy.restrict (hI : IsCutOutBy e H I) (hI' : IsCutOutBy e H' I') :
    IsCutOutBy (cutCorepresentableBy hI) (fun A => (H' A).comap (H A).subtype)
      (I'.map (Ideal.Quotient.mk I)) := by
  intro A x
  have hx : ∀ b : B, ((cutCorepresentableBy hI).homEquiv.symm x).hom (Ideal.Quotient.mk I b) =
      (e.homEquiv.symm x.1).hom b := fun _ => rfl
  change x.1 ∈ H' A ↔ _
  rw [hI']
  constructor
  · intro h b hb
    have hle : I'.map (Ideal.Quotient.mk I) ≤
        RingHom.ker ((cutCorepresentableBy hI).homEquiv.symm x).hom.toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      intro c hc
      rw [Ideal.mem_comap, RingHom.mem_ker]
      exact (hx c).trans (h c hc)
    exact hle hb
  · intro h b hb
    exact (hx b).symm.trans (h _ (Ideal.mem_map_of_mem _ hb))

/-- On affine points, `cutHom` is the inclusion of `H A` into `F A`. -/
theorem affinePointsEquiv_cutHom (hI : IsCutOutBy e H I) (A : CommAlgCat.{u} R)
    (x : (cutGroupScheme hI).affinePoints A) :
    affinePointsEquiv F e A (x ≫ (cutHom hI).hom.hom) =
      (affinePointsEquiv _ (cutCorepresentableBy hI) A x).1 :=
  groupSchemeMap_affinePoints _ _ _ x

/-- An affine point of `Spec B` lies in the image of the affine points of the cut group scheme
exactly when the corresponding point of `F A` lies in `H A`. -/
theorem mem_range_cutHom_iff (hI : IsCutOutBy e H I) (A : CommAlgCat.{u} R)
    (y : (groupScheme F e).affinePoints A) :
    y ∈ ((cutGroupScheme hI).affinePointsTarget (cutHom hI) A).range ↔
      affinePointsEquiv F e A y ∈ H A := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [GroupScheme.affinePointsTarget_apply, affinePointsEquiv_cutHom]
    exact (affinePointsEquiv _ (cutCorepresentableBy hI) A x).2
  · intro h
    let z : (cutFunctor hI).obj A := ⟨_, h⟩
    refine ⟨(affinePointsEquiv _ (cutCorepresentableBy hI) A).symm z, ?_⟩
    apply (affinePointsEquiv F e A).injective
    rw [GroupScheme.affinePointsTarget_apply, affinePointsEquiv_cutHom, MulEquiv.apply_symm_apply]

end Langlands.GroupScheme.Corepresented

namespace Langlands.GroupScheme.FormIsometry

open _root_.Langlands.GroupScheme.GeneralLinear

variable {n : Type} [Fintype n] [DecidableEq n] {R : CommRingCat.{u}}

section Points

variable (J : Matrix n n R) (sl : Prop) [Decidable sl]
  (A : Type u) [CommRing A] [Algebra R A]

/-- The isometries of the form with Gram matrix `J` over `A`, cut by the determinant when `sl`
holds. The form is `UnitaryGroup.ofForm` for the identity involution of `A`. -/
def subgroup : Subgroup (GL n A) :=
  UnitaryGroup.ofForm (AlgHom.id A A) (J.map (algebraMap R A)) ⊓
    (if sl then Matrix.GeneralLinearGroup.det.ker else ⊤)

variable {J sl A}

theorem mem_subgroup_iff (g : GL n A) :
    g ∈ subgroup J sl A ↔
      (g : Matrix n n A)ᵀ * J.map (algebraMap R A) * (g : Matrix n n A) =
          J.map (algebraMap R A) ∧ (sl → (g : Matrix n n A).det = 1) := by
  rw [subgroup, Subgroup.mem_inf, UnitaryGroup.mem_ofForm_iff, AlgHom.coe_id, Matrix.map_id]
  split_ifs with h
  · simp only [MonoidHom.mem_ker, Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply,
      Units.val_one, h, forall_const]
  · simp only [Subgroup.mem_top, h, false_implies, and_true]

end Points

section Ideal

variable (n R)

/-- The universal matrix of the coordinate ring of `GL_n`. -/
def universalMatrix : Matrix n n (CoordinateRing n R) :=
  Matrix.of fun i j => quotient n R (X (Coordinate.entry i j))

variable {n R}

theorem universalMatrix_map_classify {S : Type u} [CommRing S] [Algebra R S]
    (g : GL n S) :
    (universalMatrix n R).map (classify (R := R) g) = (g : Matrix n n S) := by
  ext i j
  simp only [Matrix.map_apply, universalMatrix, Matrix.of_apply, classify_entry]

variable (J : Matrix n n R) (sl : Prop) [Decidable sl]

/-- The defining equations: the entries of `Xᵀ J X - J` for the universal matrix `X`, and
`det X - 1` when `sl` holds. -/
def relations : Set (CoordinateRing n R) :=
  Set.range (fun p : n × n =>
      ((universalMatrix n R)ᵀ * J.map (algebraMap R (CoordinateRing n R)) * universalMatrix n R -
        J.map (algebraMap R (CoordinateRing n R))) p.1 p.2) ∪
    {b | sl ∧ b = (universalMatrix n R).det - 1}

/-- The ideal generated by the defining equations. -/
def ideal : Ideal (CoordinateRing n R) :=
  Ideal.span (relations J sl)

variable {J sl}

theorem classify_eq_zero_iff {S : Type u} [CommRing S] [Algebra R S] (g : GL n S) :
    (∀ b ∈ ideal J sl, classify (R := R) g b = 0) ↔ g ∈ subgroup J sl S := by
  set φ := classify (R := R) g
  have hU : (universalMatrix n R).map φ = (g : Matrix n n S) := universalMatrix_map_classify g
  have hJ : (J.map (algebraMap R (CoordinateRing n R))).map φ = J.map (algebraMap R S) := by
    rw [Matrix.map_map]
    congr 1
    funext r
    exact φ.commutes r
  have hrel : φ.mapMatrix ((universalMatrix n R)ᵀ * J.map (algebraMap R (CoordinateRing n R)) *
      universalMatrix n R - J.map (algebraMap R (CoordinateRing n R))) =
      (g : Matrix n n S)ᵀ * J.map (algebraMap R S) * (g : Matrix n n S) -
        J.map (algebraMap R S) := by
    simp only [map_sub, map_mul, AlgHom.mapMatrix_apply, Matrix.transpose_map, hU, hJ]
  have hdet : φ ((universalMatrix n R).det - 1) = (g : Matrix n n S).det - 1 := by
    rw [map_sub, map_one, AlgHom.map_det, AlgHom.mapMatrix_apply, hU]
  rw [mem_subgroup_iff]
  constructor
  · intro h
    refine ⟨?_, fun hs => ?_⟩
    · rw [← sub_eq_zero, ← hrel]
      ext i j
      exact h _ (Ideal.subset_span (Or.inl ⟨(i, j), rfl⟩))
    · rw [← sub_eq_zero, ← hdet]
      exact h _ (Ideal.subset_span (Or.inr ⟨hs, rfl⟩))
  · rintro ⟨hform, hs⟩ b hb
    have hle : ideal J sl ≤ RingHom.ker φ := by
      rw [ideal, Ideal.span_le]
      rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨h, rfl⟩)
      · rw [SetLike.mem_coe, RingHom.mem_ker]
        have := congrArg (fun M => M i j) hrel
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply] at this
        rw [this, hform, sub_self, Matrix.zero_apply]
      · rw [SetLike.mem_coe, RingHom.mem_ker]
        rw [hdet, hs h, sub_self]
    exact hle hb

end Ideal

section GroupScheme

variable (J : Matrix n n R) (sl : Prop) [Decidable sl]

/-- The isometry subgroups are cut out of `GL_n` by `ideal J sl`. -/
theorem isCutOutBy :
    Corepresented.IsCutOutBy (corepresentableBy n R) (fun A => subgroup J sl A)
      (ideal J sl) := fun _ g =>
  (classify_eq_zero_iff g).symm

/-- The isometry group scheme of `J` over `Spec R` (with the determinant cut when `sl` holds):
the spectrum of the quotient of the coordinate ring of `GL_n` by `ideal J sl`. -/
abbrev groupScheme : GroupScheme (Spec R) :=
  Corepresented.cutGroupScheme (isCutOutBy J sl)

/-- Its closed inclusion into `GL_n`. -/
abbrev inclusion : groupScheme J sl ⟶ GeneralLinear.groupScheme n R :=
  Corepresented.cutHom (isCutOutBy J sl)

instance isAffine_groupScheme : IsAffine (groupScheme J sl).X.left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (CoordinateRing n R ⧸ ideal J sl))))

theorem isClosedSubgroup_inclusion : IsClosedSubgroup (inclusion J sl) :=
  Corepresented.isClosedSubgroup_cutHom _

/-- The points over an `R`-algebra `A` are the isometries over `A`. -/
def affinePointsEquiv (A : CommAlgCat.{u} R) :
    (groupScheme J sl).affinePoints A ≃* subgroup J sl A :=
  Corepresented.affinePointsEquiv _ (Corepresented.cutCorepresentableBy (isCutOutBy J sl)) A

/-- The inclusion into `GL_n` is the inclusion of matrices. -/
theorem affinePointsEquiv_inclusion (A : CommAlgCat.{u} R)
    (x : (groupScheme J sl).affinePoints A) :
    GeneralLinear.affinePointsEquiv n R A (x ≫ (inclusion J sl).hom.hom) =
      (affinePointsEquiv J sl A x : GL n A) :=
  Corepresented.groupSchemeMap_affinePoints _ _ _ x

/-- Over a topological algebra, the point comparison is a homeomorphism onto the isometry
subgroup with the subspace topology of `GL_n(A)`. -/
def affinePointsHomeomorph (A : CommAlgCat.{u} R) [TopologicalSpace A] [IsTopologicalRing A] :
    (groupScheme J sl).affinePoints A ≃ₜ* subgroup J sl A := by
  let u := affinePointsEquiv J sl A
  let h := GeneralLinear.affinePointsHomeomorph n R A
  let t := (groupScheme J sl).affinePointsTarget (inclusion J sl) A
  have hinc (x : (groupScheme J sl).affinePoints A) : (u x : GL n A) = h (t x) :=
    (affinePointsEquiv_inclusion J sl A x).symm
  have hht : Continuous fun x => h (t x) :=
    h.continuous.comp ((groupScheme J sl).continuous_affinePointsTarget A (inclusion J sl))
  haveI := Corepresented.isClosedImmersion_cutHom (isCutOutBy J sl)
  have hI := isEmbedding_affinePointsTarget (groupScheme J sl) (GeneralLinear.groupScheme n R)
    A (inclusion J sl)
  exact
    { toMulEquiv := u
      continuous_toFun := (hht.congr fun x => (hinc x).symm).subtype_mk fun x => (u x).2
      continuous_invFun := by
        apply hI.continuous_iff.mpr
        refine (h.symm.continuous.comp continuous_subtype_val).congr fun x => ?_
        change h.symm (x : GL n A) = t (u.symm x)
        rw [← u.apply_symm_apply x, hinc, u.symm_apply_apply,
          ContinuousMulEquiv.symm_apply_apply] }

@[simp]
theorem affinePointsHomeomorph_apply (A : CommAlgCat.{u} R) [TopologicalSpace A]
    [IsTopologicalRing A] (x : (groupScheme J sl).affinePoints A) :
    affinePointsHomeomorph J sl A x = affinePointsEquiv J sl A x := rfl

end GroupScheme

section Parabolic

variable (J : Matrix n n R) (sl : Prop) [Decidable sl] (e : n → ℤ)

/-- Points in the ambient GL block parabolic of weights `e` are the isometries `g` with
`g i j = 0` whenever `e i < e j`. -/
abbrev parabolicFamily (A : CommAlgCat.{u} R) : Subgroup (subgroup J sl A) :=
  (blockParabolicSubgroup A e).comap (subgroup J sl A).subtype

theorem isCutOutBy_parabolic :
    Corepresented.IsCutOutBy (Corepresented.cutCorepresentableBy (isCutOutBy J sl))
      (parabolicFamily J sl e)
      ((entryIdeal n R (fun i j => e i < e j) 0).map (Ideal.Quotient.mk (ideal J sl))) :=
  (isCutOutBy J sl).restrict (isCutOutBy_blockParabolic e)

/-- Intersection of the isometry group scheme with the GL block parabolic of weights `e`. -/
abbrev parabolic : GroupScheme (Spec R) :=
  Corepresented.cutGroupScheme (isCutOutBy_parabolic J sl e)

/-- Its closed inclusion into the isometry group scheme. -/
abbrev parabolicHom : parabolic J sl e ⟶ groupScheme J sl :=
  Corepresented.cutHom (isCutOutBy_parabolic J sl e)

/-- Points in the ambient GL block Levi satisfy `g i j = 0` whenever
`e i ≠ e j`. -/
abbrev leviFamily (A : CommAlgCat.{u} R) : Subgroup (parabolicFamily J sl e A) :=
  ((blockLeviSubgroup A e).comap (subgroup J sl A).subtype).comap
    (parabolicFamily J sl e A).subtype

theorem isCutOutBy_levi :
    Corepresented.IsCutOutBy (Corepresented.cutCorepresentableBy (isCutOutBy_parabolic J sl e))
      (leviFamily J sl e)
      (((entryIdeal n R (fun i j => e i ≠ e j) 0).map (Ideal.Quotient.mk (ideal J sl))).map
        (Ideal.Quotient.mk _)) :=
  (isCutOutBy_parabolic J sl e).restrict ((isCutOutBy J sl).restrict (isCutOutBy_blockLevi e))

/-- Intersection with the GL block Levi of weights `e`, viewed inside `parabolic`. -/
abbrev levi : GroupScheme (Spec R) :=
  Corepresented.cutGroupScheme (isCutOutBy_levi J sl e)

/-- The closed inclusion of the block Levi intersection into `parabolic`. -/
abbrev leviHom : levi J sl e ⟶ parabolic J sl e :=
  Corepresented.cutHom (isCutOutBy_levi J sl e)

/-- Points in the ambient GL block unipotent radical satisfy `g i j = δ i j` whenever
`e i ≤ e j`. -/
abbrev unipotentFamily (A : CommAlgCat.{u} R) : Subgroup (parabolicFamily J sl e A) :=
  ((blockUnipotentSubgroup A e).comap (subgroup J sl A).subtype).comap
    (parabolicFamily J sl e A).subtype

theorem isCutOutBy_unipotent :
    Corepresented.IsCutOutBy (Corepresented.cutCorepresentableBy (isCutOutBy_parabolic J sl e))
      (unipotentFamily J sl e)
      (((entryIdeal n R (fun i j => e i ≤ e j) (fun i j => (1 : Matrix n n R) i j)).map
        (Ideal.Quotient.mk (ideal J sl))).map (Ideal.Quotient.mk _)) :=
  (isCutOutBy_parabolic J sl e).restrict
    ((isCutOutBy J sl).restrict (isCutOutBy_blockUnipotent e))

/-- Intersection with the GL block unipotent radical of weights `e`, inside `parabolic`. -/
abbrev unipotent : GroupScheme (Spec R) :=
  Corepresented.cutGroupScheme (isCutOutBy_unipotent J sl e)

/-- The closed inclusion of the block unipotent intersection into `parabolic`. -/
abbrev unipotentHom : unipotent J sl e ⟶ parabolic J sl e :=
  Corepresented.cutHom (isCutOutBy_unipotent J sl e)

/-- The points of the parabolic over `A` are the isometries in the block parabolic subgroup. -/
def parabolicPointsEquiv (A : CommAlgCat.{u} R) :
    (parabolic J sl e).affinePoints A ≃* parabolicFamily J sl e A :=
  Corepresented.affinePointsEquiv _
    (Corepresented.cutCorepresentableBy (isCutOutBy_parabolic J sl e)) A

/-- The points of the Levi subgroup over `A`, as elements of the parabolic. -/
def leviPointsEquiv (A : CommAlgCat.{u} R) :
    (levi J sl e).affinePoints A ≃* leviFamily J sl e A :=
  Corepresented.affinePointsEquiv _
    (Corepresented.cutCorepresentableBy (isCutOutBy_levi J sl e)) A

/-- The points of the unipotent subgroup over `A`, as elements of the parabolic. -/
def unipotentPointsEquiv (A : CommAlgCat.{u} R) :
    (unipotent J sl e).affinePoints A ≃* unipotentFamily J sl e A :=
  Corepresented.affinePointsEquiv _
    (Corepresented.cutCorepresentableBy (isCutOutBy_unipotent J sl e)) A

theorem affinePointsEquiv_parabolicHom (A : CommAlgCat.{u} R)
    (x : (parabolic J sl e).affinePoints A) :
    affinePointsEquiv J sl A (x ≫ (parabolicHom J sl e).hom.hom) =
      (parabolicPointsEquiv J sl e A x : subgroup J sl A) :=
  Corepresented.affinePointsEquiv_cutHom _ A x

theorem parabolicPointsEquiv_leviHom (A : CommAlgCat.{u} R) (x : (levi J sl e).affinePoints A) :
    parabolicPointsEquiv J sl e A (x ≫ (leviHom J sl e).hom.hom) =
      (leviPointsEquiv J sl e A x : parabolicFamily J sl e A) :=
  Corepresented.affinePointsEquiv_cutHom _ A x

theorem parabolicPointsEquiv_unipotentHom (A : CommAlgCat.{u} R)
    (x : (unipotent J sl e).affinePoints A) :
    parabolicPointsEquiv J sl e A (x ≫ (unipotentHom J sl e).hom.hom) =
      (unipotentPointsEquiv J sl e A x : parabolicFamily J sl e A) :=
  Corepresented.affinePointsEquiv_cutHom _ A x

/-- A point of the isometry group scheme comes from the parabolic exactly when its matrix lies
in the block parabolic subgroup of `GL_n`. -/
theorem mem_range_parabolicHom_iff (A : CommAlgCat.{u} R)
    (y : (groupScheme J sl).affinePoints A) :
    y ∈ ((parabolic J sl e).affinePointsTarget (parabolicHom J sl e) A).range ↔
      (affinePointsEquiv J sl A y : GL n A) ∈ blockParabolicSubgroup A e :=
  Corepresented.mem_range_cutHom_iff _ A y

/-- A point of the parabolic comes from the Levi subgroup exactly when its matrix is block
diagonal. -/
theorem mem_range_leviHom_iff (A : CommAlgCat.{u} R) (y : (parabolic J sl e).affinePoints A) :
    y ∈ ((levi J sl e).affinePointsTarget (leviHom J sl e) A).range ↔
      ((parabolicPointsEquiv J sl e A y : subgroup J sl A) : GL n A) ∈
        blockLeviSubgroup A e :=
  Corepresented.mem_range_cutHom_iff _ A y

/-- A point of the parabolic comes from the unipotent subgroup exactly when its matrix is block
unipotent. -/
theorem mem_range_unipotentHom_iff (A : CommAlgCat.{u} R)
    (y : (parabolic J sl e).affinePoints A) :
    y ∈ ((unipotent J sl e).affinePointsTarget (unipotentHom J sl e) A).range ↔
      ((parabolicPointsEquiv J sl e A y : subgroup J sl A) : GL n A) ∈
        blockUnipotentSubgroup A e :=
  Corepresented.mem_range_cutHom_iff _ A y

/-- A point of the isometry group scheme comes from the Levi subgroup exactly when its matrix
is block diagonal. -/
theorem mem_range_levi_iff (A : CommAlgCat.{u} R) (y : (groupScheme J sl).affinePoints A) :
    y ∈ ((levi J sl e).affinePointsTarget (leviHom J sl e ≫ parabolicHom J sl e) A).range ↔
      (affinePointsEquiv J sl A y : GL n A) ∈ blockLeviSubgroup A e := by
  constructor
  · rintro ⟨x, rfl⟩
    have h := (leviPointsEquiv J sl e A x).2
    have hc : (levi J sl e).affinePointsTarget (leviHom J sl e ≫ parabolicHom J sl e) A x =
        (x ≫ (leviHom J sl e).hom.hom) ≫ (parabolicHom J sl e).hom.hom := by
      rw [GroupScheme.affinePointsTarget_apply, Category.assoc]
      rfl
    rw [hc, affinePointsEquiv_parabolicHom, parabolicPointsEquiv_leviHom]
    exact h
  · intro h
    obtain ⟨x, rfl⟩ := (mem_range_parabolicHom_iff J sl e A y).2 fun i j hij =>
      h i j (ne_of_lt (show e i < e j from hij))
    rw [GroupScheme.affinePointsTarget_apply, affinePointsEquiv_parabolicHom] at h
    obtain ⟨z, rfl⟩ := (mem_range_leviHom_iff J sl e A x).2 h
    refine ⟨z, ?_⟩
    rw [GroupScheme.affinePointsTarget_apply, GroupScheme.affinePointsTarget_apply,
      GroupScheme.affinePointsTarget_apply, Category.assoc]
    rfl

/-- A point of the isometry group scheme comes from the unipotent subgroup exactly when its
matrix is block unipotent. -/
theorem mem_range_unipotent_iff (A : CommAlgCat.{u} R) (y : (groupScheme J sl).affinePoints A) :
    y ∈ ((unipotent J sl e).affinePointsTarget (unipotentHom J sl e ≫ parabolicHom J sl e)
        A).range ↔
      (affinePointsEquiv J sl A y : GL n A) ∈ blockUnipotentSubgroup A e := by
  constructor
  · rintro ⟨x, rfl⟩
    have h := (unipotentPointsEquiv J sl e A x).2
    have hc : (unipotent J sl e).affinePointsTarget (unipotentHom J sl e ≫ parabolicHom J sl e)
        A x = (x ≫ (unipotentHom J sl e).hom.hom) ≫ (parabolicHom J sl e).hom.hom := by
      rw [GroupScheme.affinePointsTarget_apply, Category.assoc]
      rfl
    rw [hc, affinePointsEquiv_parabolicHom, parabolicPointsEquiv_unipotentHom]
    exact h
  · intro h
    obtain ⟨x, rfl⟩ := (mem_range_parabolicHom_iff J sl e A y).2 fun i j hij =>
      (h i j (show e i < e j from hij).le).trans
        (Matrix.one_apply_ne fun hh => (show e i < e j from hij).ne (congrArg e hh))
    rw [GroupScheme.affinePointsTarget_apply, affinePointsEquiv_parabolicHom] at h
    obtain ⟨z, rfl⟩ := (mem_range_unipotentHom_iff J sl e A x).2 h
    refine ⟨z, ?_⟩
    rw [GroupScheme.affinePointsTarget_apply, GroupScheme.affinePointsTarget_apply,
      GroupScheme.affinePointsTarget_apply, Category.assoc]
    rfl

end Parabolic

end Langlands.GroupScheme.FormIsometry
