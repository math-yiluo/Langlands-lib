import Langlands.GroupScheme.FormIsometry

/-! # Isometry group schemes of a Gram matrix commuting with a family of matrices

For a commutative ring `R`, a finite index type `n`, a matrix `H` over `R` and a family
`L : κ → Matrix n n R`, the closed subgroup scheme of `GL_n` over `Spec R` whose points over an
`R`-algebra `A` are the invertible matrices `g` with `gᵀ H g = H` and `g L_k = L_k g` for every
`k`. The intended application uses the action of a separable quadratic field extension and
the trace of a sesquilinear form. The general equations do not require a perfect trace pairing.

The names `parabolic`, `levi` and `unipotent` below refer to intersections with the
corresponding block subgroups of the ambient general linear group. Identifying a parabolic,
a Levi factor and its unipotent radical in the isometry group requires additional hypotheses.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry MvPolynomial Topology
open scoped Matrix CategoryTheory.MonObj

namespace Langlands.GroupScheme.HermitianIsometry

open _root_.Langlands.GroupScheme.GeneralLinear

variable {n : Type} [Fintype n] [DecidableEq n] {R : CommRingCat.{u}} {κ : Type}

section Points

variable (H : Matrix n n R) (L : κ → Matrix n n R) (A : Type u) [CommRing A] [Algebra R A]

/-- The invertible matrices over `A` commuting with every `L k`. -/
def commutant : Subgroup (GL n A) where
  carrier := {g | ∀ k, (g : Matrix n n A) * (L k).map (algebraMap R A) =
    (L k).map (algebraMap R A) * (g : Matrix n n A)}
  one_mem' k := by simp
  mul_mem' {g h} hg hh k := by
    simp only [Set.mem_ofPred_eq, Units.val_mul] at *
    rw [Matrix.mul_assoc, hh k, ← Matrix.mul_assoc, hg k, Matrix.mul_assoc]
  inv_mem' {g} hg k := by
    simp only [Set.mem_ofPred_eq] at *
    calc ((g⁻¹ : GL n A) : Matrix n n A) * (L k).map (algebraMap R A)
        = ((g⁻¹ : GL n A) : Matrix n n A) * (L k).map (algebraMap R A) *
            ((g : Matrix n n A) * ((g⁻¹ : GL n A) : Matrix n n A)) := by
          rw [Units.mul_inv, Matrix.mul_one]
      _ = ((g⁻¹ : GL n A) : Matrix n n A) * ((L k).map (algebraMap R A) * (g : Matrix n n A)) *
            ((g⁻¹ : GL n A) : Matrix n n A) := by
          simp only [Matrix.mul_assoc]
      _ = ((g⁻¹ : GL n A) : Matrix n n A) * ((g : Matrix n n A) * (L k).map (algebraMap R A)) *
            ((g⁻¹ : GL n A) : Matrix n n A) := by
          rw [hg k]
      _ = (L k).map (algebraMap R A) * ((g⁻¹ : GL n A) : Matrix n n A) := by
          rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- The isometries of the form with Gram matrix `H` over `A` that commute with every `L k`. -/
def subgroup : Subgroup (GL n A) :=
  FormIsometry.subgroup H False A ⊓ commutant L A

variable {H L A}

theorem mem_commutant_iff (g : GL n A) :
    g ∈ commutant L A ↔ ∀ k, (g : Matrix n n A) * (L k).map (algebraMap R A) =
      (L k).map (algebraMap R A) * (g : Matrix n n A) := Iff.rfl

theorem mem_subgroup_iff (g : GL n A) :
    g ∈ subgroup H L A ↔
      (g : Matrix n n A)ᵀ * H.map (algebraMap R A) * (g : Matrix n n A) = H.map (algebraMap R A) ∧
        ∀ k, (g : Matrix n n A) * (L k).map (algebraMap R A) =
          (L k).map (algebraMap R A) * (g : Matrix n n A) := by
  rw [subgroup, Subgroup.mem_inf, FormIsometry.mem_subgroup_iff, mem_commutant_iff]
  simp only [false_implies, and_true]

/-- Transport along a ring isomorphism `e : S ≃+* A` with `e ∘ φ = algebraMap R A`: the image of
`M` lies in `subgroup H L A` exactly when `M` satisfies the equations of `H` and `L` mapped to `S`
by `φ`. -/
theorem map_mem_subgroup_iff {S : Type*} [CommRing S] (φ : R →+* S) (e : S ≃+* A)
    (he : ∀ r, e (φ r) = algebraMap R A r) (M : GL n S) :
    Matrix.GeneralLinearGroup.map e.toRingHom M ∈ subgroup H L A ↔
      (M : Matrix n n S)ᵀ * H.map φ * (M : Matrix n n S) = H.map φ ∧
        ∀ k, (M : Matrix n n S) * (L k).map φ = (L k).map φ * (M : Matrix n n S) := by
  have hmap : ∀ X : Matrix n n R, X.map (algebraMap R A) = (X.map φ).map e.toRingHom := by
    intro X
    ext i j
    simp [he]
  have hv : ((Matrix.GeneralLinearGroup.map e.toRingHom M : GL n A) : Matrix n n A) =
      (M : Matrix n n S).map e.toRingHom := rfl
  have hinj : Function.Injective fun X : Matrix n n S => X.map e.toRingHom :=
    Matrix.map_injective e.injective
  rw [mem_subgroup_iff, hv]
  simp only [hmap]
  rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hinj.eq_iff]
  refine and_congr Iff.rfl (forall_congr' fun k => ?_)
  rw [← Matrix.map_mul, ← Matrix.map_mul, hinj.eq_iff]

end Points

section Ideal

variable (H : Matrix n n R) (L : κ → Matrix n n R)

/-- The commutation equations: the entries of `X L_k - L_k X` for the universal matrix `X`. -/
def commutatorRelations : Set (CoordinateRing n R) :=
  Set.range (fun p : κ × n × n =>
    (FormIsometry.universalMatrix n R * (L p.1).map (algebraMap R (CoordinateRing n R)) -
      (L p.1).map (algebraMap R (CoordinateRing n R)) * FormIsometry.universalMatrix n R)
        p.2.1 p.2.2)

/-- The ideal of the isometry equations of `H` and the commutation equations of `L`. -/
def ideal : Ideal (CoordinateRing n R) :=
  FormIsometry.ideal H False ⊔ Ideal.span (commutatorRelations L)

variable {H L}

theorem classify_eq_zero_iff {S : Type u} [CommRing S] [Algebra R S] (g : GL n S) :
    (∀ b ∈ ideal H L, classify (R := R) g b = 0) ↔ g ∈ subgroup H L S := by
  have key : ∀ I : Ideal (CoordinateRing n R),
      (∀ b ∈ I, classify (R := R) g b = 0) ↔ I ≤ RingHom.ker (classify (R := R) g) :=
    fun I => ⟨fun h b hb => RingHom.mem_ker.2 (h b hb), fun h b hb => RingHom.mem_ker.1 (h hb)⟩
  have hU : (FormIsometry.universalMatrix n R).map (classify (R := R) g) = (g : Matrix n n S) :=
    FormIsometry.universalMatrix_map_classify g
  have hL : ∀ k, ((L k).map (algebraMap R (CoordinateRing n R))).map (classify (R := R) g) =
      (L k).map (algebraMap R S) := by
    intro k
    rw [Matrix.map_map]
    congr 1
    funext r
    exact (classify (R := R) g).commutes r
  have hrel : ∀ k, (classify (R := R) g).mapMatrix
      (FormIsometry.universalMatrix n R * (L k).map (algebraMap R (CoordinateRing n R)) -
        (L k).map (algebraMap R (CoordinateRing n R)) * FormIsometry.universalMatrix n R) =
      (g : Matrix n n S) * (L k).map (algebraMap R S) -
        (L k).map (algebraMap R S) * (g : Matrix n n S) := by
    intro k
    simp only [map_sub, map_mul, AlgHom.mapMatrix_apply, hU, hL]
  rw [key, ideal, sup_le_iff, ← key, FormIsometry.classify_eq_zero_iff, Ideal.span_le, subgroup,
    Subgroup.mem_inf, mem_commutant_iff]
  refine and_congr Iff.rfl ⟨fun h k => ?_, ?_⟩
  · rw [← sub_eq_zero, ← hrel k]
    ext i j
    exact RingHom.mem_ker.1 (h ⟨(k, i, j), rfl⟩)
  · rintro h _ ⟨⟨k, i, j⟩, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have := congrArg (fun M => M i j) (hrel k)
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply] at this
    rw [this, h k, sub_self, Matrix.zero_apply]

end Ideal

section GroupScheme

variable (H : Matrix n n R) (L : κ → Matrix n n R)

/-- The subgroups `subgroup H L` are cut out of `GL_n` by `ideal H L`. -/
theorem isCutOutBy :
    Corepresented.IsCutOutBy (corepresentableBy n R) (fun A => subgroup H L A) (ideal H L) :=
  fun _ g => (classify_eq_zero_iff g).symm

/-- The group scheme over `Spec R` of the isometries of `H` commuting with every `L k`: the
spectrum of the quotient of the coordinate ring of `GL_n` by `ideal H L`. -/
abbrev groupScheme : GroupScheme (Spec R) :=
  Corepresented.cutGroupScheme (isCutOutBy H L)

/-- Its closed inclusion into `GL_n`. -/
abbrev inclusion : groupScheme H L ⟶ GeneralLinear.groupScheme n R :=
  Corepresented.cutHom (isCutOutBy H L)

instance isAffine_groupScheme : IsAffine (groupScheme H L).X.left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (CoordinateRing n R ⧸ ideal H L))))

theorem isClosedSubgroup_inclusion : IsClosedSubgroup (inclusion H L) :=
  Corepresented.isClosedSubgroup_cutHom _

/-- The points over an `R`-algebra `A` are the isometries over `A` commuting with every
`L k`. -/
def affinePointsEquiv (A : CommAlgCat.{u} R) :
    (groupScheme H L).affinePoints A ≃* subgroup H L A :=
  Corepresented.affinePointsEquiv _ (Corepresented.cutCorepresentableBy (isCutOutBy H L)) A

/-- The inclusion into `GL_n` is the inclusion of matrices. -/
theorem affinePointsEquiv_inclusion (A : CommAlgCat.{u} R)
    (x : (groupScheme H L).affinePoints A) :
    GeneralLinear.affinePointsEquiv n R A (x ≫ (inclusion H L).hom.hom) =
      (affinePointsEquiv H L A x : GL n A) :=
  Corepresented.groupSchemeMap_affinePoints _ _ _ x

/-- Over a topological algebra, the point comparison is a homeomorphism onto `subgroup H L A`
with the subspace topology of `GL_n(A)`. -/
def affinePointsHomeomorph (A : CommAlgCat.{u} R) [TopologicalSpace A] [IsTopologicalRing A] :
    (groupScheme H L).affinePoints A ≃ₜ* subgroup H L A := by
  let u := affinePointsEquiv H L A
  let h := GeneralLinear.affinePointsHomeomorph n R A
  let t := (groupScheme H L).affinePointsTarget (inclusion H L) A
  have hinc (x : (groupScheme H L).affinePoints A) : (u x : GL n A) = h (t x) :=
    (affinePointsEquiv_inclusion H L A x).symm
  have hht : Continuous fun x => h (t x) :=
    h.continuous.comp ((groupScheme H L).continuous_affinePointsTarget A (inclusion H L))
  haveI := Corepresented.isClosedImmersion_cutHom (isCutOutBy H L)
  have hI := isEmbedding_affinePointsTarget (groupScheme H L) (GeneralLinear.groupScheme n R)
    A (inclusion H L)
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
    [IsTopologicalRing A] (x : (groupScheme H L).affinePoints A) :
    affinePointsHomeomorph H L A x = affinePointsEquiv H L A x := rfl

end GroupScheme

section Parabolic

variable (H : Matrix n n R) (L : κ → Matrix n n R) (e : n → ℤ)

/-- The points of the block parabolic subgroup of weights `e`: the elements `g` of
`subgroup H L A` with `g i j = 0` whenever `e i < e j`. -/
abbrev parabolicFamily (A : CommAlgCat.{u} R) : Subgroup (subgroup H L A) :=
  (blockParabolicSubgroup A e).comap (subgroup H L A).subtype

theorem isCutOutBy_parabolic :
    Corepresented.IsCutOutBy (Corepresented.cutCorepresentableBy (isCutOutBy H L))
      (parabolicFamily H L e)
      ((entryIdeal n R (fun i j => e i < e j) 0).map (Ideal.Quotient.mk (ideal H L))) :=
  (isCutOutBy H L).restrict (isCutOutBy_blockParabolic e)

/-- Intersection with the general linear block parabolic of weights `e`. -/
abbrev parabolic : GroupScheme (Spec R) :=
  Corepresented.cutGroupScheme (isCutOutBy_parabolic H L e)

/-- Its closed inclusion into `groupScheme H L`. -/
abbrev parabolicHom : parabolic H L e ⟶ groupScheme H L :=
  Corepresented.cutHom (isCutOutBy_parabolic H L e)

/-- The points of the block Levi subgroup inside the parabolic: `g i j = 0` whenever
`e i ≠ e j`. -/
abbrev leviFamily (A : CommAlgCat.{u} R) : Subgroup (parabolicFamily H L e A) :=
  ((blockLeviSubgroup A e).comap (subgroup H L A).subtype).comap
    (parabolicFamily H L e A).subtype

theorem isCutOutBy_levi :
    Corepresented.IsCutOutBy (Corepresented.cutCorepresentableBy (isCutOutBy_parabolic H L e))
      (leviFamily H L e)
      (((entryIdeal n R (fun i j => e i ≠ e j) 0).map (Ideal.Quotient.mk (ideal H L))).map
        (Ideal.Quotient.mk _)) :=
  (isCutOutBy_parabolic H L e).restrict ((isCutOutBy H L).restrict (isCutOutBy_blockLevi e))

/-- Intersection with the general linear block Levi of weights `e`. -/
abbrev levi : GroupScheme (Spec R) :=
  Corepresented.cutGroupScheme (isCutOutBy_levi H L e)

/-- The closed inclusion of the Levi subgroup into the parabolic. -/
abbrev leviHom : levi H L e ⟶ parabolic H L e :=
  Corepresented.cutHom (isCutOutBy_levi H L e)

/-- The points in the unipotent radical of the general linear block parabolic satisfy
`g i j = δ i j` whenever
`e i ≤ e j`. -/
abbrev unipotentFamily (A : CommAlgCat.{u} R) : Subgroup (parabolicFamily H L e A) :=
  ((blockUnipotentSubgroup A e).comap (subgroup H L A).subtype).comap
    (parabolicFamily H L e A).subtype

theorem isCutOutBy_unipotent :
    Corepresented.IsCutOutBy (Corepresented.cutCorepresentableBy (isCutOutBy_parabolic H L e))
      (unipotentFamily H L e)
      (((entryIdeal n R (fun i j => e i ≤ e j) (fun i j => (1 : Matrix n n R) i j)).map
        (Ideal.Quotient.mk (ideal H L))).map (Ideal.Quotient.mk _)) :=
  (isCutOutBy_parabolic H L e).restrict
    ((isCutOutBy H L).restrict (isCutOutBy_blockUnipotent e))

/-- Intersection with the general linear block unipotent subgroup of weights `e`. -/
abbrev unipotent : GroupScheme (Spec R) :=
  Corepresented.cutGroupScheme (isCutOutBy_unipotent H L e)

/-- The closed inclusion of the unipotent subgroup into the parabolic. -/
abbrev unipotentHom : unipotent H L e ⟶ parabolic H L e :=
  Corepresented.cutHom (isCutOutBy_unipotent H L e)

/-- The points of the parabolic over `A` are the elements of `subgroup H L A` in the block
parabolic subgroup. -/
def parabolicPointsEquiv (A : CommAlgCat.{u} R) :
    (parabolic H L e).affinePoints A ≃* parabolicFamily H L e A :=
  Corepresented.affinePointsEquiv _
    (Corepresented.cutCorepresentableBy (isCutOutBy_parabolic H L e)) A

/-- The points of the Levi subgroup over `A`, as elements of the parabolic. -/
def leviPointsEquiv (A : CommAlgCat.{u} R) :
    (levi H L e).affinePoints A ≃* leviFamily H L e A :=
  Corepresented.affinePointsEquiv _
    (Corepresented.cutCorepresentableBy (isCutOutBy_levi H L e)) A

/-- The points of the unipotent subgroup over `A`, as elements of the parabolic. -/
def unipotentPointsEquiv (A : CommAlgCat.{u} R) :
    (unipotent H L e).affinePoints A ≃* unipotentFamily H L e A :=
  Corepresented.affinePointsEquiv _
    (Corepresented.cutCorepresentableBy (isCutOutBy_unipotent H L e)) A

theorem affinePointsEquiv_parabolicHom (A : CommAlgCat.{u} R)
    (x : (parabolic H L e).affinePoints A) :
    affinePointsEquiv H L A (x ≫ (parabolicHom H L e).hom.hom) =
      (parabolicPointsEquiv H L e A x : subgroup H L A) :=
  Corepresented.affinePointsEquiv_cutHom _ A x

theorem parabolicPointsEquiv_leviHom (A : CommAlgCat.{u} R) (x : (levi H L e).affinePoints A) :
    parabolicPointsEquiv H L e A (x ≫ (leviHom H L e).hom.hom) =
      (leviPointsEquiv H L e A x : parabolicFamily H L e A) :=
  Corepresented.affinePointsEquiv_cutHom _ A x

theorem parabolicPointsEquiv_unipotentHom (A : CommAlgCat.{u} R)
    (x : (unipotent H L e).affinePoints A) :
    parabolicPointsEquiv H L e A (x ≫ (unipotentHom H L e).hom.hom) =
      (unipotentPointsEquiv H L e A x : parabolicFamily H L e A) :=
  Corepresented.affinePointsEquiv_cutHom _ A x

/-- A point of `groupScheme H L` comes from the parabolic exactly when its matrix lies in the
block parabolic subgroup of `GL_n`. -/
theorem mem_range_parabolicHom_iff (A : CommAlgCat.{u} R)
    (y : (groupScheme H L).affinePoints A) :
    y ∈ ((parabolic H L e).affinePointsTarget (parabolicHom H L e) A).range ↔
      (affinePointsEquiv H L A y : GL n A) ∈ blockParabolicSubgroup A e :=
  Corepresented.mem_range_cutHom_iff _ A y

/-- A point of the parabolic comes from the Levi subgroup exactly when its matrix is block
diagonal. -/
theorem mem_range_leviHom_iff (A : CommAlgCat.{u} R) (y : (parabolic H L e).affinePoints A) :
    y ∈ ((levi H L e).affinePointsTarget (leviHom H L e) A).range ↔
      ((parabolicPointsEquiv H L e A y : subgroup H L A) : GL n A) ∈
        blockLeviSubgroup A e :=
  Corepresented.mem_range_cutHom_iff _ A y

/-- A point of the parabolic comes from the unipotent subgroup exactly when its matrix is block
unipotent. -/
theorem mem_range_unipotentHom_iff (A : CommAlgCat.{u} R)
    (y : (parabolic H L e).affinePoints A) :
    y ∈ ((unipotent H L e).affinePointsTarget (unipotentHom H L e) A).range ↔
      ((parabolicPointsEquiv H L e A y : subgroup H L A) : GL n A) ∈
        blockUnipotentSubgroup A e :=
  Corepresented.mem_range_cutHom_iff _ A y

/-- A point of `groupScheme H L` comes from the Levi subgroup exactly when its matrix is block
diagonal. -/
theorem mem_range_levi_iff (A : CommAlgCat.{u} R) (y : (groupScheme H L).affinePoints A) :
    y ∈ ((levi H L e).affinePointsTarget (leviHom H L e ≫ parabolicHom H L e) A).range ↔
      (affinePointsEquiv H L A y : GL n A) ∈ blockLeviSubgroup A e := by
  constructor
  · rintro ⟨x, rfl⟩
    have h := (leviPointsEquiv H L e A x).2
    have hc : (levi H L e).affinePointsTarget (leviHom H L e ≫ parabolicHom H L e) A x =
        (x ≫ (leviHom H L e).hom.hom) ≫ (parabolicHom H L e).hom.hom := by
      rw [GroupScheme.affinePointsTarget_apply, Category.assoc]
      rfl
    rw [hc, affinePointsEquiv_parabolicHom, parabolicPointsEquiv_leviHom]
    exact h
  · intro h
    obtain ⟨x, rfl⟩ := (mem_range_parabolicHom_iff H L e A y).2 fun i j hij =>
      h i j (ne_of_lt (show e i < e j from hij))
    rw [GroupScheme.affinePointsTarget_apply, affinePointsEquiv_parabolicHom] at h
    obtain ⟨z, rfl⟩ := (mem_range_leviHom_iff H L e A x).2 h
    refine ⟨z, ?_⟩
    rw [GroupScheme.affinePointsTarget_apply, GroupScheme.affinePointsTarget_apply,
      GroupScheme.affinePointsTarget_apply, Category.assoc]
    rfl

/-- A point of `groupScheme H L` comes from the unipotent subgroup exactly when its matrix is
block unipotent. -/
theorem mem_range_unipotent_iff (A : CommAlgCat.{u} R) (y : (groupScheme H L).affinePoints A) :
    y ∈ ((unipotent H L e).affinePointsTarget (unipotentHom H L e ≫ parabolicHom H L e)
        A).range ↔
      (affinePointsEquiv H L A y : GL n A) ∈ blockUnipotentSubgroup A e := by
  constructor
  · rintro ⟨x, rfl⟩
    have h := (unipotentPointsEquiv H L e A x).2
    have hc : (unipotent H L e).affinePointsTarget (unipotentHom H L e ≫ parabolicHom H L e)
        A x = (x ≫ (unipotentHom H L e).hom.hom) ≫ (parabolicHom H L e).hom.hom := by
      rw [GroupScheme.affinePointsTarget_apply, Category.assoc]
      rfl
    rw [hc, affinePointsEquiv_parabolicHom, parabolicPointsEquiv_unipotentHom]
    exact h
  · intro h
    obtain ⟨x, rfl⟩ := (mem_range_parabolicHom_iff H L e A y).2 fun i j hij =>
      (h i j (show e i < e j from hij).le).trans
        (Matrix.one_apply_ne fun hh => (show e i < e j from hij).ne (congrArg e hh))
    rw [GroupScheme.affinePointsTarget_apply, affinePointsEquiv_parabolicHom] at h
    obtain ⟨z, rfl⟩ := (mem_range_unipotentHom_iff H L e A x).2 h
    refine ⟨z, ?_⟩
    rw [GroupScheme.affinePointsTarget_apply, GroupScheme.affinePointsTarget_apply,
      GroupScheme.affinePointsTarget_apply, Category.assoc]
    rfl

end Parabolic

end Langlands.GroupScheme.HermitianIsometry
