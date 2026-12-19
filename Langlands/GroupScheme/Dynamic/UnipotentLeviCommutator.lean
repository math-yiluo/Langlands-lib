import Langlands.GroupScheme.Dynamic.UnipotentTriangularCoordinates
import Langlands.GroupScheme.Dynamic.Representability
import Langlands.GroupScheme.Dynamic.LimitMap

/-! # Commutators with points of the centralizer of a cocharacter -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.Corepresented

namespace UnipotentPrimitive

variable {R : CommRingCat.{u}} {F : CommAlgCat.{u} R ⥤ GrpCat.{u}}
  {B : CommAlgCat.{u} R} {e : (F ⋙ forget GrpCat).CorepresentableBy B}
  (χ : (Gm (Spec R)).toGrp ⟶ groupScheme F e) {A : CommAlgCat.{u} R}

/-- A point of the centralizer of the cocharacter has constant coefficients under the
coaction. -/
theorem coaction_eval_eq_C_of_mem_centralizer (z : F.obj A)
    (hz : z ∈ affineSubgroups (Dynamic.centralizer χ) A) (b : B) :
    AddMonoidAlgebra.mapRingHom ℤ (coord e z).toRingHom ((coaction χ).hom b) =
      LaurentPolynomial.C (coord e z b) := by
  have h := (mem_centralizer_iff χ ((affinePointsEquiv F e A).symm z)).1 hz b
  refine LaurentPolynomial.ext fun n => ?_
  have hn := h n
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, map_sub, sub_eq_zero] at hn
  change pointRing (affinePoint e z) _ = pointRing (affinePoint e z) _ at hn
  rw [pointRing_affinePoint, pointRing_affinePoint] at hn
  rw [AddMonoidAlgebra.coeff_mapRingHom]
  change coord e z (((coaction χ).hom b).coeff n) = (LaurentPolynomial.C (coord e z b)).coeff n
  rw [hn, ← LaurentPolynomial.single_eq_C, ← LaurentPolynomial.single_eq_C,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finsupp.single_apply]
  split_ifs <;> simp

/-- Points of the centralizer of the cocharacter normalize the dynamic unipotent group. -/
theorem conj_mem_unipotent_of_mem_centralizer (z : F.obj A)
    (hz : z ∈ affineSubgroups (Dynamic.centralizer χ) A) (u : (unipotentFunctor χ).obj A) :
    z * u.val * z⁻¹ ∈ affineSubgroups (Dynamic.unipotent χ) A := by
  change (affinePointsEquiv F e A).symm (z * u.val * z⁻¹) ∈
    (Dynamic.unipotent χ).carrier ((algSpec R).obj (op A))
  rw [map_mul, map_mul, map_inv]
  exact (Subgroup.mem_normalizer_iff.1
    (Dynamic.centralizer_le_normalizer_unipotent χ ((algSpec R).obj (op A)) hz) _).1 u.property

/-- Conjugation by a point of the centralizer, on points of the dynamic unipotent group. -/
def leviConj (z : F.obj A) (hz : z ∈ affineSubgroups (Dynamic.centralizer χ) A)
    (u : (unipotentFunctor χ).obj A) : (unipotentFunctor χ).obj A :=
  ⟨z * u.val * z⁻¹, conj_mem_unipotent_of_mem_centralizer χ z hz u⟩

theorem leviConj_val (z : F.obj A) (hz : z ∈ affineSubgroups (Dynamic.centralizer χ) A)
    (u : (unipotentFunctor χ).obj A) : (leviConj χ z hz u).val = z * u.val * z⁻¹ := rfl

omit χ in
/-- Membership in the points of a subgroup functor is preserved by change of test algebra. -/
theorem map_mem_affineSubgroups (K : SubgroupFunctor (groupScheme F e))
    {A A' : CommAlgCat.{u} R} (g : A ⟶ A') {z : F.obj A} (hz : z ∈ affineSubgroups K A) :
    F.map g z ∈ affineSubgroups K A' := by
  change (affinePointsEquiv F e A').symm (F.map g z) ∈ K.carrier ((algSpec R).obj (op A'))
  have h : (affinePointsEquiv F e A').symm (F.map g z) =
      (algSpec R).map g.op ≫ (affinePointsEquiv F e A).symm z := by
    apply (affinePointsEquiv F e A').injective
    rw [MulEquiv.apply_symm_apply, affinePointsEquiv_naturality, MulEquiv.apply_symm_apply]
  rw [h]
  exact K.comp_mem _ hz

/-- The commutator `u⁻¹ z u z⁻¹` of a point `u` of the dynamic unipotent group with a point `z`
of the centralizer, as a point of the dynamic unipotent group. -/
def leviComm (z : F.obj A) (hz : z ∈ affineSubgroups (Dynamic.centralizer χ) A)
    (u : (unipotentFunctor χ).obj A) : (unipotentFunctor χ).obj A :=
  u⁻¹ * leviConj χ z hz u

theorem leviComm_val (z : F.obj A) (hz : z ∈ affineSubgroups (Dynamic.centralizer χ) A)
    (u : (unipotentFunctor χ).obj A) : (leviComm χ z hz u).val = u.val⁻¹ * (z * u.val * z⁻¹) :=
  rfl

/-- The cocycle identity `[uv, z] = v⁻¹ [u, z] v [v, z]`. -/
theorem leviComm_mul (z : F.obj A) (hz : z ∈ affineSubgroups (Dynamic.centralizer χ) A)
    (u v : (unipotentFunctor χ).obj A) :
    leviComm χ z hz (u * v) = v⁻¹ * leviComm χ z hz u * v * leviComm χ z hz v := by
  apply Subtype.ext
  change (u.val * v.val)⁻¹ * (z * (u.val * v.val) * z⁻¹) =
    v.val⁻¹ * (u.val⁻¹ * (z * u.val * z⁻¹)) * v.val * (v.val⁻¹ * (z * v.val * z⁻¹))
  group

section Triangular

variable {n : ℕ} {y : Fin n → quotientAlgebra (unipotentIdeal χ)}
  (hbij : Function.Bijective
    (MvPolynomial.aeval y : MvPolynomial (Fin n) R →ₐ[R] quotientAlgebra (unipotentIdeal χ)))
  (d : Fin n → ℕ)

variable {χ} in
/-- The point over the dual numbers whose coordinates are `ε` times those of `u` in degree
`i + 1` and vanish in all other degrees. -/
def leadDual (i : ℕ) (u : (unipotentFunctor χ).obj A) : (unipotentFunctor χ).obj (dualAlg A) :=
  ofCoord (unipotentCorepresentation χ)
    ((MvPolynomial.aeval fun j => if d j = i + 1 then
        (TrivSqZeroExt.inr (coord (unipotentCorepresentation χ) u (y j)) : DualNumber A)
        else 0).comp
      (AlgEquiv.ofBijective _ hbij).symm.toAlgHom)

variable {χ} in
theorem coord_leadDual (i : ℕ) (u : (unipotentFunctor χ).obj A) (j : Fin n) :
    coord (unipotentCorepresentation χ) (leadDual hbij d i u) (y j) =
      if d j = i + 1 then TrivSqZeroExt.inr (coord (unipotentCorepresentation χ) u (y j))
      else 0 := by
  have h : (AlgEquiv.ofBijective _ hbij).symm (y j) = MvPolynomial.X j := by
    rw [AlgEquiv.symm_apply_eq, AlgEquiv.ofBijective_apply, MvPolynomial.aeval_X]
  rw [leadDual, coord_ofCoord, AlgHom.comp_apply]
  erw [h]
  rw [MvPolynomial.aeval_X]

variable (hy : ∀ j, y j ∈ CommutativeAlgebra.GradedLine.homog (isGrading_unipCoaction χ) (d j))

variable {χ}

include hbij hy in
/-- The commutator of a point of the centralizer with a point of the dynamic unipotent group
whose coordinates vanish in degrees at most `i`: pushed to the dual numbers, the commutator with
the degree-`i + 1` part of `u` has `ε` times its coordinates in degrees at most `i + 1`. -/
theorem coord_leviComm_leadDual (hd : ∀ j, 0 < d j) (z : F.obj A)
    (hz : z ∈ affineSubgroups (Dynamic.centralizer χ) A) (i : ℕ) (u : (unipotentFunctor χ).obj A)
    (hu : ∀ j, d j ≤ i → coord (unipotentCorepresentation χ) u (y j) = 0)
    (k : Fin n) (hk : d k ≤ i + 1) :
    coord (unipotentCorepresentation χ)
        (leviComm χ (F.map (dualConstHom A) z)
          (map_mem_affineSubgroups _ (dualConstHom A) hz) (leadDual hbij d i u)) (y k) =
      TrivSqZeroExt.inr (coord (unipotentCorepresentation χ) (leviComm χ z hz u) (y k)) :=
  (coord_dual_commutator hbij d hy hd z (coaction_eval_eq_C_of_mem_centralizer χ z hz) i u
    (leviComm χ z hz u) hu rfl (leadDual hbij d i u) _ (coord_leadDual hbij d i u) rfl k hk).1

include hbij hy in
/-- The commutator of a point of the centralizer with a point of the dynamic unipotent group
whose coordinates vanish in degrees at most `i` again has vanishing coordinates in these
degrees. -/
theorem coord_leviComm_eq_zero (hd : ∀ j, 0 < d j) (z : F.obj A)
    (hz : z ∈ affineSubgroups (Dynamic.centralizer χ) A) (i : ℕ) (u : (unipotentFunctor χ).obj A)
    (hu : ∀ j, d j ≤ i → coord (unipotentCorepresentation χ) u (y j) = 0)
    (k : Fin n) (hk : d k ≤ i) :
    coord (unipotentCorepresentation χ) (leviComm χ z hz u) (y k) = 0 :=
  (coord_dual_commutator hbij d hy hd z (coaction_eval_eq_C_of_mem_centralizer χ z hz) i u
    (leviComm χ z hz u) hu rfl (leadDual hbij d i u)
    (leviComm χ (F.map (dualConstHom A) z)
      (map_mem_affineSubgroups _ (dualConstHom A) hz) (leadDual hbij d i u))
    (coord_leadDual hbij d i u) rfl k (by omega)).2 hk

include hbij hy in
/-- Commutators with a point of the centralizer are additive in degrees at most `i + 1` along
right translation by a point whose coordinates vanish in degrees at most `i`. -/
theorem coord_leviComm_mul (hd : ∀ j, 0 < d j) (z : F.obj A)
    (hz : z ∈ affineSubgroups (Dynamic.centralizer χ) A) (u v : (unipotentFunctor χ).obj A)
    (i : ℕ) (hv : ∀ j, d j ≤ i → coord (unipotentCorepresentation χ) v (y j) = 0)
    (k : Fin n) (hk : d k ≤ i + 1) :
    coord (unipotentCorepresentation χ) (leviComm χ z hz (u * v)) (y k) =
      coord (unipotentCorepresentation χ) (leviComm χ z hz u) (y k) +
        coord (unipotentCorepresentation χ) (leviComm χ z hz v) (y k) := by
  rw [leviComm_mul, coord_mul_eq_add_of_vanish hbij d hy hd _ _ i
    (fun j hj => coord_leviComm_eq_zero hbij d hy hd z hz i v hv j hj) k hk,
    coord_conj_eq_of_vanish hbij d hy hd _ _ i hv k hk]

end Triangular

/-- Commutators with points of the centralizer commute with change of test algebra. -/
theorem map_leviComm {A A' : CommAlgCat.{u} R} (g : A ⟶ A') (z : F.obj A)
    (hz : z ∈ affineSubgroups (Dynamic.centralizer χ) A) (u : (unipotentFunctor χ).obj A) :
    (unipotentFunctor χ).map g (leviComm χ z hz u) =
      leviComm χ (F.map g z) (map_mem_affineSubgroups _ g hz) ((unipotentFunctor χ).map g u) := by
  apply Subtype.ext
  change F.map g (u.val⁻¹ * (z * u.val * z⁻¹)) =
    (F.map g u.val)⁻¹ * (F.map g z * F.map g u.val * (F.map g z)⁻¹)
  simp only [map_mul, map_inv]

theorem leviComm_congr {z z' : F.obj A} (hz : z ∈ affineSubgroups (Dynamic.centralizer χ) A)
    (hz' : z' ∈ affineSubgroups (Dynamic.centralizer χ) A) (h : z = z')
    (u : (unipotentFunctor χ).obj A) : leviComm χ z hz u = leviComm χ z' hz' u := by
  subst h
  rfl

section DualMap

/-- The map of dual numbers induced by a map of test algebras. -/
def dualMap {A A' : CommAlgCat.{u} R} (g : A ⟶ A') : dualAlg A ⟶ dualAlg A' :=
  CommAlgCat.ofHom (DualNumber.lift ⟨((TrivSqZeroExt.inlAlgHom R A' A').comp g.hom,
    DualNumber.eps), DualNumber.eps_mul_eps, fun _ => Commute.all _ _⟩)

theorem dualMap_apply {A A' : CommAlgCat.{u} R} (g : A ⟶ A') (a : DualNumber A) :
    (dualMap g).hom a = TrivSqZeroExt.inl (g.hom a.fst) + TrivSqZeroExt.inr (g.hom a.snd) := by
  rw [dualMap, CommAlgCat.hom_ofHom, DualNumber.lift_apply_apply]
  congr 1
  change TrivSqZeroExt.inl (g.hom a.snd) * TrivSqZeroExt.inr 1 = _
  rw [TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]

theorem dualMap_fst {A A' : CommAlgCat.{u} R} (g : A ⟶ A') (a : DualNumber A) :
    ((dualMap g).hom a).fst = g.hom a.fst := by
  rw [dualMap_apply, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
    add_zero]

theorem dualMap_snd {A A' : CommAlgCat.{u} R} (g : A ⟶ A') (a : DualNumber A) :
    ((dualMap g).hom a).snd = g.hom a.snd := by
  rw [dualMap_apply, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
    zero_add]

theorem dualConstHom_comp_dualMap {A A' : CommAlgCat.{u} R} (g : A ⟶ A') :
    dualConstHom A ≫ dualMap g = g ≫ dualConstHom A' := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro a
  change (dualMap g).hom (TrivSqZeroExt.inl a) = TrivSqZeroExt.inl (g.hom a)
  rw [dualMap_apply, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, map_zero,
    TrivSqZeroExt.inr_zero, add_zero]

theorem dualMap_comp {A A' A'' : CommAlgCat.{u} R} (f : A ⟶ A') (g : A' ⟶ A'') :
    dualMap (f ≫ g) = dualMap f ≫ dualMap g := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro a
  change (dualMap (f ≫ g)).hom a = (dualMap g).hom ((dualMap f).hom a)
  apply TrivSqZeroExt.ext
  · rw [dualMap_fst, dualMap_fst, dualMap_fst]
    rfl
  · rw [dualMap_snd, dualMap_snd, dualMap_snd]
    rfl

theorem dualMap_id (A : CommAlgCat.{u} R) : dualMap (𝟙 A) = 𝟙 (dualAlg A) := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro a
  change (dualMap (𝟙 A)).hom a = a
  apply TrivSqZeroExt.ext
  · rw [dualMap_fst]
    rfl
  · rw [dualMap_snd]
    rfl

end DualMap

section Polynomial

variable {n : ℕ} {y : Fin n → quotientAlgebra (unipotentIdeal χ)}
  (hbij : Function.Bijective
    (MvPolynomial.aeval y : MvPolynomial (Fin n) R →ₐ[R] quotientAlgebra (unipotentIdeal χ)))

/-- The polynomial algebra in `n` variables over a test algebra. -/
abbrev mvPolyAlg (n : ℕ) (A : CommAlgCat.{u} R) : CommAlgCat.{u} R :=
  CommAlgCat.of R (MvPolynomial (Fin n) A)

/-- The constant polynomials. -/
abbrev mvConstHom (n : ℕ) (A : CommAlgCat.{u} R) : A ⟶ mvPolyAlg n A :=
  CommAlgCat.ofHom ((Algebra.ofId A (MvPolynomial (Fin n) A)).restrictScalars R)

variable {χ} in
/-- The point of the dynamic unipotent group over the polynomial algebra whose coordinates are
the variables. -/
def univPoint (A : CommAlgCat.{u} R) : (unipotentFunctor χ).obj (mvPolyAlg n A) :=
  ofCoord (unipotentCorepresentation χ)
    ((MvPolynomial.aeval fun j => (MvPolynomial.X j : MvPolynomial (Fin n) A)).comp
      (AlgEquiv.ofBijective _ hbij).symm.toAlgHom)

variable {χ} in
theorem coord_univPoint (A : CommAlgCat.{u} R) (j : Fin n) :
    coord (unipotentCorepresentation χ) (univPoint hbij A) (y j) = MvPolynomial.X j := by
  have h : (AlgEquiv.ofBijective _ hbij).symm (y j) = MvPolynomial.X j := by
    rw [AlgEquiv.symm_apply_eq, AlgEquiv.ofBijective_apply, MvPolynomial.aeval_X]
  rw [univPoint, coord_ofCoord, AlgHom.comp_apply]
  erw [h]
  rw [MvPolynomial.aeval_X]

/-- Evaluation of polynomials at the coordinates of a point. -/
def coordEval (u : (unipotentFunctor χ).obj A) : mvPolyAlg n A ⟶ A :=
  CommAlgCat.ofHom ((MvPolynomial.aeval fun j => coord (unipotentCorepresentation χ) u (y j)).restrictScalars R)

theorem coordEval_apply (u : (unipotentFunctor χ).obj A) (p : MvPolynomial (Fin n) A) :
    (coordEval χ (y := y) u).hom p =
      MvPolynomial.eval (fun j => coord (unipotentCorepresentation χ) u (y j)) p := by
  rw [coordEval, CommAlgCat.hom_ofHom, AlgHom.restrictScalars_apply]
  rfl

theorem mvConstHom_comp_coordEval (u : (unipotentFunctor χ).obj A) :
    mvConstHom n A ≫ coordEval χ (y := y) u = 𝟙 A := by
  ext a
  change (coordEval χ (y := y) u).hom (MvPolynomial.C a) = a
  rw [coordEval_apply, MvPolynomial.eval_C]

include hbij in
theorem map_coordEval_univPoint (u : (unipotentFunctor χ).obj A) :
    (unipotentFunctor χ).map (coordEval χ (y := y) u) (univPoint hbij A) = u := by
  apply coord_injective (unipotentCorepresentation χ)
  apply algHom_ext_of_aeval_surjective χ hbij.2
  intro j
  rw [coord_map, AlgHom.comp_apply, coord_univPoint, coordEval_apply, MvPolynomial.eval_X]

include hbij in
/-- **Polynomiality of commutators.** For a point `z` of the centralizer over the dual numbers,
the `ε`-parts of the coordinates of the commutators of `z` with constant points `u` of the
dynamic unipotent group are polynomials in the coordinates of `u`. -/
theorem exists_poly_leviComm (z : F.obj (dualAlg A))
    (hz : z ∈ affineSubgroups (Dynamic.centralizer χ) (dualAlg A)) :
    ∃ Q : Fin n → MvPolynomial (Fin n) A, ∀ (u : (unipotentFunctor χ).obj A) (k : Fin n),
      (coord (unipotentCorepresentation χ)
          (leviComm χ z hz ((unipotentFunctor χ).map (dualConstHom A) u)) (y k)).snd =
        MvPolynomial.eval (fun j => coord (unipotentCorepresentation χ) u (y j)) (Q k) := by
  let zU := F.map (dualMap (mvConstHom n A)) z
  have hzU : zU ∈ affineSubgroups (Dynamic.centralizer χ) (dualAlg (mvPolyAlg n A)) :=
    map_mem_affineSubgroups _ _ hz
  refine ⟨fun k => (coord (unipotentCorepresentation χ) (leviComm χ zU hzU
    ((unipotentFunctor χ).map (dualConstHom (mvPolyAlg n A)) (univPoint hbij A))) (y k)).snd,
    fun u k => ?_⟩
  have hz' : F.map (dualMap (coordEval χ (y := y) u)) zU = z := by
    change F.map (dualMap (coordEval χ (y := y) u)) (F.map (dualMap (mvConstHom n A)) z) = z
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← dualMap_comp, mvConstHom_comp_coordEval,
      dualMap_id, F.map_id]
    rfl
  have hu' : (unipotentFunctor χ).map (dualConstHom A) u =
      (unipotentFunctor χ).map (dualMap (coordEval χ (y := y) u))
        ((unipotentFunctor χ).map (dualConstHom (mvPolyAlg n A)) (univPoint hbij A)) := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, dualConstHom_comp_dualMap,
      Functor.map_comp, ConcreteCategory.comp_apply, map_coordEval_univPoint]
  have key : leviComm χ z hz ((unipotentFunctor χ).map (dualConstHom A) u) =
      (unipotentFunctor χ).map (dualMap (coordEval χ (y := y) u)) (leviComm χ zU hzU
        ((unipotentFunctor χ).map (dualConstHom (mvPolyAlg n A)) (univPoint hbij A))) := by
    rw [map_leviComm, ← hu']
    exact leviComm_congr χ _ _ hz'.symm _
  rw [key, coord_map, AlgHom.comp_apply, dualMap_snd, coordEval_apply]

end Polynomial

end UnipotentPrimitive

end Langlands.GroupScheme.Corepresented
