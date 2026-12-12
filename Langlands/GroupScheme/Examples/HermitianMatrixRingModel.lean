import Langlands.GroupScheme.AffineWeilSmooth
import Langlands.GroupScheme.CorepresentedInvolutionFixed
import Langlands.GroupScheme.Examples.HermitianMatrixGroupScheme
import Langlands.GroupScheme.SpecialLinearGeometry

/-! # Smooth affine models of Hermitian special unitary matrices -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.GroupScheme.HermitianMatrix

open SU3Root

/-- Inverse-adjoint conjugation by a Hermitian Gram matrix has square the identity. -/
theorem gramTwist_involutive {A n : Type*} [CommRing A] [Fintype n] [DecidableEq n]
    {c : RingInvolution A} (H : Form c n) : Function.Involutive (gramTwist H) := by
  let M : Matrix n n A := H.gram
  let N : Matrix n n A := (H.gram⁻¹ : Matrix.GeneralLinearGroup n A)
  have hMN : M * N = 1 := gram_mul_gram_inv H
  have hNM : N * M = 1 := gram_inv_mul_gram H
  have hM : adjoint c M = M := H.hermitian
  have hN : adjoint c N = N := by
    have h : adjoint c N * M = 1 := by
      rw [← hM, ← adjoint_mul, hMN, adjoint_one]
    calc
      adjoint c N = adjoint c N * (M * N) := by rw [hMN, Matrix.mul_one]
      _ = N := by rw [← Matrix.mul_assoc, h, Matrix.one_mul]
  intro g
  apply Subtype.ext
  rw [coe_gramTwist, ← map_inv, coe_gramTwist, inv_inv]
  change N * adjoint c (N * adjoint c (g : Matrix n n A) * M) * M = (g : Matrix n n A)
  rw [adjoint_mul, adjoint_mul, hM, hN, adjoint_adjoint]
  calc
    _ = (N * M) * (g : Matrix n n A) * (N * M) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hNM, Matrix.one_mul, Matrix.mul_one]

namespace RingModel

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {n : Type} [Fintype n] [DecidableEq n]
  {c : S ≃ₐ[R] S} (hc : Function.Involutive c)

/-- The involution on the coefficient algebra. -/
abbrev coefficientInvolution : RingInvolution S := ⟨c.toRingEquiv, hc⟩

/-- Extend the involution to the tensor product by fixing the test algebra. -/
def tensorInvolution (T : CommAlgCat.{u} (CommRingCat.of R)) : RingInvolution (S ⊗[R] T) where
  bar := (Algebra.TensorProduct.congr c (AlgEquiv.refl : T ≃ₐ[R] T)).toRingEquiv
  involutive := by
    let e := (Algebra.TensorProduct.congr c (AlgEquiv.refl : T ≃ₐ[R] T)).toRingEquiv
    change Function.Involutive e
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul s t =>
      change c (c s) ⊗ₜ[R] t = s ⊗ₜ[R] t
      rw [hc]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- The coefficient map on tensor products induced by a map of affine tests. -/
abbrev tensorMap {T T' : CommAlgCat.{u} (CommRingCat.of R)} (f : T ⟶ T') :
    S ⊗[R] T →+* S ⊗[R] T' :=
  ((AffineWeil.tensorFunctor R S).map f).hom.toRingHom

theorem tensorMap_bar {T T' : CommAlgCat.{u} (CommRingCat.of R)} (f : T ⟶ T')
    (x : S ⊗[R] T) :
    tensorMap (S := S) f ((tensorInvolution hc T).bar x) =
      (tensorInvolution hc T').bar (tensorMap f x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s t => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

variable (H : Form (coefficientInvolution hc) n)

/-- The Gram matrix extended to the tensor coefficient algebra. -/
def tensorForm (T : CommAlgCat.{u} (CommRingCat.of R)) : Form (tensorInvolution hc T) n :=
  H.map (algebraMap S (S ⊗[R] T)) (fun _ => rfl)

theorem tensorForm_map {T T' : CommAlgCat.{u} (CommRingCat.of R)} (f : T ⟶ T') :
    (tensorForm hc H T).map (tensorMap f) (tensorMap_bar hc f) = tensorForm hc H T' := by
  apply Form.ext
  rw [Form.map_gram]
  change Matrix.GeneralLinearGroup.map _
      (Matrix.GeneralLinearGroup.map (algebraMap S (S ⊗[R] T)) H.gram) =
    Matrix.GeneralLinearGroup.map (algebraMap S (S ⊗[R] T')) H.gram
  rw [← MonoidHom.comp_apply, ← Matrix.GeneralLinearGroup.map_comp]
  congr 2
  ext x
  exact (((AffineWeil.tensorFunctor R S).map f).hom.commutes x)

variable (R S n) in
/-- The affine point functor of the Weil-restricted special linear group. -/
abbrev ambientFunctor : CommAlgCat.{u} (CommRingCat.of R) ⥤ GrpCat.{u} :=
  AffineWeil.pointFunctor R S (SpecialLinear.groupScheme n (CommRingCat.of S))

/-- The ambient affine points in tensor matrix coordinates. -/
def ambientMatrixEquiv (T : CommAlgCat.{u} (CommRingCat.of R)) :
    (ambientFunctor R S n).obj T ≃* Matrix.SpecialLinearGroup n (S ⊗[R] T) :=
  SpecialLinear.affinePointsEquiv n (CommRingCat.of S) ((AffineWeil.tensorFunctor R S).obj T)

theorem ambientMatrixEquiv_naturality {T T' : CommAlgCat.{u} (CommRingCat.of R)}
    (f : T ⟶ T') (x : (ambientFunctor R S n).obj T) :
    ambientMatrixEquiv T' ((ambientFunctor R S n).map f x) =
      Matrix.SpecialLinearGroup.map (tensorMap f) (ambientMatrixEquiv T x) :=
  Corepresented.affinePointsEquiv_naturality (SpecialLinear.functor n (CommRingCat.of S))
    (SpecialLinear.corepresentableBy n (CommRingCat.of S)) ((AffineWeil.tensorFunctor R S).map f) x

private def twistAt (T : CommAlgCat.{u} (CommRingCat.of R)) :
    (ambientFunctor R S n).obj T →* (ambientFunctor R S n).obj T :=
  (ambientMatrixEquiv T).symm.toMonoidHom.comp
    ((gramTwist (tensorForm hc H T)).comp (ambientMatrixEquiv T).toMonoidHom)

private theorem ambientMatrixEquiv_twistAt (T : CommAlgCat.{u} (CommRingCat.of R))
    (x : (ambientFunctor R S n).obj T) :
    ambientMatrixEquiv T (twistAt hc H T x) =
      gramTwist (tensorForm hc H T) (ambientMatrixEquiv T x) :=
  (ambientMatrixEquiv T).apply_symm_apply _

/-- The Gram twist acts naturally on the Weil-restricted special linear functor. -/
def twist : ambientFunctor R S n ⟶ ambientFunctor R S n where
  app T := GrpCat.ofHom
    (X := (ambientFunctor R S n).obj T) (Y := (ambientFunctor R S n).obj T) (twistAt hc H T)
  naturality T T' f := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply (ambientMatrixEquiv T').injective
    change ambientMatrixEquiv T' (twistAt hc H T' ((ambientFunctor R S n).map f x)) =
      ambientMatrixEquiv T' ((ambientFunctor R S n).map f (twistAt hc H T x))
    rw [ambientMatrixEquiv_twistAt, ambientMatrixEquiv_naturality, ambientMatrixEquiv_naturality,
      ambientMatrixEquiv_twistAt, gramTwist_map (tensorMap f) (tensorMap_bar hc f), tensorForm_map]

theorem ambientMatrixEquiv_twist (T : CommAlgCat.{u} (CommRingCat.of R))
    (x : (ambientFunctor R S n).obj T) :
    ambientMatrixEquiv T ((twist hc H).app T x) =
      gramTwist (tensorForm hc H T) (ambientMatrixEquiv T x) :=
  ambientMatrixEquiv_twistAt hc H T x

theorem twist_involutive (T : CommAlgCat.{u} (CommRingCat.of R)) :
    Function.Involutive ((twist hc H).app T) := by
  intro x
  apply (ambientMatrixEquiv T).injective
  rw [ambientMatrixEquiv_twist, ambientMatrixEquiv_twist, gramTwist_involutive]

private theorem mem_fixed_iff (T : CommAlgCat.{u} (CommRingCat.of R))
    (x : (ambientFunctor R S n).obj T) :
    x ∈ Corepresented.endomorphismFixedSubgroup (twist hc H) T ↔
      Preserves (tensorForm hc H T) (ambientMatrixEquiv T x : Matrix n n (S ⊗[R] T)) := by
  change (twist hc H).app T x = x ↔ _
  rw [← (ambientMatrixEquiv T).injective.eq_iff, ambientMatrixEquiv_twist]
  exact gramTwist_eq_self_iff _ _

private def fixedPointsEquiv (T : CommAlgCat.{u} (CommRingCat.of R)) :
    Corepresented.endomorphismFixedSubgroup (twist hc H) T ≃*
      specialUnitarySubgroup (tensorForm hc H T) where
  toFun x := ⟨Matrix.SpecialLinearGroup.toGL (ambientMatrixEquiv T x.1),
    (mem_specialUnitarySubgroup _ _).mpr
      ⟨(mem_fixed_iff hc H T x.1).mp x.2, Matrix.SpecialLinearGroup.coeToGL_det _⟩⟩
  invFun g :=
    let y := Matrix.SpecialLinearGroup.toGLKerEquiv.symm
      ⟨g.1, ((mem_specialUnitarySubgroup _ _).mp g.2).2⟩
    ⟨(ambientMatrixEquiv T).symm y, (mem_fixed_iff hc H T _).mpr (by
      rw [MulEquiv.apply_symm_apply]
      exact ((mem_specialUnitarySubgroup _ _).mp g.2).1)⟩
  left_inv x := Subtype.ext ((ambientMatrixEquiv T).symm_apply_apply x.1)
  right_inv g := by
    apply Subtype.ext
    apply Units.ext
    exact congrArg Subtype.val ((ambientMatrixEquiv T).apply_symm_apply _)
  map_mul' x y := by
    apply Subtype.ext
    change Matrix.SpecialLinearGroup.toGL (ambientMatrixEquiv T (x.1 * y.1)) =
      Matrix.SpecialLinearGroup.toGL (ambientMatrixEquiv T x.1) *
        Matrix.SpecialLinearGroup.toGL (ambientMatrixEquiv T y.1)
    rw [map_mul, map_mul]

variable [Module.Finite R S] [Module.Projective R S]

local instance : IsAffine (SpecialLinear.groupScheme n (CommRingCat.of S)).X.left :=
  SpecialLinear.isAffine_groupScheme n _

local instance : LocallyOfFiniteType (SpecialLinear.groupScheme n (CommRingCat.of S)).X.hom :=
  SpecialLinear.locallyOfFiniteType_groupScheme n _

private abbrev fixedCut :=
  Corepresented.isCutOutBy_endomorphismFixedSubgroup
    (AffineWeil.corepresentableBy R S (SpecialLinear.groupScheme n (CommRingCat.of S))) (twist hc H)

/-- The affine group scheme representing the determinant-one isometries of the form. -/
abbrev groupScheme : GroupScheme (Spec (CommRingCat.of R)) :=
  Corepresented.cutGroupScheme (fixedCut hc H)

/-- The affine scheme points are the determinant-one isometries over the tensor test ring. -/
def affinePointsEquiv (T : CommAlgCat.{u} (CommRingCat.of R)) :
    (groupScheme hc H).affinePoints T ≃* specialUnitarySubgroup (tensorForm hc H T) :=
  (Corepresented.affinePointsEquiv (Corepresented.cutFunctor (fixedCut hc H))
    (Corepresented.cutCorepresentableBy (fixedCut hc H)) T).trans (fixedPointsEquiv hc H T)

/-- Coefficient change on affine points is entrywise tensor coefficient change. -/
theorem affinePointsEquiv_naturality {T T' : CommAlgCat.{u} (CommRingCat.of R)}
    (f : T ⟶ T') (x : (groupScheme hc H).affinePoints T) :
    ((affinePointsEquiv hc H T' ((groupScheme hc H).affinePointMap f x)).1 :
      Matrix n n (S ⊗[R] T')) =
    ((affinePointsEquiv hc H T x).1 : Matrix n n (S ⊗[R] T)).map (tensorMap f) := by
  let e := Corepresented.cutCorepresentableBy (fixedCut hc H)
  let p := Corepresented.affinePointsEquiv (Corepresented.cutFunctor (fixedCut hc H)) e T x
  change (ambientMatrixEquiv T'
      (Corepresented.affinePointsEquiv (Corepresented.cutFunctor (fixedCut hc H)) e T'
        ((algSpec (CommRingCat.of R)).map f.op ≫ x)).1 : Matrix n n (S ⊗[R] T')) =
    (ambientMatrixEquiv T p.1 : Matrix n n (S ⊗[R] T)).map (tensorMap f)
  rw [Corepresented.affinePointsEquiv_naturality]
  change (ambientMatrixEquiv T' ((ambientFunctor R S n).map f p.1) : Matrix n n (S ⊗[R] T')) = _
  rw [ambientMatrixEquiv_naturality]
  rfl

/-- The Hermitian matrix model is smooth over a noetherian base in which two is invertible. -/
theorem smooth_groupScheme [IsNoetherianRing R] [Nonempty n] (h₂ : IsUnit (2 : R)) :
    Smooth (groupScheme hc H).X.hom := by
  let G := SpecialLinear.groupScheme n (CommRingCat.of S)
  let : Smooth G.X.hom := SpecialLinear.smooth_groupScheme n (Classical.arbitrary n) _
  let : Algebra.Smooth R (AffineWeil.coordinateAlgebra R S G) :=
    AffineWeil.coordinateAlgebra_smooth R S G
  exact Corepresented.smooth_endomorphismFixedGroupScheme
    (AffineWeil.corepresentableBy R S G) (twist hc H) h₂ (twist_involutive hc H)

end RingModel

end Langlands.GroupScheme.HermitianMatrix
