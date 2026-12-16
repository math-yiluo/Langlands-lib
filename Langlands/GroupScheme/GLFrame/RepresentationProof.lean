import Langlands.GroupScheme.GLFrame.Representation
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # An affine smooth presentation for frames of finite projective modules -/

noncomputable section
universe u
open CategoryTheory
open scoped TensorProduct

namespace Langlands.GroupScheme.GLFrame
namespace Presentation

variable {n r : ℕ} {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- A factorization of the projector through the standard free module of rank `r`. -/
structure Pair (E : Matrix (Fin n) (Fin n) S) (r : ℕ) where
  X : Matrix (Fin n) (Fin r) S
  Y : Matrix (Fin r) (Fin n) S
  xy : X * Y = E
  yx : Y * X = 1

namespace Pair
variable {E : Matrix (Fin n) (Fin n) S}

lemma ex (a : Pair E r) : E * a.X = a.X := by
  calc
    _ = a.X * a.Y * a.X := by rw [a.xy]
    _ = _ := by rw [Matrix.mul_assoc, a.yx, Matrix.mul_one]

lemma ye (a : Pair E r) : a.Y * E = a.Y := by
  calc
    _ = a.Y * (a.X * a.Y) := by rw [a.xy]
    _ = _ := by rw [← Matrix.mul_assoc, a.yx, Matrix.one_mul]

/-- The second matrix determines both factors of the fixed projector. -/
theorem extY {a b : Pair E r} (h : a.Y = b.Y) : a = b := by
  have hX : a.X = b.X := by
    calc
      _ = a.X * (b.Y * b.X) := by rw [b.yx, Matrix.mul_one]
      _ = b.X := by rw [← Matrix.mul_assoc, ← h, a.xy, b.ex]
  cases a
  cases b
  congr

private theorem correction {A : Type*} [Ring A] (e z : A) (he : e * e = e)
    (hl : e * z = z) (hr : z * e = z) (hz : (e - z) * (e - z) = 0) :
    z + z - z * z = e := by
  rw [sub_mul, mul_sub, mul_sub, he, hl, hr] at hz
  rw [sub_eq_zero] at hz
  calc
    _ = z + (z - z * z) := by abel
    _ = _ := by rw [← hz]; abel

private theorem square {B : Type u} [CommRing B] (I : Ideal B) (hI : I ^ 2 = ⊥)
    (D : Matrix (Fin n) (Fin n) B) (hD : D.map (Ideal.Quotient.mk I) = 0) : D * D = 0 := by
  have h (i j) : D i j ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (congrFun hD i) j)
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hm := Ideal.mul_mem_mul (h i k) (h k j)
  rwa [← pow_two, hI, Ideal.mem_bot] at hm

private theorem liftMatrix (I : Ideal S) (M : Matrix (Fin n) (Fin r) (S ⧸ I)) :
    ∃ N : Matrix (Fin n) (Fin r) S, N.map (Ideal.Quotient.mk I) = M := by
  choose N hN using fun i j ↦ Ideal.Quotient.mk_surjective (M i j)
  exact ⟨Matrix.of N, Matrix.ext hN⟩

/-- Project arbitrary lifts into the summand, then correct the first matrix to first order. -/
theorem lift (hE : E * E = E) (I : Ideal S) (hI : I ^ 2 = ⊥)
    (a : Pair (E.map (Ideal.Quotient.mk I)) r) :
    ∃ b : Pair E r, b.Y.map (Ideal.Quotient.mk I) = a.Y := by
  obtain ⟨X, hX⟩ := liftMatrix I a.X
  obtain ⟨Y, hY⟩ := liftMatrix I a.Y
  let U := E * X
  let V := Y * E
  have hU : U.map (Ideal.Quotient.mk I) = a.X := by
    unfold U
    rw [Matrix.map_mul, hX, a.ex]
  have hV : V.map (Ideal.Quotient.mk I) = a.Y := by
    unfold V
    rw [Matrix.map_mul, hY, a.ye]
  have hL : E * U = U := by unfold U; rw [← Matrix.mul_assoc, hE]
  have hR : V * E = V := by unfold V; rw [Matrix.mul_assoc, hE]
  refine ⟨⟨U + U - U * V * U, V, ?_, ?_⟩, hV⟩
  · rw [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc (U * V)]
    apply correction _ _ hE (by rw [← Matrix.mul_assoc, hL]) (by rw [Matrix.mul_assoc, hR])
    apply square I hI
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, hU, hV, a.xy, sub_self]
  · rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_assoc U, ← Matrix.mul_assoc V U]
    apply correction _ _ (one_mul _) (one_mul _) (mul_one _)
    apply square I hI
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, hU, hV, a.yx]
    simp

end Pair

section Equations
open MvPolynomial

abbrev Variables (n r : ℕ) := (Fin n × Fin r) ⊕ (Fin r × Fin n)
abbrev Poly (R : Type u) [CommRing R] (n r : ℕ) := MvPolynomial (Variables n r) R

def first (R : Type u) [CommRing R] (n r : ℕ) : Matrix (Fin n) (Fin r) (Poly R n r) :=
  Matrix.of fun i j ↦ X (.inl (i, j))

def second (R : Type u) [CommRing R] (n r : ℕ) : Matrix (Fin r) (Fin n) (Poly R n r) :=
  Matrix.of fun i j ↦ X (.inr (i, j))

variable (E : Matrix (Fin n) (Fin n) R) (r : ℕ)

def entries {k : ℕ} (D : Matrix (Fin k) (Fin k) (Poly R n r)) :=
  Set.range (fun ij : Fin k × Fin k ↦ D ij.1 ij.2)

/-- Entries of both inverse equations. -/
def relations : Ideal (Poly R n r) :=
  Ideal.span (entries r (first R n r * second R n r - E.map (algebraMap R (Poly R n r))) ∪
    entries r (second R n r * first R n r - 1))

/-- The coordinate algebra of the matrix factorizations. -/
abbrev Coord := Poly R n r ⧸ relations E r

theorem fp : Algebra.FinitePresentation R (Coord E r) := by
  apply Algebra.FinitePresentation.quotient
  exact Submodule.fg_span ((Set.finite_range _).union (Set.finite_range _))

variable [Algebra R S]

private lemma vanish {k : ℕ} (f : Poly R n r →ₐ[R] S)
    (A B : Matrix (Fin k) (Fin k) (Poly R n r)) :
    entries r (A - B) ⊆ RingHom.ker f ↔ A.map f = B.map f := by
  rw [entries, Set.range_subset_iff, Prod.forall, ← Matrix.ext_iff]
  change (∀ i j, f (A i j - B i j) = 0) ↔ ∀ i j, f (A i j) = f (B i j)
  simp only [map_sub, sub_eq_zero]

private lemma solution (f : Poly R n r →ₐ[R] S) :
    relations E r ≤ RingHom.ker f ↔
      (first R n r).map f * (second R n r).map f = E.map (algebraMap R S) ∧
      (second R n r).map f * (first R n r).map f = 1 := by
  have h : (E.map (algebraMap R (Poly R n r))).map f = E.map (algebraMap R S) := by
    ext i j
    exact f.commutes _
  rw [relations, Ideal.span_le, Set.union_subset_iff, vanish, vanish, Matrix.map_mul,
    Matrix.map_mul, h, Matrix.map_one _ (map_zero f) (map_one f)]

abbrev quotientMap : Poly R n r →ₐ[R] Coord E r := Ideal.Quotient.mkₐ R (relations E r)

def evaluate (f : Coord E r →ₐ[R] S) : Pair (E.map (algebraMap R S)) r :=
  let h := (solution E r (f.comp (quotientMap E r))).mp (by
    intro p hp
    change f (Ideal.Quotient.mk _ p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero])
  ⟨_, _, h.1, h.2⟩

theorem eval_bijective : Function.Bijective (evaluate E r (S := S)) := by
  constructor
  · intro f g h
    apply Ideal.Quotient.algHom_ext R
    apply MvPolynomial.algHom_ext
    rintro (⟨i, j⟩ | ⟨i, j⟩)
    · exact congrArg (fun a ↦ a.X i j) h
    · exact congrArg (fun a ↦ a.Y i j) h
  · intro a
    let x : Variables n r → S := Sum.elim (Function.uncurry a.X) (Function.uncurry a.Y)
    let f : Poly R n r →ₐ[R] S := aeval x
    have hx : (first R n r).map f = a.X := by
      ext i j
      exact aeval_X x (.inl (i, j))
    have hy : (second R n r).map f = a.Y := by
      ext i j
      exact aeval_X x (.inr (i, j))
    have hf : relations E r ≤ RingHom.ker f := by
      rw [solution, hx, hy]
      exact ⟨a.xy, a.yx⟩
    refine ⟨Ideal.Quotient.liftₐ _ f (fun p hp ↦ hf hp), Pair.extY ?_⟩
    exact hy

def points : (Coord E r →ₐ[R] S) ≃ Pair (E.map (algebraMap R S)) r :=
  Equiv.ofBijective _ (eval_bijective E r)

theorem points_comp [Algebra R T] (g : S →ₐ[R] T) (f : Coord E r →ₐ[R] S) :
    (points E r (g.comp f)).Y = (points E r f).Y.map g := rfl

end Equations

/-- The imposed equations have the infinitesimal lifting property when `E` is idempotent. -/
theorem smooth (E : Matrix (Fin n) (Fin n) R) (r : ℕ) (hE : E * E = E) :
    Algebra.Smooth R (Coord E r) where
  finitePresentation := fp E r
  formallySmooth := by
    apply Algebra.FormallySmooth.of_comp_surjective
    intro B _ _ I hI f
    have he : E.map (algebraMap R B) * E.map (algebraMap R B) = E.map (algebraMap R B) := by
      rw [← Matrix.map_mul, hE]
    obtain ⟨b, hb⟩ := Pair.lift he I hI (points E r f)
    obtain ⟨g, hg⟩ := (points E r).surjective b
    refine ⟨g, (points E r).injective (Pair.extY ?_)⟩
    rw [points_comp, hg]
    exact hb

/-- A module exhibited as a direct summand of a finite free module. -/
structure Splitting (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ) where
  i : M →ₗ[R] (Fin n → R)
  p : (Fin n → R) →ₗ[R] M
  pi : p.comp i = LinearMap.id

namespace Splitting
variable {M : Type u} [AddCommGroup M] [Module R M] (s : Splitting R M n)

lemma exists_splitting (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] : ∃ n, Nonempty (Splitting R M n) := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R M
  obtain ⟨i, hi⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top_of_surjective p hp)
  exact ⟨n, ⟨i, p, hi⟩⟩

@[simp] lemma pi_apply (m : M) : s.p (s.i m) = m := LinearMap.congr_fun s.pi m

def projector := LinearMap.toMatrix' (s.i.comp s.p)

lemma idempotent : s.projector * s.projector = s.projector := by
  unfold projector
  rw [← LinearMap.toMatrix'_comp]
  congr 1
  ext v
  simp

lemma proj_apply {E : Matrix (Fin n) (Fin n) R} (h : s.projector = E) (v : Fin n → R) :
    E.toLin' v = s.i (s.p v) := by rw [← h, projector, Matrix.toLin'_toMatrix']; rfl

variable {E : Matrix (Fin n) (Fin n) R} (h : s.projector = E)

def ofFrame (x : (Fin r → R) ≃ₗ[R] M) : Pair E r where
  X := LinearMap.toMatrix' (s.i.comp x.toLinearMap)
  Y := LinearMap.toMatrix' (x.symm.toLinearMap.comp s.p)
  xy := by
    rw [← LinearMap.toMatrix'_comp, ← h, projector]
    congr 1
    ext v
    simp
  yx := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    ext v
    simp

def toFrame (a : Pair E r) : (Fin r → R) ≃ₗ[R] M :=
  LinearEquiv.ofLinearMap (s.p.comp a.X.toLin') (a.Y.toLin'.comp s.i)
    (by
      ext m
      change s.p (a.X.toLin' (a.Y.toLin' (s.i m))) = m
      rw [← Matrix.toLin'_mul_apply, a.xy, s.proj_apply h, s.pi_apply, s.pi_apply])
    (by
      apply LinearMap.ext
      intro v
      change a.Y.toLin' (s.i (s.p (a.X.toLin' v))) = v
      rw [← s.proj_apply h, ← Matrix.toLin'_mul_apply E, a.ex, ← Matrix.toLin'_mul_apply,
        a.yx, Matrix.toLin'_one, LinearMap.id_apply])

def equiv (r : ℕ) : ((Fin r → R) ≃ₗ[R] M) ≃ Pair E r where
  toFun := s.ofFrame h
  invFun := s.toFrame h
  left_inv x := by
    apply LinearEquiv.ext
    intro v
    change s.p ((LinearMap.toMatrix' (s.i.comp x.toLinearMap)).toLin' v) = x v
    rw [Matrix.toLin'_toMatrix', LinearMap.comp_apply, s.pi_apply]
    rfl
  right_inv a := by
    apply Pair.extY
    apply Matrix.toLin'.injective
    change Matrix.toLin' (LinearMap.toMatrix' ((a.Y.toLin'.comp s.i).comp s.p)) = _
    rw [Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro v
    change a.Y.toLin' (s.i (s.p v)) = _
    rw [← s.proj_apply h, ← Matrix.toLin'_mul_apply, a.ye]

variable (S : Type u) [CommRing S] [Algebra R S]

/-- Extend the splitting, identifying the extended free module with `Sⁿ`. -/
def base : Splitting S (S ⊗[R] M) n where
  i := (TensorProduct.piScalarRight R S S (Fin n)).toLinearMap.comp (s.i.baseChange S)
  p := (s.p.baseChange S).comp (TensorProduct.piScalarRight R S S (Fin n)).symm.toLinearMap
  pi := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, s.pi, LinearMap.baseChange_id]

lemma base_p (j : Fin n) :
    (s.base S).p (Pi.single j 1) = (1 : S) ⊗ₜ[R] s.p (Pi.single j 1) := by
  change (s.p.baseChange S) ((TensorProduct.piScalarRight R S S (Fin n)).symm _) = _
  rw [TensorProduct.piScalarRight_symm_single, LinearMap.baseChange_tmul]

lemma base_projector : (s.base S).projector = s.projector.map (algebraMap R S) := by
  ext i j
  rw [projector, LinearMap.toMatrix'_apply, LinearMap.comp_apply, s.base_p]
  change TensorProduct.piScalarRight R S S (Fin n)
    (s.i.baseChange S ((1 : S) ⊗ₜ[R] _)) i = algebraMap R S (s.i (s.p (Pi.single j 1)) i)
  rw [LinearMap.baseChange_tmul, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul]
  simp [Algebra.smul_def]

end Splitting

section ChangeOfTest
variable {R S T : CommRingCat.{u}} {r n : ℕ} {P : Projective R r}

/-- The image of a vector in the extended module. -/
def extendedVector (P : Projective R r) (f : R ⟶ S) (m : P.M) : ((extend f r).obj P).M :=
  letI := f.hom.toAlgebra
  (1 : S) ⊗ₜ[R] m

lemma restrict_inverse_vector {f : R ⟶ S} (g : S ⟶ T) (x : Frame P f) (m : P.M) (i : Fin r) :
    (restrict g x).symm (extendedVector P (f ≫ g) m) i =
      g.hom (x.symm (extendedVector P f m) i) := by
  let := g.hom.toAlgebra
  have hc : (iso (comp P f g)).hom (extendedVector P (f ≫ g) m) =
      (1 : T) ⊗ₜ[S] extendedVector P f m :=
    ModuleCat.extendScalarsComp_hom_app_one_tmul f.hom g.hom P.M m
  change TensorProduct.piScalarRight S T T (Fin r)
    ((ModuleCat.extendScalars g.hom).map x.toModuleIso.inv
      ((iso (comp P f g)).hom (extendedVector P (f ≫ g) m))) i = _
  rw [hc]
  change TensorProduct.piScalarRight S T T (Fin r)
    ((1 : T) ⊗ₜ[S] (x.symm (extendedVector P f m))) i = _
  rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  simp only [Algebra.smul_def, mul_one]
  rfl

/-- The inverse frame records all coefficients needed for functoriality. -/
def framePair (s : Splitting R P.M n) (f : R ⟶ S) :
    Frame P f ≃ Pair (s.projector.map f.hom) r :=
  letI := f.hom.toAlgebra
  (s.base S).equiv (s.base_projector S) r

lemma framePair_Y (s : Splitting R P.M n) (f : R ⟶ S) (x : Frame P f) (i : Fin r) (j : Fin n) :
    (framePair s f x).Y i j = x.symm (extendedVector P f (s.p (Pi.single j 1))) i := by
  let := f.hom.toAlgebra
  change x.symm ((s.base S).p (Pi.single j 1)) i = _
  rw [s.base_p]
  rfl

private lemma transport_inverse_vector {f : R ⟶ S} (g : S ⟶ T) {k : R ⟶ T} (h : f ≫ g = k)
    (x : Frame P f) (m : P.M) (i : Fin r) :
    (h ▸ restrict g x : Frame P k).symm (extendedVector P k m) i =
      g.hom (x.symm (extendedVector P f m) i) := by
  subst k
  exact restrict_inverse_vector g x m i

lemma framePair_restrict (s : Splitting R P.M n) {A B : CommAlgCat.{u} R}
    (g : A ⟶ B) (x : Frame P (test A)) :
    (framePair s (test B) (restrictAlg g x)).Y = (framePair s (test A) x).Y.map g.hom := by
  ext i j
  rw [Matrix.map_apply, framePair_Y, framePair_Y]
  exact transport_inverse_vector (CommRingCat.ofHom g.hom.toRingHom) (test_comp g) x _ i

end ChangeOfTest

variable {R : CommRingCat.{u}} {n r : ℕ} {P : Projective R r} (s : Splitting R P.M n)

abbrev algebra := CommAlgCat.of R (Coord s.projector r)

private def homEquiv (A B : CommAlgCat.{u} R) : (A ⟶ B) ≃ (A →ₐ[R] B) where
  toFun x := x.hom
  invFun x := CommAlgCat.ofHom x
  left_inv _ := rfl
  right_inv _ := rfl

/-- The representing bijection for the chosen summand presentation. -/
def point (A : CommAlgCat.{u} R) : (algebra s ⟶ A) ≃ Frame P (test A) :=
  (homEquiv (algebra s) A).trans ((points s.projector r).trans (framePair s (test A)).symm)

lemma point_pair {A : CommAlgCat.{u} R} (x : algebra s ⟶ A) :
    framePair s (test A) (point s A x) = points s.projector r x.hom :=
  (framePair s (test A)).apply_symm_apply _

lemma natural {A B : CommAlgCat.{u} R} (g : A ⟶ B) (x : algebra s ⟶ A) :
    point s B (x ≫ g) = restrictAlg g (point s A x) := by
  apply (framePair s (test B)).injective
  apply Pair.extY
  rw [framePair_restrict, point_pair, point_pair, CommAlgCat.hom_comp, points_comp]

/-- A point above each prime, obtained by choosing a basis of the fibre. -/
lemma residue_point (p : PrimeSpectrum R) :
    Nonempty (Coord s.projector r →ₐ[R] p.asIdeal.ResidueField) := by
  let K := p.asIdeal.ResidueField
  have hr : Module.finrank K (Fin r → K) = Module.finrank K (K ⊗[R] P.M) := by
    rw [Module.finrank_pi, Fintype.card_fin]
    exact (P.rank p).symm.trans (Module.rankAtStalk_eq (M := P.M) p)
  let x := LinearEquiv.ofFinrankEq _ _ hr
  let a := (s.base K).equiv (s.base_projector K) r x
  exact ⟨(points s.projector r).symm a⟩

lemma faithful : (algebraMap R (Coord s.projector r)).FaithfullyFlat := by
  rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective, RingHom.flat_algebraMap_iff]
  constructor
  · have := smooth s.projector r s.idempotent
    infer_instance
  · intro p
    obtain ⟨x⟩ := residue_point s p
    refine ⟨⟨RingHom.ker x.toRingHom, RingHom.ker_isPrime _⟩, PrimeSpectrum.ext ?_⟩
    change Ideal.comap (algebraMap R (Coord s.projector r)) (RingHom.ker x.toRingHom) = p.asIdeal
    have hx : x.toRingHom.comp (algebraMap R (Coord s.projector r)) =
        algebraMap R p.asIdeal.ResidueField := x.comp_algebraMap
    rw [RingHom.comap_ker, hx, Ideal.ker_algebraMap_residueField]

def coordinates : Coordinates P where
  A := algebra s
  flat := faithful s
  fp := RingHom.finitePresentation_algebraMap.mpr (fp s.projector r)
  point := point s
  natural := natural s

end Presentation

open Presentation

/-- Frames of a constant rank finite projective have affine fppf coordinates. -/
theorem representation : RepresentationStatement.{u} := by
  intro R r P
  obtain ⟨n, ⟨s⟩⟩ := Splitting.exists_splitting R P.M
  exact ⟨coordinates s⟩

end Langlands.GroupScheme.GLFrame
