import Langlands.GroupScheme.Dynamic.UnipotentPrimitiveCoordinate
import Langlands.GroupScheme.CorepresentedComultiplication

/-! # Triangularity of the group law in graded coordinates of a dynamic unipotent group -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.GroupScheme.Corepresented

section IdealProduct

variable {R : CommRingCat.{u}} {F : CommAlgCat.{u} R ⥤ GrpCat.{u}} {B : CommAlgCat.{u} R}
  (e : (F ⋙ forget GrpCat).CorepresentableBy B)

/-- If `z` reduces to the identity modulo `I`, `v` reduces to the identity modulo `J`, and
`I * J = 0`, then the coordinates of `z * v` are the sums of those of `z` and `v`, corrected
by the coordinates of the identity. -/
theorem coord_mul_eq_of_mul_eq_bot {D : CommAlgCat.{u} R} {I J : Ideal D} (hIJ : I * J = ⊥)
    {z v : F.obj D} (hz : ∀ f, coord e z f - coord e 1 f ∈ I)
    (hv : ∀ f, coord e v f - coord e 1 f ∈ J) (f : B) :
    coord e (z * v) f = coord e z f + coord e v f - coord e 1 f := by
  have key : ∀ x y : F.obj D, coord e (x * y) f =
      Algebra.TensorProduct.productMap (coord e x) (coord e y) ((LinearEmbedding.comul e).hom f) := by
    intro x y
    change (e.homEquiv.symm (x * y)).hom f = _
    rw [homEquiv_symm_mul]
    rfl
  have h0 : ∀ t : B ⊗[R] B,
      Algebra.TensorProduct.productMap (coord e z) (coord e v) t -
        Algebra.TensorProduct.productMap (coord e z) (coord e 1) t -
        Algebra.TensorProduct.productMap (coord e 1) (coord e v) t +
        Algebra.TensorProduct.productMap (coord e 1) (coord e 1) t = 0 := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [Algebra.TensorProduct.productMap_apply_tmul]
      have hmem : (coord e z a - coord e 1 a) * (coord e v b - coord e 1 b) ∈ I * J :=
        Ideal.mul_mem_mul (hz a) (hv b)
      rw [hIJ, Ideal.mem_bot] at hmem
      linear_combination hmem
    | add s t hs ht =>
      simp only [map_add]
      linear_combination hs + ht
  have h1 := key z v
  have h2 := key z 1
  have h3 := key 1 v
  have h4 := key 1 1
  rw [mul_one] at h2
  rw [one_mul] at h3 h4
  have h5 := h0 ((LinearEmbedding.comul e).hom f)
  linear_combination h1 - h2 - h3 + h4 + h5

include e in
/-- The points of a corepresented functor map injectively along an injective algebra map. -/
theorem map_injective_of_injective_hom {A A' : CommAlgCat.{u} R} (g : A ⟶ A')
    (hg : Function.Injective g.hom) :
    Function.Injective fun x : F.obj A => F.map g x := by
  intro x x' h
  apply coord_injective e
  apply AlgHom.ext
  intro f
  apply hg
  have h' := congrArg (fun p => coord e p f) h
  simp only [coord_map, AlgHom.comp_apply] at h'
  exact h'

end IdealProduct

section Shear

variable {G : Type*} [Group G] {M : Type*} [AddCommGroup M] {n : ℕ} (d : Fin n → ℕ)

/-- Let `c` be coordinates on a group, with positive degrees `d`, such that right multiplication
by an element whose coordinates of degree at most `r` vanish adds coordinates in every degree at
most `r + 1`. If `a` and `b` have equal coordinates in degrees at most `i`, then in every degree
at most `i + 1` the coordinates of `g * b` are those of `g * a` shifted by the difference of the
coordinates of `b` and `a`. -/
theorem coord_mul_eq_add_sub_of_add (c : G → Fin n → M) (hd : ∀ j, 0 < d j)
    (hadd : ∀ x v (r : ℕ), (∀ j, d j ≤ r → c v j = 0) → ∀ k, d k ≤ r + 1 →
      c (x * v) k = c x k + c v k)
    (g a b : G) (i : ℕ) (hab : ∀ j, d j ≤ i → c b j = c a j) (k : Fin n) (hk : d k ≤ i + 1) :
    c (g * b) k = c (g * a) k + (c b k - c a k) := by
  set v := a⁻¹ * b with hv
  have hb : b = a * v := by rw [hv, mul_inv_cancel_left]
  have hvan : ∀ s ≤ i, ∀ j, d j ≤ s → c v j = 0 := by
    intro s
    induction s with
    | zero =>
      intro _ j hj
      exact absurd hj (by have := hd j; omega)
    | succ s ih =>
      intro hs j hj
      have h1 := hadd a v s (ih (by omega)) j hj
      rw [← hb, hab j (by omega)] at h1
      exact left_eq_add.mp h1
  have h1 := hadd a v i (hvan i le_rfl) k hk
  have h2 := hadd (g * a) v i (hvan i le_rfl) k hk
  rw [← hb] at h1
  rw [mul_assoc, ← hb] at h2
  rw [h2, h1]
  abel

/-- The coordinate form of `coord_mul_eq_add_sub_of_add`, for coordinates given by the inverse
of an equivalence `E` from the coordinate space: left translations are triangular, with identity
diagonal part, for the filtration by vanishing of the coordinates of low degree. -/
theorem symm_mul_apply_add (E : (Fin n → M) ≃ G) (hd : ∀ j, 0 < d j)
    (hadd : ∀ x v (r : ℕ), (∀ j, d j ≤ r → E.symm v j = 0) → ∀ k, d k ≤ r + 1 →
      E.symm (x * v) k = E.symm x k + E.symm v k)
    (g : G) (y w : Fin n → M) (i : ℕ) (hw : ∀ j, d j ≤ i → w j = 0) (k : Fin n)
    (hk : d k ≤ i + 1) :
    E.symm (g * E (y + w)) k = E.symm (g * E y) k + w k := by
  have h := coord_mul_eq_add_sub_of_add d E.symm hd hadd g (E y) (E (y + w)) i
    (fun j hj => by simp [hw j hj]) k hk
  simpa using h

end Shear

namespace UnipotentPrimitive

variable {R : CommRingCat.{u}} {F : CommAlgCat.{u} R ⥤ GrpCat.{u}}
  {B : CommAlgCat.{u} R} {e : (F ⋙ forget GrpCat).CorepresentableBy B}
  (χ : (Gm (Spec R)).toGrp ⟶ groupScheme F e)

/-- A homogeneous element of nonzero degree vanishes at the identity point. -/
theorem coord_one_eq_zero_of_homog {d : ℤ} (hd : d ≠ 0) {x : quotientAlgebra (unipotentIdeal χ)}
    (hx : x ∈ CommutativeAlgebra.GradedLine.homog (isGrading_unipCoaction χ) d)
    {A : CommAlgCat.{u} R} :
    coord (unipotentCorepresentation χ) (1 : (unipotentFunctor χ).obj A) x = 0 := by
  have h := congrArg (fun p => coord (unipotentCorepresentation χ) p x)
    (map_one (orbitHom (A := A) χ))
  simp only at h
  change coord (unipotentCorepresentation χ) (orbitFun χ 1) x = _ at h
  rw [coord_orbitFun, (CommutativeAlgebra.GradedLine.mem_homog _).1 hx,
    AddMonoidAlgebra.mapRingHom_single] at h
  have h1 : (1 : (unipotentFunctor χ).obj (CommAlgCat.of R (LaurentPolynomial A))) =
      (unipotentFunctor χ).map (CommAlgCat.ofHom (constHom (R := R) (A := A))) 1 :=
    (map_one _).symm
  rw [h1, coord_map] at h
  have h2 := congrArg (fun p : LaurentPolynomial A => p.coeff d) h
  simp only [AlgHom.comp_apply, CommAlgCat.hom_ofHom, constHom, AlgHom.restrictScalars_apply,
    Algebra.ofId_apply, LaurentPolynomial.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply] at h2
  rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hd] at h2
  exact h2

section GroupOrbit

open AffineLine

variable {A : CommAlgCat.{u} R}

/-- The coaction of the cocharacter followed by evaluation of its coefficients at a point of
the ambient group. -/
def gOrbitAlgHom (x : F.obj A) : B →ₐ[R] LaurentPolynomial A where
  __ := (AddMonoidAlgebra.mapRingHom ℤ (coord e x).toRingHom).comp (coaction χ).hom
  commutes' r := by
    change AddMonoidAlgebra.mapRingHom ℤ (coord e x).toRingHom
      ((coaction χ).hom (algebraMap R B r)) = _
    rw [coaction_algebraMap, ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.mapRingHom_single]
    change AddMonoidAlgebra.single 0 (coord e x (algebraMap R B r)) = _
    rw [AlgHom.commutes]
    rfl

/-- The Laurent orbit of a point of the ambient group under conjugation by the cocharacter. -/
def gOrbit (x : F.obj A) : F.obj (CommAlgCat.of R (LaurentPolynomial A)) :=
  ofCoord e (gOrbitAlgHom χ x)

theorem coord_gOrbit (x : F.obj A) (b : B) :
    coord e (gOrbit χ x) b =
      AddMonoidAlgebra.mapRingHom ℤ (coord e x).toRingHom ((coaction χ).hom b) := by
  rw [gOrbit, coord_ofCoord]
  rfl

theorem affinePoint_gOrbit (x : F.obj A) :
    affinePoint e (gOrbit χ x) =
      (unitPoint (Spec.map (CommRingCat.ofHom (algebraMap R (LaurentPolynomial A))))
          (unitT A) ≫ χ.hom.hom) *
        (RingCoordinates.specMapOver (constHom (R := R) (A := A)) ≫ affinePoint e x) *
      (unitPoint (Spec.map (CommRingCat.ofHom (algebraMap R (LaurentPolynomial A))))
          (unitT A) ≫ χ.hom.hom)⁻¹ := by
  have hconst :
      pointRing (RingCoordinates.specMapOver (constHom (R := R) (A := A)) ≫
        affinePoint e x) =
      CommRingCat.ofHom (LaurentPolynomial.C.comp (coord e x).toRingHom) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    change RingCoordinates.algHom
      (RingCoordinates.specMapOver (constHom (R := R) (A := A)) ≫ affinePoint e x) b = _
    rw [RingCoordinates.algHom_comp, algHom_affinePoint]
    rfl
  apply hom_ext_of_pointRing
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro b
  rw [pointRing_conj, hconst, pointRing_affinePoint, coord_gOrbit]
  change AddMonoidAlgebra.mapRingHom ℤ (coord e x).toRingHom ((coaction χ).hom b) =
    LaurentPolynomial.eval₂ (RingHom.id _) (unitT A)
      (AddMonoidAlgebra.mapRingHom ℤ (LaurentPolynomial.C.comp (coord e x).toRingHom)
        ((coaction χ).hom b))
  rw [eval₂_T_mapRingHom]

set_option maxHeartbeats 800000 in
/-- The Laurent orbit of points of the ambient group is multiplicative. -/
def gOrbitHom : F.obj A →* F.obj (CommAlgCat.of R (LaurentPolynomial A)) where
  toFun := gOrbit χ
  map_one' := by
    apply (affinePointsEquiv F e (CommAlgCat.of R (LaurentPolynomial A))).symm.injective
    change affinePoint (A := CommAlgCat.of R (LaurentPolynomial A)) e (gOrbit χ (1 : F.obj A)) =
      affinePoint (A := CommAlgCat.of R (LaurentPolynomial A)) e (1 : F.obj _)
    rw [affinePoint_gOrbit, affinePoint_one, affinePoint_one]
    simp only [MonObj.comp_one, mul_one, mul_inv_cancel]
  map_mul' y y' := by
    apply (affinePointsEquiv F e (CommAlgCat.of R (LaurentPolynomial A))).symm.injective
    change affinePoint (A := CommAlgCat.of R (LaurentPolynomial A)) e (gOrbit χ (y * y')) =
      affinePoint (A := CommAlgCat.of R (LaurentPolynomial A)) e (gOrbit χ y * gOrbit χ y')
    rw [affinePoint_mul, affinePoint_gOrbit, affinePoint_gOrbit, affinePoint_gOrbit,
      affinePoint_mul, MonObj.comp_mul]
    group

theorem gOrbitHom_apply (x : F.obj A) : gOrbitHom χ x = gOrbit χ x := rfl

/-- The Laurent orbit of a point of the dynamic unipotent group is the Laurent orbit of the
underlying point of the ambient group. -/
theorem orbitFun_val (u : (unipotentFunctor χ).obj A) : (orbitFun χ u).val = gOrbit χ u.val := by
  apply coord_injective e
  refine AlgHom.ext fun b => ?_
  rw [coord_val, coord_orbitFun, coord_gOrbit, unipCoaction_mk]
  refine LaurentPolynomial.ext fun n => ?_
  rw [AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_mapRingHom,
    AddMonoidAlgebra.coeff_mapRingHom]
  rfl

/-- A point commuting with the cocharacter, in the coefficient form of
`mem_centralizer_iff`, has constant Laurent orbit. -/
theorem gOrbit_eq_of_centralizes (z : F.obj A)
    (hz : ∀ b, AddMonoidAlgebra.mapRingHom ℤ (coord e z).toRingHom ((coaction χ).hom b) =
      LaurentPolynomial.C (coord e z b)) :
    gOrbit χ z = F.map (CommAlgCat.ofHom (constHom (R := R) (A := A))) z := by
  apply coord_injective e
  ext b
  rw [coord_gOrbit, hz, coord_map]
  rfl

/-- Conjugation by a point commuting with the cocharacter is compatible with Laurent orbits of
points of the dynamic unipotent group. -/
theorem orbitFun_val_conj (z : F.obj A)
    (hz : ∀ b, AddMonoidAlgebra.mapRingHom ℤ (coord e z).toRingHom ((coaction χ).hom b) =
      LaurentPolynomial.C (coord e z b))
    (u m : (unipotentFunctor χ).obj A) (hm : m.val = z * u.val * z⁻¹) :
    (orbitFun χ m).val =
      F.map (CommAlgCat.ofHom (constHom (R := R) (A := A))) z * (orbitFun χ u).val *
        (F.map (CommAlgCat.ofHom (constHom (R := R) (A := A))) z)⁻¹ := by
  rw [orbitFun_val, orbitFun_val, hm, ← gOrbitHom_apply, map_mul, map_mul, map_inv,
    gOrbitHom_apply, gOrbit_eq_of_centralizes χ z hz, gOrbitHom_apply]

end GroupOrbit

section Triangular

variable {n : ℕ} {y : Fin n → quotientAlgebra (unipotentIdeal χ)}

/-- Two algebra maps out of the coordinate algebra agree once they agree on a family of
algebra generators. -/
theorem algHom_ext_of_aeval_surjective
    (hsurj : Function.Surjective
      (MvPolynomial.aeval y : MvPolynomial (Fin n) R →ₐ[R] quotientAlgebra (unipotentIdeal χ)))
    {S : Type u} [CommRing S] [Algebra R S]
    {f g : quotientAlgebra (unipotentIdeal χ) →ₐ[R] S} (h : ∀ j, f (y j) = g (y j)) :
    f = g := by
  have hc : f.comp (MvPolynomial.aeval y) = g.comp (MvPolynomial.aeval y) :=
    MvPolynomial.algHom_ext fun j => by simpa using h j
  ext b
  obtain ⟨q, rfl⟩ := hsurj b
  exact AlgHom.congr_fun hc q

variable (hbij : Function.Bijective
    (MvPolynomial.aeval y : MvPolynomial (Fin n) R →ₐ[R] quotientAlgebra (unipotentIdeal χ)))
  (d : Fin n → ℕ) {A : CommAlgCat.{u} R}

/-- The polynomial in one variable `X` whose values at the polynomial coordinates `y j` are
`y j (p) X ^ d j`; when `y j` is homogeneous of degree `d j`, it is the orbit of `p` under the
cocharacter, read in nonnegative degrees. -/
def polyCoord (p : (unipotentFunctor χ).obj A) :
    quotientAlgebra (unipotentIdeal χ) →ₐ[R] Polynomial A :=
  (MvPolynomial.aeval fun j =>
      Polynomial.C (coord (unipotentCorepresentation χ) p (y j)) * Polynomial.X ^ d j).comp
    (AlgEquiv.ofBijective _ hbij).symm.toAlgHom

theorem polyCoord_apply (p : (unipotentFunctor χ).obj A) (j : Fin n) :
    polyCoord χ hbij d p (y j) =
      Polynomial.C (coord (unipotentCorepresentation χ) p (y j)) * Polynomial.X ^ d j := by
  have h : (AlgEquiv.ofBijective _ hbij).symm (y j) = MvPolynomial.X j := by
    rw [AlgEquiv.symm_apply_eq, AlgEquiv.ofBijective_apply, MvPolynomial.aeval_X]
  change (MvPolynomial.aeval _) ((AlgEquiv.ofBijective _ hbij).symm (y j)) = _
  rw [h, MvPolynomial.aeval_X]

/-- The point over the polynomial algebra classified by `polyCoord`. -/
abbrev polyPoint (p : (unipotentFunctor χ).obj A) :
    (unipotentFunctor χ).obj (CommAlgCat.of R (Polynomial A)) :=
  ofCoord (A := CommAlgCat.of R (Polynomial A)) (unipotentCorepresentation χ)
    (polyCoord χ hbij d p)

/-- The inclusion of polynomials into Laurent polynomials, as a morphism of test algebras. -/
abbrev toLaurentHom :
    CommAlgCat.of R (Polynomial A) ⟶ CommAlgCat.of R (LaurentPolynomial A) :=
  CommAlgCat.ofHom ((Polynomial.toLaurentAlg (R := A)).restrictScalars R)

variable {χ} in
theorem map_toLaurentHom_polyCoord
    (hy : ∀ j, y j ∈ CommutativeAlgebra.GradedLine.homog (isGrading_unipCoaction χ) (d j))
    (p : (unipotentFunctor χ).obj A) :
    (unipotentFunctor χ).map toLaurentHom (polyPoint χ hbij d p) =
      orbitHom χ p := by
  apply coord_injective (unipotentCorepresentation χ)
  rw [coord_map, coord_ofCoord]
  change _ = coord (unipotentCorepresentation χ) (orbitFun χ p)
  apply algHom_ext_of_aeval_surjective χ hbij.2
  intro j
  rw [AlgHom.comp_apply, polyCoord_apply, coord_orbitFun,
    (CommutativeAlgebra.GradedLine.mem_homog _).1 (hy j), AddMonoidAlgebra.mapRingHom_single]
  change Polynomial.toLaurent _ = _
  rw [Polynomial.toLaurent_C_mul_X_pow, ← LaurentPolynomial.single_eq_C_mul_T]
  rfl

variable {χ} in
/-- The polynomial lift of points is multiplicative. -/
theorem ofCoord_polyCoord_mul
    (hy : ∀ j, y j ∈ CommutativeAlgebra.GradedLine.homog (isGrading_unipCoaction χ) (d j))
    (p q : (unipotentFunctor χ).obj A) :
    polyPoint χ hbij d (p * q) = polyPoint χ hbij d p * polyPoint χ hbij d q := by
  apply map_injective_of_injective_hom (unipotentCorepresentation χ) toLaurentHom
    Polynomial.toLaurent_injective
  simp only
  rw [map_mul, map_toLaurentHom_polyCoord hbij d hy, map_toLaurentHom_polyCoord hbij d hy,
    map_toLaurentHom_polyCoord hbij d hy, map_mul]

variable {χ} in
theorem polyCoord_sub_mem (I : Ideal (Polynomial A)) (p q : (unipotentFunctor χ).obj A)
    (h : ∀ j, polyCoord χ hbij d p (y j) - polyCoord χ hbij d q (y j) ∈ I)
    (f : quotientAlgebra (unipotentIdeal χ)) :
    polyCoord χ hbij d p f - polyCoord χ hbij d q f ∈ I := by
  have hc : (Ideal.Quotient.mkₐ R I).comp (polyCoord χ hbij d p) =
      (Ideal.Quotient.mkₐ R I).comp (polyCoord χ hbij d q) := by
    apply algHom_ext_of_aeval_surjective χ hbij.2
    intro j
    simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq] using h j
  rw [← Ideal.Quotient.eq]
  simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] using AlgHom.congr_fun hc f

/-- Polynomials truncated below degree `s + 1`. -/
abbrev truncAlg (A : CommAlgCat.{u} R) (s : ℕ) : CommAlgCat.{u} R :=
  CommAlgCat.of R (Polynomial A ⧸ Ideal.span {(Polynomial.X : Polynomial A) ^ (s + 1)})

/-- The truncation map `A[X] → A[X] ⧸ (X ^ (s + 1))`. -/
abbrev truncHom (A : CommAlgCat.{u} R) (s : ℕ) : CommAlgCat.of R (Polynomial A) ⟶ truncAlg A s :=
  CommAlgCat.ofHom (Ideal.Quotient.mkₐ R _)

variable {χ}

/-- The polynomial lift of points, as a group homomorphism. -/
def polyHom
    (hy : ∀ j, y j ∈ CommutativeAlgebra.GradedLine.homog (isGrading_unipCoaction χ) (d j)) :
    (unipotentFunctor χ).obj A →* (unipotentFunctor χ).obj (CommAlgCat.of R (Polynomial A)) :=
  MonoidHom.mk' (polyPoint χ hbij d) (ofCoord_polyCoord_mul hbij d hy)

/-- The orbit of a point, truncated below degree `s + 1`. -/
def truncOrbit
    (hy : ∀ j, y j ∈ CommutativeAlgebra.GradedLine.homog (isGrading_unipCoaction χ) (d j))
    (s : ℕ) : (unipotentFunctor χ).obj A →* (unipotentFunctor χ).obj (truncAlg A s) :=
  ((unipotentFunctor χ).map (truncHom A s)).hom.comp (polyHom hbij d hy)

variable (hy : ∀ j, y j ∈ CommutativeAlgebra.GradedLine.homog (isGrading_unipCoaction χ) (d j))

theorem coord_truncOrbit (s : ℕ) (p : (unipotentFunctor χ).obj A)
    (f : quotientAlgebra (unipotentIdeal χ)) :
    coord (unipotentCorepresentation χ) (truncOrbit hbij d hy s p) f =
      Ideal.Quotient.mk _ (polyCoord χ hbij d p f) := by
  change coord (unipotentCorepresentation χ)
    ((unipotentFunctor χ).map (truncHom A s) (polyPoint χ hbij d p)) f = _
  rw [coord_map, coord_ofCoord]
  rfl

include hy in
theorem coord_truncOrbit_one (s : ℕ) (f : quotientAlgebra (unipotentIdeal χ)) :
    coord (unipotentCorepresentation χ) (1 : (unipotentFunctor χ).obj (truncAlg A s)) f =
      Ideal.Quotient.mk _ (polyCoord χ hbij d 1 f) := by
  rw [← coord_truncOrbit hbij d hy, map_one]

include hy in
theorem coord_one_y (hd : ∀ j, 0 < d j) (j : Fin n) :
    coord (unipotentCorepresentation χ) (1 : (unipotentFunctor χ).obj A) (y j) = 0 :=
  coord_one_eq_zero_of_homog χ (by exact_mod_cast (hd j).ne') (hy j)

/-- Two truncated orbits agree exactly when the coordinates of degree at most `s` agree. -/
theorem truncOrbit_eq_iff (s : ℕ) (p q : (unipotentFunctor χ).obj A) :
    truncOrbit hbij d hy s p = truncOrbit hbij d hy s q ↔
      ∀ k, d k ≤ s → coord (unipotentCorepresentation χ) p (y k) =
        coord (unipotentCorepresentation χ) q (y k) := by
  constructor
  · intro h k hk
    have h' := congrArg (fun z => coord (unipotentCorepresentation χ) z (y k)) h
    simp only at h'
    rw [coord_truncOrbit, coord_truncOrbit, polyCoord_apply, polyCoord_apply, Ideal.Quotient.eq,
      ← sub_mul, ← map_sub, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at h'
    have hc := h' (d k) (by omega)
    simp only [Polynomial.coeff_C_mul_X_pow, ite_true] at hc
    exact sub_eq_zero.mp hc
  · intro h
    apply coord_injective (unipotentCorepresentation χ)
    apply algHom_ext_of_aeval_surjective χ hbij.2
    intro j
    rw [coord_truncOrbit, coord_truncOrbit, polyCoord_apply, polyCoord_apply,
      Ideal.Quotient.eq, ← sub_mul, ← map_sub, Ideal.mem_span_singleton]
    by_cases hj : d j ≤ s
    · rw [h j hj, sub_self, map_zero, zero_mul]
      exact dvd_zero _
    · exact (pow_dvd_pow _ (by omega : s + 1 ≤ d j)).mul_left _

/-- The kernel of the truncated orbit consists of the points whose coordinates of degree at
most `s` vanish. -/
theorem truncOrbit_eq_one_iff (hd : ∀ j, 0 < d j) (s : ℕ) (p : (unipotentFunctor χ).obj A) :
    truncOrbit hbij d hy s p = 1 ↔
      ∀ k, d k ≤ s → coord (unipotentCorepresentation χ) p (y k) = 0 := by
  rw [← map_one (truncOrbit hbij d hy s), truncOrbit_eq_iff]
  simp only [coord_one_y d hy hd]

theorem coord_truncOrbit_sub_one_mem_X (hd : ∀ j, 0 < d j) (s : ℕ)
    (p : (unipotentFunctor χ).obj A) (f : quotientAlgebra (unipotentIdeal χ)) :
    coord (unipotentCorepresentation χ) (truncOrbit hbij d hy s p) f -
        coord (unipotentCorepresentation χ) 1 f ∈
      Ideal.map (Ideal.Quotient.mk _) (Ideal.span {(Polynomial.X : Polynomial A)}) := by
  rw [coord_truncOrbit, coord_truncOrbit_one hbij d hy, ← map_sub]
  apply Ideal.mem_map_of_mem
  apply polyCoord_sub_mem hbij d _ p 1 _ f
  intro j
  rw [polyCoord_apply, polyCoord_apply, coord_one_y d hy hd, map_zero, zero_mul, sub_zero]
  exact Ideal.mem_span_singleton.2 ((dvd_pow_self _ (hd j).ne').mul_left _)

theorem coord_truncOrbit_sub_one_mem_pow (hd : ∀ j, 0 < d j) (s r : ℕ)
    (p : (unipotentFunctor χ).obj A)
    (hp : ∀ j, d j ≤ r → coord (unipotentCorepresentation χ) p (y j) = 0)
    (f : quotientAlgebra (unipotentIdeal χ)) :
    coord (unipotentCorepresentation χ) (truncOrbit hbij d hy s p) f -
        coord (unipotentCorepresentation χ) 1 f ∈
      Ideal.map (Ideal.Quotient.mk _) (Ideal.span {(Polynomial.X : Polynomial A) ^ (r + 1)}) := by
  rw [coord_truncOrbit, coord_truncOrbit_one hbij d hy, ← map_sub]
  apply Ideal.mem_map_of_mem
  apply polyCoord_sub_mem hbij d _ p 1 _ f
  intro j
  rw [polyCoord_apply, polyCoord_apply, coord_one_y d hy hd, map_zero, zero_mul, sub_zero]
  by_cases hj : d j ≤ r
  · rw [hp j hj, map_zero, zero_mul]
    exact Ideal.zero_mem _
  · exact Ideal.mem_span_singleton.2 ((pow_dvd_pow _ (by omega : r + 1 ≤ d j)).mul_left _)

theorem map_span_X_mul_map_span_pow (A : CommAlgCat.{u} R) (r : ℕ) :
    Ideal.map (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial A) ^ (r + 1 + 1)}))
        (Ideal.span {(Polynomial.X : Polynomial A)}) *
      Ideal.map (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial A) ^ (r + 1 + 1)}))
        (Ideal.span {(Polynomial.X : Polynomial A) ^ (r + 1)}) = ⊥ := by
  rw [← Ideal.map_mul, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker,
    Ideal.span_singleton_mul_span_singleton, ← pow_succ']

include hbij hy in
/-- Right multiplication by a point whose coordinates of degree at most `r` vanish adds
coordinates in every degree at most `r + 1`. -/
theorem coord_mul_eq_add_of_vanish (hd : ∀ j, 0 < d j)
    (x v : (unipotentFunctor χ).obj A) (r : ℕ)
    (hv : ∀ j, d j ≤ r → coord (unipotentCorepresentation χ) v (y j) = 0)
    (k : Fin n) (hk : d k ≤ r + 1) :
    coord (unipotentCorepresentation χ) (x * v) (y k) =
      coord (unipotentCorepresentation χ) x (y k) +
        coord (unipotentCorepresentation χ) v (y k) := by
  have key := coord_mul_eq_of_mul_eq_bot (unipotentCorepresentation χ)
    (D := truncAlg A (r + 1)) (map_span_X_mul_map_span_pow A r)
    (coord_truncOrbit_sub_one_mem_X hbij d hy hd (r + 1) x)
    (coord_truncOrbit_sub_one_mem_pow hbij d hy hd (r + 1) r v hv) (y k)
  rw [← map_mul, coord_truncOrbit, coord_truncOrbit, coord_truncOrbit,
    coord_truncOrbit_one hbij d hy, polyCoord_apply, polyCoord_apply, polyCoord_apply,
    polyCoord_apply, coord_one_y d hy hd, map_zero, zero_mul, ← map_add, ← map_sub,
    Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at key
  have hc := key (d k) (by omega)
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    ite_true, sub_zero] at hc
  linear_combination hc

include hbij hy in
/-- Modulo `X ^ (r + 2)`, the truncated orbit of a point whose coordinates of degree at most
`r` vanish is central in the image of the truncated orbit. -/
theorem truncOrbit_commute (hd : ∀ j, 0 < d j) (x v : (unipotentFunctor χ).obj A) (r : ℕ)
    (hv : ∀ j, d j ≤ r → coord (unipotentCorepresentation χ) v (y j) = 0) :
    Commute (truncOrbit hbij d hy (r + 1) x) (truncOrbit hbij d hy (r + 1) v) := by
  have hIJ := map_span_X_mul_map_span_pow A r
  have hJI := hIJ
  rw [Ideal.mul_comm] at hJI
  have hx := coord_truncOrbit_sub_one_mem_X hbij d hy hd (r + 1) x
  have hv' := coord_truncOrbit_sub_one_mem_pow hbij d hy hd (r + 1) r v hv
  apply coord_injective (unipotentCorepresentation χ)
  ext f
  rw [coord_mul_eq_of_mul_eq_bot (unipotentCorepresentation χ) (D := truncAlg A (r + 1))
      hIJ hx hv' f,
    coord_mul_eq_of_mul_eq_bot (unipotentCorepresentation χ) (D := truncAlg A (r + 1))
      hJI hv' hx f]
  ring

include hbij hy in
/-- Conjugation by a point whose coordinates of degree at most `r` vanish does not change
coordinates of degree at most `r + 1`. -/
theorem coord_conj_eq_of_vanish (hd : ∀ j, 0 < d j) (x v : (unipotentFunctor χ).obj A)
    (r : ℕ) (hv : ∀ j, d j ≤ r → coord (unipotentCorepresentation χ) v (y j) = 0)
    (k : Fin n) (hk : d k ≤ r + 1) :
    coord (unipotentCorepresentation χ) (v⁻¹ * x * v) (y k) =
      coord (unipotentCorepresentation χ) x (y k) := by
  refine (truncOrbit_eq_iff hbij d hy (r + 1) _ _).1 ?_ k hk
  rw [map_mul, map_mul, map_inv, mul_assoc, (truncOrbit_commute hbij d hy hd x v r hv).eq,
    inv_mul_cancel_left]

include hbij hy in
/-- Left translations of the dynamic unipotent group are triangular in homogeneous polynomial
coordinates of positive degrees, transported along any group isomorphism `Φ`: with
`E⁻¹(h) = (y j (Φ⁻¹ h))_j`, translating `E (t + w)` instead of `E t` changes the coordinates of
degree at most `i + 1` by `w`, whenever the coordinates of `w` of degree at most `i` vanish. -/
theorem symm_mul_apply_add_of_mulEquiv (hd : ∀ j, 0 < d j)
    {H : Type*} [Group H] (Φ : (unipotentFunctor χ).obj A ≃* H) (E : (Fin n → A) ≃ H)
    (hE : ∀ h j, E.symm h j = coord (unipotentCorepresentation χ) (Φ.symm h) (y j))
    (g : H) (t w : Fin n → A) (i : ℕ) (hw : ∀ j, d j ≤ i → w j = 0) (k : Fin n)
    (hk : d k ≤ i + 1) :
    E.symm (g * E (t + w)) k = E.symm (g * E t) k + w k :=
  symm_mul_apply_add d E hd (fun x v r hv k hk => by
    simp only [hE, map_mul] at hv ⊢
    exact coord_mul_eq_add_of_vanish hbij d hy hd _ _ r hv k hk) g t w i hw k hk

/-- The constant polynomials, as a morphism of test algebras. -/
abbrev constPolyHom (A : CommAlgCat.{u} R) : A ⟶ CommAlgCat.of R (Polynomial A) :=
  CommAlgCat.ofHom ((Algebra.ofId A (Polynomial A)).restrictScalars R)

theorem constPolyHom_comp_toLaurentHom (A : CommAlgCat.{u} R) :
    constPolyHom A ≫ toLaurentHom = CommAlgCat.ofHom (constHom (R := R) (A := A)) := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun a => ?_)
  change Polynomial.toLaurent (Polynomial.C a) = LaurentPolynomial.C a
  exact Polynomial.toLaurent_C a

include hbij hy in
/-- Conjugation by a point of the ambient group commuting with the cocharacter is compatible
with the polynomial lift of points of the dynamic unipotent group. -/
theorem polyHom_val_conj (z : F.obj A)
    (hz : ∀ b, AddMonoidAlgebra.mapRingHom ℤ (coord e z).toRingHom ((coaction χ).hom b) =
      LaurentPolynomial.C (coord e z b))
    (u m : (unipotentFunctor χ).obj A) (hm : m.val = z * u.val * z⁻¹) :
    (polyHom hbij d hy m).val =
      F.map (constPolyHom A) z * (polyHom hbij d hy u).val * (F.map (constPolyHom A) z)⁻¹ := by
  apply map_injective_of_injective_hom e (toLaurentHom (A := A)) Polynomial.toLaurent_injective
  simp only [map_mul, map_inv]
  have h1 : ∀ p : (unipotentFunctor χ).obj A,
      F.map toLaurentHom (polyHom hbij d hy p).val = (orbitFun χ p).val := fun p =>
    congrArg Subtype.val (map_toLaurentHom_polyCoord hbij d hy p)
  have h2 : F.map toLaurentHom (F.map (constPolyHom A) z) =
      F.map (CommAlgCat.ofHom (constHom (R := R) (A := A))) z := by
    rw [← constPolyHom_comp_toLaurentHom, Functor.map_comp]
    rfl
  rw [h1, h1, h2]
  exact orbitFun_val_conj χ z hz u m hm

include hbij hy in
/-- Conjugation by a point of the ambient group commuting with the cocharacter is compatible
with truncated orbits. -/
theorem truncOrbit_val_conj (z : F.obj A)
    (hz : ∀ b, AddMonoidAlgebra.mapRingHom ℤ (coord e z).toRingHom ((coaction χ).hom b) =
      LaurentPolynomial.C (coord e z b))
    (s : ℕ) (u m : (unipotentFunctor χ).obj A) (hm : m.val = z * u.val * z⁻¹) :
    (truncOrbit hbij d hy s m).val =
      F.map (constPolyHom A ≫ truncHom A s) z * (truncOrbit hbij d hy s u).val *
        (F.map (constPolyHom A ≫ truncHom A s) z)⁻¹ := by
  change F.map (truncHom A s) (polyHom hbij d hy m).val = _
  rw [polyHom_val_conj hbij d hy z hz u m hm, map_mul, map_mul, map_inv, Functor.map_comp]
  rfl

/-- The dual numbers over a test algebra. -/
abbrev dualAlg (A : CommAlgCat.{u} R) : CommAlgCat.{u} R := CommAlgCat.of R (DualNumber A)

/-- The constant dual numbers, as a morphism of test algebras. -/
abbrev dualConstHom (A : CommAlgCat.{u} R) : A ⟶ dualAlg A :=
  CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom R A A)

/-- The algebra map from the dual numbers to polynomials truncated below degree `i + 2`
sending `ε` to `X ^ (i + 1)`. -/
def dualTruncHom (A : CommAlgCat.{u} R) (i : ℕ) : dualAlg A ⟶ truncAlg A (i + 1) :=
  CommAlgCat.ofHom (DualNumber.lift ⟨((truncHom A (i + 1)).hom.comp (constPolyHom A).hom,
    Ideal.Quotient.mk _ (Polynomial.X ^ (i + 1))), by
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, ← pow_add]
      exact pow_dvd_pow _ (by omega), fun _ => Commute.all _ _⟩)

theorem dualTruncHom_apply (A : CommAlgCat.{u} R) (i : ℕ) (a : DualNumber A) :
    (dualTruncHom A i).hom a =
      Ideal.Quotient.mk _ (Polynomial.C a.fst + Polynomial.C a.snd * Polynomial.X ^ (i + 1)) := by
  rw [dualTruncHom, CommAlgCat.hom_ofHom, DualNumber.lift_apply_apply, map_add, map_mul]
  rfl

theorem dualConstHom_comp_dualTruncHom (A : CommAlgCat.{u} R) (i : ℕ) :
    dualConstHom A ≫ dualTruncHom A i = constPolyHom A ≫ truncHom A (i + 1) := by
  ext a
  change (dualTruncHom A i).hom (TrivSqZeroExt.inl a) =
    Ideal.Quotient.mk _ (Polynomial.C a)
  rw [dualTruncHom_apply, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, map_zero, zero_mul,
    add_zero]

include hbij hy in
/-- Let `z` be a point of the ambient group commuting with the cocharacter, and `u` a point of
the dynamic unipotent group whose coordinates of degree at most `i` vanish. Let `X` be the
point over the dual numbers whose coordinates are `ε` times those of `u` in degree `i + 1` and
vanish otherwise. Then, in every degree at most `i + 1`, the coordinates of the commutator
`X⁻¹ z X z⁻¹` are `ε` times those of the commutator `u⁻¹ z u z⁻¹`, and the latter vanish in
every degree at most `i`. -/
theorem coord_dual_commutator (hd : ∀ j, 0 < d j) (z : F.obj A)
    (hz : ∀ b, AddMonoidAlgebra.mapRingHom ℤ (coord e z).toRingHom ((coaction χ).hom b) =
      LaurentPolynomial.C (coord e z b))
    (i : ℕ) (u c : (unipotentFunctor χ).obj A)
    (hu : ∀ j, d j ≤ i → coord (unipotentCorepresentation χ) u (y j) = 0)
    (hn : c.val = u.val⁻¹ * (z * u.val * z⁻¹))
    (X P : (unipotentFunctor χ).obj (dualAlg A))
    (hX : ∀ j, coord (unipotentCorepresentation χ) X (y j) =
      if d j = i + 1 then TrivSqZeroExt.inr (coord (unipotentCorepresentation χ) u (y j))
      else 0)
    (hP : P.val = X.val⁻¹ * (F.map (dualConstHom A) z * X.val * (F.map (dualConstHom A) z)⁻¹))
    (k : Fin n) (hk : d k ≤ i + 1) :
    coord (unipotentCorepresentation χ) P (y k) =
        TrivSqZeroExt.inr (coord (unipotentCorepresentation χ) c (y k)) ∧
      (d k ≤ i → coord (unipotentCorepresentation χ) c (y k) = 0) := by
  have h1 : truncOrbit hbij d hy (i + 1) u = (unipotentFunctor χ).map (dualTruncHom A i) X := by
    apply coord_injective (unipotentCorepresentation χ)
    apply algHom_ext_of_aeval_surjective χ hbij.2
    intro j
    rw [coord_truncOrbit, coord_map, AlgHom.comp_apply, hX, polyCoord_apply]
    split_ifs with hj
    · rw [dualTruncHom_apply, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, map_zero, zero_add,
        hj]
    · rw [map_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      by_cases hj' : d j ≤ i
      · rw [hu j hj', map_zero, zero_mul]
        exact dvd_zero _
      · exact (pow_dvd_pow _ (by omega)).mul_left _
  have hm : (u * c).val = z * u.val * z⁻¹ := by
    change u.val * c.val = _
    rw [hn, mul_inv_cancel_left]
  have h2 := truncOrbit_val_conj hbij d hy z hz (i + 1) u (u * c) hm
  have hτ : truncOrbit hbij d hy (i + 1) c =
      (truncOrbit hbij d hy (i + 1) u)⁻¹ * truncOrbit hbij d hy (i + 1) (u * c) := by
    rw [map_mul, inv_mul_cancel_left]
  have h3 : truncOrbit hbij d hy (i + 1) c = (unipotentFunctor χ).map (dualTruncHom A i) P := by
    apply Subtype.ext
    rw [hτ]
    change (truncOrbit hbij d hy (i + 1) u).val⁻¹ * (truncOrbit hbij d hy (i + 1) (u * c)).val =
      F.map (dualTruncHom A i) P.val
    rw [h2, hP, map_mul, map_mul, map_mul, map_inv, map_inv, ← dualConstHom_comp_dualTruncHom,
      Functor.map_comp, h1]
    rfl
  have h4 := congrArg (fun p => coord (unipotentCorepresentation χ) p (y k)) h3
  simp only at h4
  rw [coord_truncOrbit, coord_map, AlgHom.comp_apply, polyCoord_apply, dualTruncHom_apply,
    Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at h4
  have hk0 : (0 : ℕ) ≠ d k := (hd k).ne
  have hi0 : (0 : ℕ) ≠ i + 1 := by omega
  have hi0' : i + 1 ≠ 0 := by omega
  have c0 := h4 0 (by omega)
  have ci := h4 (i + 1) (by omega)
  have ck := h4 (d k) (by omega)
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C, hk0, hi0, hi0', ite_false, ite_true] at c0 ci ck
  by_cases hki : d k = i + 1
  · simp only [hki, ite_true] at ci
    refine ⟨TrivSqZeroExt.ext ?_ ?_, fun h => by omega⟩
    · rw [TrivSqZeroExt.fst_inr]
      linear_combination -c0
    · rw [TrivSqZeroExt.snd_inr]
      linear_combination -ci
  · have hik : i + 1 ≠ d k := fun h => hki h.symm
    have hk0' : d k ≠ 0 := (hd k).ne'
    simp only [hik, hki, hk0', ite_false] at ci ck
    refine ⟨TrivSqZeroExt.ext ?_ ?_, fun _ => by linear_combination ck⟩
    · rw [TrivSqZeroExt.fst_inr]
      linear_combination -c0
    · rw [TrivSqZeroExt.snd_inr]
      linear_combination -ci - ck

end Triangular

end UnipotentPrimitive

end Langlands.GroupScheme.Corepresented
