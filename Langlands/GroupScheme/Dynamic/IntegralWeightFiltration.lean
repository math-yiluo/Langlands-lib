import Langlands.GroupScheme.Dynamic.RingPointCoordinates
import Langlands.GroupScheme.CorepresentedComultiplication
import Langlands.GroupScheme.AffineLinearEmbedding.Coordinate
import Langlands.GroupScheme.Dynamic.CoactionGrading
import Langlands.GroupScheme.Dynamic.DominantCombinationInclusions
import Langlands.GroupTheory.FilteredCyclicCocycle

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.GroupScheme.Corepresented.IntegralWeightFiltration

open RingCoordinates Algebra.TensorProduct

variable {R : CommRingCat.{u}} {F : CommAlgCat.{u} R ⥤ GrpCat.{u}} {B : CommAlgCat.{u} R}
  {e : (F ⋙ forget GrpCat).CorepresentableBy B}

section Points

variable {D : Type u} [CommRing D] [Algebra R D]

theorem ofAlgHom_eq_map (φ : B →ₐ[R] D) :
    ofAlgHom F e φ = (algSpec R).map (CommAlgCat.ofHom φ).op := rfl

theorem algHom_eq (x : specOver R D ⟶ (groupScheme F e).X) :
    algHom x = (e.homEquiv.symm (affinePointsEquiv F e (CommAlgCat.of R D) x)).hom := by
  set φ := e.homEquiv.symm (affinePointsEquiv F e (CommAlgCat.of R D) x)
  have hx : x = ofAlgHom F e φ.hom := by
    apply (affinePointsEquiv F e (CommAlgCat.of R D)).injective
    rw [ofAlgHom_eq_map]
    change _ = affinePointsEquiv F e (CommAlgCat.of R D) ((algSpec R).map φ.op)
    rw [affinePointsEquiv_map]
    simp [φ]
  conv_lhs => rw [hx]
  rw [algHom_ofAlgHom]

/-- Products of points are classified through the comultiplication. -/
theorem algHom_mul (x y : specOver R D ⟶ (groupScheme F e).X) :
    algHom (x * y) =
      (productMap (algHom x) (algHom y)).comp (AffineLinearEmbedding.comul e) := by
  have h := map_mul (affinePointsEquiv F e (CommAlgCat.of R D)) x y
  rw [algHom_eq (x * y), algHom_eq x, algHom_eq y]
  erw [h]
  rw [AffineLinearEmbedding.homEquiv_symm_mul]
  rfl

/-- Inverses of points are classified through the antipode. -/
theorem algHom_inv (x : specOver R D ⟶ (groupScheme F e).X) :
    algHom x⁻¹ = (algHom x).comp (antipode e).hom := by
  have h := map_inv (affinePointsEquiv F e (CommAlgCat.of R D)) x
  rw [algHom_eq x⁻¹, algHom_eq x]
  erw [h]
  rw [homEquiv_symm_inv]
  rfl

/-- The classifying map of the identity point. -/
abbrev unitHom (D : Type u) [CommRing D] [Algebra R D] : B →ₐ[R] D :=
  algHom (1 : specOver R D ⟶ (groupScheme F e).X)

/-- **The product of two points close to the identity.** If `x` and `y` are points over
`Spec D` and the products `(x(b) - 1(b)) (y(c) - 1(c))` lie in an additive subgroup `J`, then
`(xy)(b) - x(b) - y(b) + 1(b) ∈ J` for every `b`. -/
theorem algHom_mul_sub_mem (J : AddSubgroup D) (x y : specOver R D ⟶ (groupScheme F e).X)
    (h : ∀ b c : B, (algHom x b - unitHom (e := e) D b) * (algHom y c - unitHom (e := e) D c) ∈ J)
    (b : B) :
    algHom (x * y) b - algHom x b - algHom y b + unitHom (e := e) D b ∈ J := by
  set X := algHom x
  set Y := algHom y
  set E := unitHom (e := e) D
  have key : ∀ z : B ⊗[R] B,
      productMap X Y z - productMap X E z - productMap E Y z + productMap E E z ∈ J := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul b c =>
      simp only [productMap_apply_tmul]
      convert h b c using 1
      ring
    | add z w hz hw =>
      simp only [map_add]
      convert J.add_mem hz hw using 1
      abel
  have hX : X b = productMap X E (AffineLinearEmbedding.comul e b) := by
    rw [← AlgHom.comp_apply, ← algHom_mul, mul_one]
  have hY : Y b = productMap E Y (AffineLinearEmbedding.comul e b) := by
    rw [← AlgHom.comp_apply, ← algHom_mul, one_mul]
  have hE : E b = productMap E E (AffineLinearEmbedding.comul e b) := by
    rw [← AlgHom.comp_apply, ← algHom_mul, mul_one]
  rw [algHom_mul, AlgHom.comp_apply, hX, hY, hE]
  exact key _

end Points

section Orbit

open AffineLine

variable (χ : (Gm (Spec R)).toGrp ⟶ groupScheme F e)

/-- The structure morphism `Spec R[T, T⁻¹] ⟶ Spec R`, as a morphism over `Spec R`. -/
def laurentBase : specOver R (LaurentPolynomial R) ⟶ Over.mk (𝟙 (Spec R)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R (LaurentPolynomial R))))
    (Category.comp_id _)

/-- The point `χ(T)` of the group over `Spec R[T, T⁻¹]`. -/
def laurentPoint : specOver R (LaurentPolynomial R) ⟶ (groupScheme F e).X :=
  unitPoint (Spec.map (CommRingCat.ofHom (algebraMap R (LaurentPolynomial R))))
    (Gm.relativeCoordUnit R) ≫ χ.hom.hom

/-- The orbit map `x ↦ χ(T) x χ(T)⁻¹`, from points over `Spec R` to points over
`Spec R[T, T⁻¹]`. -/
def orbitHom : (Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X) →*
    (specOver R (LaurentPolynomial R) ⟶ (groupScheme F e).X) where
  toFun x := laurentPoint χ * (laurentBase ≫ x) * (laurentPoint χ)⁻¹
  map_one' := by rw [MonObj.comp_one, mul_one, mul_inv_cancel]
  map_mul' x y := by rw [MonObj.comp_mul]; group

/-- The classifying map of the orbit point is the coaction followed by the classifying map of
`x` on coefficients. -/
theorem pointRing_orbitHom (x : Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X) :
    pointRing (orbitHom χ x) = coaction χ ≫ laurentCoeffMap (pointRing x) := by
  change pointRing ((unitPoint _ (Gm.relativeCoordUnit R) ≫ χ.hom.hom) * (laurentBase ≫ x) *
    (unitPoint _ (Gm.relativeCoordUnit R) ≫ χ.hom.hom)⁻¹) = _
  rw [pointRing_conj, RingCoordinates.pointRing_comp, laurentBase]
  erw [Spec.preimage_map]
  rw [← laurentCoeffMap_comp_laurentC_comp_laurentEval (pointRing x)]
  rfl

/-- **Coefficients of the orbit point.** The `n`-th coefficient of the orbit point at `b` is the
value of `x` at the weight-`n` component of `b`. -/
theorem algHom_orbitHom_coeff (x : Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X) (b : B) (n : ℤ) :
    (algHom (orbitHom χ x) b).coeff n = pointRing x ((coaction χ b).coeff n) := by
  rw [algHom_apply, pointRing_orbitHom, CommRingCat.comp_apply, coeff_laurentCoeffMap_coaction]

/-- Conjugation by `χ(T)` commutes with an endomorphism `φ` of the group that fixes `χ`. -/
theorem orbitHom_comp (φ : groupScheme F e ⟶ groupScheme F e) (hχ : χ ≫ φ = χ)
    (x : Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X) :
    orbitHom χ (x ≫ φ.hom.hom) = orbitHom χ x ≫ φ.hom.hom := by
  have hl : laurentPoint χ ≫ φ.hom.hom = laurentPoint χ := by
    rw [laurentPoint, Category.assoc]
    change _ ≫ (χ ≫ φ).hom.hom = _
    rw [hχ]
  change _ = (laurentPoint χ * (laurentBase ≫ x) * (laurentPoint χ)⁻¹) ≫ φ.hom.hom
  rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, hl, Category.assoc]
  rfl

/-- The counit kills the components of nonzero weight. -/
theorem counit_weightCoeff (b : B) (n : ℤ) :
    counit e ((coaction χ b).coeff n) = if n = 0 then counit e b else 0 := by
  have h := (mem_centralizer_iff χ (1 : Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X)).1
    (one_mem _) b n
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, map_sub, sub_eq_zero] at h
  change counit e _ = counit e _ at h
  rw [h, LaurentPolynomial.C_apply]
  split_ifs <;> simp

end Orbit

section Filtration

/-- Laurent polynomials over `R` whose coefficients vanish below degree `k`. -/
def orderGe (k : ℤ) : AddSubgroup (LaurentPolynomial R) where
  carrier := {p | ∀ n < k, p.coeff n = 0}
  add_mem' {p q} hp hq n hn := by
    change p.coeff n + q.coeff n = 0
    rw [hp n hn, hq n hn, add_zero]
  zero_mem' _ _ := rfl
  neg_mem' {p} hp n hn := by
    change -p.coeff n = 0
    rw [hp n hn, neg_zero]

theorem mem_orderGe {k : ℤ} {p : LaurentPolynomial R} :
    p ∈ orderGe k ↔ ∀ n < k, p.coeff n = 0 :=
  Iff.rfl

theorem orderGe_anti {a b : ℤ} (h : a ≤ b) : orderGe (R := R) b ≤ orderGe a :=
  fun _ hp n hn => hp n (lt_of_lt_of_le hn h)

/-- Orders add under multiplication. -/
theorem mul_mem_orderGe {a b : ℤ} {p q : LaurentPolynomial R} (hp : p ∈ orderGe a)
    (hq : q ∈ orderGe b) : p * q ∈ orderGe (a + b) := by
  classical
  intro n hn
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun m₁ hm₁ => Finset.sum_eq_zero fun m₂ hm₂ => ?_
  rw [Finsupp.mem_support_iff] at hm₁ hm₂
  have h₁ : a ≤ m₁ := not_lt.mp fun h => hm₁ (hp m₁ h)
  have h₂ : b ≤ m₂ := not_lt.mp fun h => hm₂ (hq m₂ h)
  dsimp only
  split_ifs with h
  · omega
  · rfl

/-- The classifying map of the identity point is invariant under the antipode. -/
theorem unitHom_antipode {D : Type u} [CommRing D] [Algebra R D] (b : B) :
    unitHom (e := e) D ((antipode e).hom b) = unitHom (e := e) D b := by
  have h := algHom_inv (1 : specOver R D ⟶ (groupScheme F e).X)
  rw [inv_one] at h
  exact (congrArg (fun φ : B →ₐ[R] D => φ b) h).symm

theorem pointRing_comp_hom {A : CommRingCat.{u}} {f : Spec A ⟶ Spec R}
    (y : Over.mk f ⟶ (groupScheme F e).X) (g : (groupScheme F e).X ⟶ (groupScheme F e).X) :
    pointRing (y ≫ g) =
      Spec.preimage (R := CommRingCat.of B) (S := CommRingCat.of B) g.left ≫ pointRing y := by
  apply Spec.map_injective
  rw [Spec.map_comp]
  erw [specMap_pointRing, specMap_pointRing, Spec.map_preimage]
  rfl

theorem algHom_comp_hom {D : Type u} [CommRing D] [Algebra R D]
    (y : specOver R D ⟶ (groupScheme F e).X) (g : (groupScheme F e).X ⟶ (groupScheme F e).X)
    (b : B) : algHom (y ≫ g) b =
      algHom y (Spec.preimage (R := CommRingCat.of B) (S := CommRingCat.of B) g.left b) := by
  rw [algHom_apply, algHom_apply, pointRing_comp_hom]
  rfl

variable (F e) in
/-- Points over `Spec R[T, T⁻¹]` whose classifying map agrees with that of the identity below
degree `k`. -/
def nearOne (k : ℕ) : Subgroup (specOver R (LaurentPolynomial R) ⟶ (groupScheme F e).X) where
  carrier := {y | ∀ b, algHom y b - unitHom (e := e) _ b ∈ orderGe (k : ℤ)}
  one_mem' b := by
    change algHom 1 b - algHom 1 b ∈ _
    rw [sub_self]
    exact zero_mem _
  mul_mem' {y z} hy hz b := by
    have hJ := algHom_mul_sub_mem (orderGe ((k : ℤ) + k)) y z
      (fun b c => mul_mem_orderGe (hy b) (hz c)) b
    have h := (orderGe (R := R) (k : ℤ)).add_mem (orderGe_anti (by omega) hJ)
      ((orderGe _).add_mem (hy b) (hz b))
    convert h using 1
    ring
  inv_mem' {y} hy b := by
    rw [algHom_inv, AlgHom.comp_apply, ← unitHom_antipode]
    exact hy _

theorem mem_nearOne {k : ℕ} {y : specOver R (LaurentPolynomial R) ⟶ (groupScheme F e).X} :
    y ∈ nearOne F e k ↔ ∀ b, algHom y b - unitHom (e := e) _ b ∈ orderGe (k : ℤ) :=
  Iff.rfl

theorem comp_mem_nearOne {k : ℕ} {y : specOver R (LaurentPolynomial R) ⟶ (groupScheme F e).X}
    (hy : y ∈ nearOne F e k) (g : (groupScheme F e).X ⟶ (groupScheme F e).X) [IsMonHom g] :
    y ≫ g ∈ nearOne F e k := by
  intro b
  have h1 : unitHom (e := e) (LaurentPolynomial R) b =
      algHom ((1 : specOver R (LaurentPolynomial R) ⟶ (groupScheme F e).X) ≫ g) b := by
    rw [MonObj.one_comp]
  rw [h1, algHom_comp_hom, algHom_comp_hom]
  exact hy _

end Filtration

section Weight

open AffineLine GroupTheory.FilteredCyclicCocycle

variable (χ : (Gm (Spec R)).toGrp ⟶ groupScheme F e)

/-- The classifying map of a point over `Spec R`, as an `R`-algebra map `B → R`. -/
def basePointAlgHom (x : Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X) : B →ₐ[R] R where
  __ := (pointRing x).hom
  commutes' r := by
    have h := algebraMap_comp_pointRing x
    rw [Spec.preimage_id] at h
    exact congrArg (fun φ => φ.hom r) h

theorem basePointAlgHom_apply (x : Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X) (b : B) :
    basePointAlgHom x b = pointRing x b :=
  rfl

theorem pointRing_algebraMap (x : Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X) (r : R) :
    pointRing x (algebraMap R B r) = r :=
  (basePointAlgHom x).commutes r

theorem counit_weightCoeff_of_ne (b : B) {n : ℤ} (hn : n ≠ 0) :
    counit e ((coaction χ b).coeff n) = 0 := by
  rw [counit_weightCoeff]
  simp [hn]

theorem counit_weightCoeff_zero (b : B) : counit e ((coaction χ b).coeff 0) = counit e b := by
  rw [counit_weightCoeff]
  simp

/-- The coefficients of the orbit point minus the identity point. -/
theorem coeff_orbitHom_sub (x : Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X) (b : B) (n : ℤ) :
    (algHom (orbitHom χ x) b - unitHom (e := e) _ b).coeff n =
      pointRing x ((coaction χ b).coeff n) - counit e ((coaction χ b).coeff n) := by
  have h1 : unitHom (e := e) (LaurentPolynomial R) = algHom (orbitHom χ 1) := by
    rw [map_one]
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, h1, algHom_orbitHom_coeff,
    algHom_orbitHom_coeff, pointRing_one, Spec.preimage_id]
  rfl

/-- **The weight filtration.** `weightFiltration χ j` consists of the points `x` over `Spec R`
whose classifying map agrees with the counit on the components of weight `≤ j`, that is, whose
orbit point `χ(T) x χ(T)⁻¹` agrees with the identity in degrees `≤ j`. -/
def weightFiltration (j : ℕ) : Subgroup (Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X) :=
  (nearOne F e (j + 1)).comap (orbitHom χ)

theorem mem_weightFiltration {j : ℕ} {x : Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X} :
    x ∈ weightFiltration χ j ↔ ∀ b, ∀ n : ℤ, n ≤ j →
      pointRing x ((coaction χ b).coeff n) = counit e ((coaction χ b).coeff n) := by
  simp only [weightFiltration, Subgroup.mem_comap, mem_nearOne, mem_orderGe, coeff_orbitHom_sub,
    sub_eq_zero, Nat.cast_add, Nat.cast_one, Int.lt_add_one_iff]

/-- The graded quotient map of the weight filtration in degree `j`: the coefficient of degree
`j + 1` of the orbit point minus the identity point. -/
def gradedCoeff (j : ℕ) (x : Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X) : B → R :=
  fun b => (algHom (orbitHom χ x) b - unitHom (e := e) _ b).coeff ((j : ℤ) + 1)

theorem gradedCoeff_apply (j : ℕ) (x : Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X) (b : B) :
    gradedCoeff χ j x b = pointRing x ((coaction χ b).coeff ((j : ℤ) + 1)) := by
  rw [gradedCoeff, coeff_orbitHom_sub, counit_weightCoeff_of_ne χ b (by omega), sub_zero]

theorem weightFiltration_succ_le (j : ℕ) : weightFiltration χ (j + 1) ≤ weightFiltration χ j := by
  intro x hx
  rw [mem_weightFiltration] at hx ⊢
  intro b n hn
  exact hx b n (by push_cast; omega)

theorem gradedCoeff_eq_zero_iff {j : ℕ} {x : Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X}
    (hx : x ∈ weightFiltration χ j) :
    gradedCoeff χ j x = 0 ↔ x ∈ weightFiltration χ (j + 1) := by
  rw [mem_weightFiltration] at hx ⊢
  constructor
  · intro h b n hn
    rcases (show n ≤ j ∨ n = (j : ℤ) + 1 by push_cast at hn; omega) with hn' | rfl
    · exact hx b n hn'
    · have h' := congrFun h b
      rw [gradedCoeff_apply, Pi.zero_apply] at h'
      rw [h', counit_weightCoeff_of_ne χ b (by omega)]
  · intro h
    funext b
    rw [gradedCoeff_apply, Pi.zero_apply, h b _ (by push_cast; omega),
      counit_weightCoeff_of_ne χ b (by omega)]

/-- The graded quotient map is additive on the filtration step. -/
theorem gradedCoeff_mul {j : ℕ} {x y : Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X}
    (hx : x ∈ weightFiltration χ j) (hy : y ∈ weightFiltration χ j) :
    gradedCoeff χ j (x * y) = gradedCoeff χ j x + gradedCoeff χ j y := by
  funext b
  have hJ := algHom_mul_sub_mem (orderGe (((j + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ)))
    (orbitHom χ x) (orbitHom χ y) (fun b c => mul_mem_orderGe (hx b) (hy c)) b
  have h0 := hJ ((j : ℤ) + 1) (by push_cast; omega)
  simp only [gradedCoeff, map_mul, Pi.add_apply]
  rw [← sub_eq_zero, ← h0]
  simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.sub_apply,
    Finsupp.add_apply]
  ring

/-- Conjugation by the point `χ(r)` for a unit `r` of `R`. -/
def unitConj (r : Rˣ) (x : Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X) :
    Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X :=
  (unitPoint (𝟙 (Spec R)) r ≫ χ.hom.hom) * x * (unitPoint (𝟙 (Spec R)) r ≫ χ.hom.hom)⁻¹

/-- Conjugation by `χ(r)` scales the components of weight `n` by `r ^ n`. -/
theorem pointRing_unitConj (r : Rˣ) (x : Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X) (b : B)
    (n : ℤ) :
    pointRing (unitConj χ r x) ((coaction χ b).coeff n) =
      pointRing x ((coaction χ b).coeff n) * ((r ^ n : Rˣ) : R) := by
  rw [unitConj, pointRing_conj, CommRingCat.comp_apply, CommRingCat.comp_apply,
    coaction_coeff_coaction]
  simp only [CommRingCat.hom_ofHom, AddMonoidAlgebra.mapRingHom_single]
  simp only [LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.eval₂_C_mul_T,
    RingHom.id_apply]

theorem unitConj_mem {j : ℕ} {x : Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X}
    (hx : x ∈ weightFiltration χ j) (r : Rˣ) : unitConj χ r x ∈ weightFiltration χ j := by
  rw [mem_weightFiltration] at hx ⊢
  intro b n hn
  rw [pointRing_unitConj, hx b n hn]
  rcases eq_or_ne n 0 with rfl | h
  · simp
  · rw [counit_weightCoeff_of_ne χ b h, zero_mul]

theorem gradedCoeff_unitConj (j : ℕ) (r : Rˣ) (x : Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X) :
    gradedCoeff χ j (unitConj χ r x) = ((r ^ ((j : ℤ) + 1) : Rˣ) : R) • gradedCoeff χ j x := by
  funext b
  rw [Pi.smul_apply, gradedCoeff_apply, gradedCoeff_apply, pointRing_unitConj, smul_eq_mul,
    mul_comm]

/-- The graded quotients are divisible by an integer `m` invertible in `R`. -/
theorem exists_nsmul_gradedCoeff {m : ℕ} (hunit : IsUnit (m : R)) {j : ℕ}
    {x : Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X} (hx : x ∈ weightFiltration χ j) :
    ∃ y ∈ weightFiltration χ j, m • gradedCoeff χ j y = gradedCoeff χ j x := by
  set r : Rˣ := hunit.unit⁻¹
  have hx' := unitConj_mem χ hx r
  refine ⟨unitConj χ r x ^ (m ^ j), pow_mem hx' _, ?_⟩
  rw [map_pow_of_additive (fun a ha b hb => gradedCoeff_mul χ ha hb) hx', gradedCoeff_unitConj]
  have hr : (m : R) * (r : R) = 1 := hunit.mul_val_inv
  have hpow : ((r ^ ((j : ℤ) + 1) : Rˣ) : R) = (r : R) ^ (j + 1) := by
    rw [show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      Units.val_pow_eq_pow_val]
  have key : (m : R) ^ (j + 1) * (r : R) ^ (j + 1) = 1 := by rw [← mul_pow, hr, one_pow]
  funext b
  simp only [Pi.smul_apply]
  simp only [nsmul_eq_mul, smul_eq_mul, hpow]
  push_cast
  linear_combination (gradedCoeff χ j x b) * key

/-- The weight filtration is stable under an endomorphism fixing `χ`. -/
theorem comp_mem_weightFiltration (φ : groupScheme F e ⟶ groupScheme F e) (hχ : χ ≫ φ = χ)
    {j : ℕ} {x : Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X} (hx : x ∈ weightFiltration χ j) :
    x ≫ φ.hom.hom ∈ weightFiltration χ j := by
  change orbitHom χ (x ≫ φ.hom.hom) ∈ nearOne F e (j + 1)
  rw [orbitHom_comp χ φ hχ]
  exact comp_mem_nearOne hx _

/-- For a finitely generated coordinate ring the weight filtration reaches the trivial
subgroup. -/
theorem exists_weightFiltration_eq_bot [Algebra.FiniteType R B] :
    ∃ N, weightFiltration χ N = ⊥ := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := B)
  refine ⟨s.sup fun b => (coaction χ b).coeff.support.sup Int.toNat, ?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_bot]
  rw [mem_weightFiltration] at hx
  have hAlg : basePointAlgHom x =
      basePointAlgHom (1 : Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X) := by
    refine AlgHom.ext_of_adjoin_eq_top hs fun b hb => ?_
    have hb' := sum_coeff_coaction χ b
    calc basePointAlgHom x b
        = basePointAlgHom x ((coaction χ b).coeff.sum fun _ a => a) := by rw [hb']
      _ = basePointAlgHom (1 : Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X)
            ((coaction χ b).coeff.sum fun _ a => a) := by
          rw [map_finsuppSum, map_finsuppSum]
          refine Finsupp.sum_congr fun n hn => ?_
          rw [basePointAlgHom_apply, basePointAlgHom_apply, pointRing_one, Spec.preimage_id,
            hx b n ?_]
          · rfl
          · calc n ≤ (n.toNat : ℤ) := Int.self_le_toNat n
              _ ≤ _ := by
                exact_mod_cast (Finset.le_sup (f := Int.toNat) hn).trans
                  (Finset.le_sup (f := fun b => (coaction χ b).coeff.support.sup Int.toNat) hb)
      _ = basePointAlgHom (1 : Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X) b := by
          rw [hb']
  apply hom_ext_of_pointRing
  ext b
  exact congrArg (fun φ : B →ₐ[R] R => φ b) hAlg

/-- The first step of the weight filtration is the group of `R`-points of `U(χ)`. -/
theorem mem_weightFiltration_zero {x : Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X} :
    x ∈ weightFiltration χ 0 ↔ x ∈ (Dynamic.unipotent χ).carrier (Over.mk (𝟙 (Spec R))) := by
  rw [mem_weightFiltration, mem_unipotent_iff]
  constructor
  · intro h
    refine ⟨fun b n hn => ?_, fun b => ?_⟩
    · rw [h b n (by push_cast; omega), counit_weightCoeff_of_ne χ b (by omega)]
    · rw [map_sub, sub_eq_zero, h b 0 (by simp), counit_weightCoeff_zero, pointRing_algebraMap]
  · rintro ⟨h1, h2⟩ b n hn
    have hn' : n ≤ 0 := by exact_mod_cast hn
    rcases hn'.lt_or_eq with hlt | rfl
    · rw [h1 b n hlt, counit_weightCoeff_of_ne χ b (by omega)]
    · have h := h2 b
      rw [map_sub, sub_eq_zero, pointRing_algebraMap] at h
      rw [h, counit_weightCoeff_zero]

end Weight

section Main

open GroupTheory.FilteredCyclicCocycle

variable (χ : (Gm (Spec R)).toGrp ⟶ groupScheme F e)

/-- Composition with an endomorphism `φ` of the group, as an endomorphism of the group of points
over `Spec R`. -/
def compHom (φ : groupScheme F e ⟶ groupScheme F e) :
    (Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X) →*
      (Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X) where
  toFun x := x ≫ φ.hom.hom
  map_one' := MonObj.one_comp _
  map_mul' _ _ := MonObj.mul_comp _ _ _

theorem compHom_apply (φ : groupScheme F e ⟶ groupScheme F e)
    (x : Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X) : compHom φ x = x ≫ φ.hom.hom :=
  rfl

/-- **Cocycles of a cyclic group in `U(χ)(R)` are coboundaries.** Let `B` be finitely generated
over `R`, let `φ` be an endomorphism of the group with `χ ≫ φ = χ` whose action on the points
over `Spec R` has order dividing `m`, and let `m` be invertible in `R`. Every `a ∈ U(χ)(R)` with
`a φ(a) ⋯ φ^{m-1}(a) = 1` is `b⁻¹ φ(b)` for some `b ∈ U(χ)(R)`. -/
theorem exists_eq_inv_mul_comp [Algebra.FiniteType R B]
    (φ : groupScheme F e ⟶ groupScheme F e) (hχ : χ ≫ φ = χ) (m : ℕ)
    (hm : ∀ x : Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X, (⇑(compHom φ))^[m] x = x)
    (hunit : IsUnit (m : R)) {a : Over.mk (𝟙 (Spec R)) ⟶ (groupScheme F e).X}
    (ha : a ∈ (Dynamic.unipotent χ).carrier (Over.mk (𝟙 (Spec R))))
    (hcoc : partialProd (compHom φ) a m = 1) :
    ∃ b ∈ (Dynamic.unipotent χ).carrier (Over.mk (𝟙 (Spec R))), a = b⁻¹ * (b ≫ φ.hom.hom) := by
  obtain ⟨N, hN⟩ := exists_weightFiltration_eq_bot χ
  have htor : ∀ _ : ℕ, ∀ w : B → R, m • w = 0 → w = 0 := by
    intro _ w hw
    funext b
    have h := congrFun hw b
    rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul] at h
    exact hunit.mul_right_eq_zero.1 h
  obtain ⟨b, hb, hab⟩ := exists_eq_inv_mul_map (W := fun _ => B → R) (compHom φ) m hm
    (weightFiltration χ) (weightFiltration_succ_le χ)
    (fun _ _ hx => comp_mem_weightFiltration χ φ hχ hx) N hN (gradedCoeff χ)
    (fun _ _ hx _ hy => gradedCoeff_mul χ hx hy) (fun _ _ hx => gradedCoeff_eq_zero_iff χ hx)
    (fun _ _ hx => exists_nsmul_gradedCoeff χ hunit hx) htor 0
    ((mem_weightFiltration_zero χ).2 ha) hcoc
  exact ⟨b, (mem_weightFiltration_zero χ).1 hb, hab⟩

end Main

end Langlands.GroupScheme.Corepresented.IntegralWeightFiltration
