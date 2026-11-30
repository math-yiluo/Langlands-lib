import Langlands.GroupScheme.BilinearCoordinateGroup

/-! # Affine group schemes with a bilinear cocycle on `𝔸ⁿ × 𝔸ᵐ`

For a commutative ring `R`, finite index types `ι`, `κ` and coefficients `c : ι → ι → κ → R`,
the points `(a, b) ∈ (ι → A) × (κ → A)` over a commutative `R`-algebra `A` form a group under
`(a, b) * (a', b') = (a + a', b + b' + β(a, a'))`, where `β(a, a')ₖ = ∑ᵢⱼ cᵢⱼₖ aᵢ a'ⱼ`. This
module builds the corresponding affine group scheme over `Spec R`, corepresented by the
polynomial ring `R[xᵢ, yₖ]`, and proves that it is smooth, affine, flat and locally of finite
type over `Spec R`. It generalizes `BilinearCoordinate.groupScheme`, whose central coordinate is
one-dimensional.
-/

noncomputable section

universe u v w

open CategoryTheory Opposite AlgebraicGeometry MvPolynomial

attribute [local instance] CategoryTheory.Hom.group

namespace Langlands.GroupScheme.VectorBilinearCoordinate

/-! ### The algebraic group law -/

section Group

variable {ι κ : Type v} {S : Type w} [CommRing S]

/-- The vector-valued bilinear cocycle `β(a, a')ₖ = ∑ᵢⱼ cᵢⱼₖ aᵢ a'ⱼ`. -/
def form [Fintype ι] (c : ι → ι → κ → S) (a a' : ι → S) : κ → S :=
  fun k => ∑ i, ∑ j, c i j k * a i * a' j

section Form

variable [Fintype ι] (c : ι → ι → κ → S)

theorem form_add_left (a a' a'' : ι → S) :
    form c (a + a') a'' = form c a a'' + form c a' a'' := by
  funext k
  simp only [form, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem form_add_right (a a' a'' : ι → S) :
    form c a (a' + a'') = form c a a' + form c a a'' := by
  funext k
  simp only [form, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem form_neg_left (a a' : ι → S) : form c (-a) a' = -form c a a' := by
  funext k
  simp only [form, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

@[simp] theorem form_zero_left (a : ι → S) : form c 0 a = 0 := by
  funext k
  simp [form]

@[simp] theorem form_zero_right (a : ι → S) : form c a 0 = 0 := by
  funext k
  simp [form]

end Form

/-- Points `(a, b)` of the vector bilinear coordinate group with cocycle coefficients `c`. -/
@[ext] structure Coordinates (c : ι → ι → κ → S) where
  /-- The vector coordinate `a ∈ Sⁱ`. -/
  vec : ι → S
  /-- The central coordinate `b ∈ Sᵏ`. -/
  center : κ → S

namespace Coordinates

variable {c : ι → ι → κ → S}

instance : One (Coordinates c) := ⟨⟨0, 0⟩⟩

@[simp] theorem vec_one : (1 : Coordinates c).vec = 0 := rfl
@[simp] theorem center_one : (1 : Coordinates c).center = 0 := rfl

variable [Fintype ι]

instance : Mul (Coordinates c) :=
  ⟨fun x y => ⟨x.vec + y.vec, x.center + y.center + form c x.vec y.vec⟩⟩

instance : Inv (Coordinates c) := ⟨fun x => ⟨-x.vec, -x.center + form c x.vec x.vec⟩⟩

@[simp] theorem vec_mul (x y : Coordinates c) : (x * y).vec = x.vec + y.vec := rfl
@[simp] theorem center_mul (x y : Coordinates c) :
    (x * y).center = x.center + y.center + form c x.vec y.vec := rfl
@[simp] theorem vec_inv (x : Coordinates c) : x⁻¹.vec = -x.vec := rfl
@[simp] theorem center_inv (x : Coordinates c) :
    x⁻¹.center = -x.center + form c x.vec x.vec := rfl

instance : Group (Coordinates c) where
  mul_assoc x y z := by
    ext k
    · simp [add_assoc]
    · simp only [center_mul, vec_mul, form_add_left, form_add_right, Pi.add_apply]
      ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  inv_mul_cancel x := by
    ext k
    · simp
    · simp only [center_mul, center_inv, vec_inv, form_neg_left, center_one, Pi.add_apply,
        Pi.neg_apply, Pi.zero_apply]
      ring

variable {T : Type*} [CommRing T] {d : ι → ι → κ → T}

/-- A ring map carrying the cocycle coefficients to the cocycle coefficients induces a
homomorphism of vector bilinear coordinate groups. -/
def map (f : S →+* T) (hf : ∀ i j k, f (c i j k) = d i j k) : Coordinates c →* Coordinates d where
  toFun x := ⟨fun i => f (x.vec i), fun k => f (x.center k)⟩
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext k
    · simp
    · simp [form, map_sum, hf]

@[simp] theorem vec_map (f : S →+* T) (hf : ∀ i j k, f (c i j k) = d i j k) (x : Coordinates c)
    (i : ι) : (map f hf x).vec i = f (x.vec i) := rfl

@[simp] theorem center_map (f : S →+* T) (hf : ∀ i j k, f (c i j k) = d i j k)
    (x : Coordinates c) (k : κ) : (map f hf x).center k = f (x.center k) := rfl

end Coordinates

end Group

/-! ### The functor and its corepresentation -/

section Functor

variable (R : CommRingCat.{u}) {ι κ : Type} [Fintype ι] (c : ι → ι → κ → R)

/-- The cocycle coefficients transported to an `R`-algebra. -/
abbrev algebraCoefficients (A : Type*) [CommRing A] [Algebra R A] : ι → ι → κ → A :=
  fun i j k => algebraMap R A (c i j k)

/-- The group-valued functor `A ↦ Coordinates (algebraMap R A ∘ c)`. -/
def functor : CommAlgCat.{u} R ⥤ GrpCat.{u} where
  obj A := GrpCat.of (Coordinates (algebraCoefficients R c A))
  map f := GrpCat.ofHom (Coordinates.map f.hom.toRingHom (fun i j k => f.hom.commutes (c i j k)))
  map_id _ := rfl
  map_comp _ _ := rfl

theorem functor_map_vec {A A' : CommAlgCat.{u} R} (f : A ⟶ A')
    (x : Coordinates (algebraCoefficients R c A)) (i : ι) :
    ((functor R c).map f x).vec i = f.hom (x.vec i) := rfl

theorem functor_map_center {A A' : CommAlgCat.{u} R} (f : A ⟶ A')
    (x : Coordinates (algebraCoefficients R c A)) (k : κ) :
    ((functor R c).map f x).center k = f.hom (x.center k) := rfl

/-- The polynomial ring `R[xᵢ, yₖ]`; the variable `Sum.inl i` is `xᵢ` and `Sum.inr k` is
`yₖ`. -/
abbrev coordinateAlgebra (ι κ : Type) : CommAlgCat.{u} R :=
  CommAlgCat.of R (MvPolynomial (ι ⊕ κ) R)

/-- The point with coordinates `(a, b)`, as a valuation of the variables. -/
def valuation {A : Type*} (a : ι → A) (b : κ → A) : ι ⊕ κ → A := fun o => Sum.elim a b o

/-- The polynomial ring corepresents the vector bilinear coordinate group functor. -/
def corepresentableBy :
    (functor R c ⋙ forget GrpCat).CorepresentableBy (coordinateAlgebra R ι κ) where
  homEquiv :=
    { toFun := fun f => ⟨fun i => f.hom (X (Sum.inl i)), fun k => f.hom (X (Sum.inr k))⟩
      invFun := fun x => CommAlgCat.ofHom (aeval (valuation x.vec x.center))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        apply algHom_ext
        intro o
        cases o <;> simp [valuation]
      right_inv := fun x => by
        apply Coordinates.ext <;> funext <;> simp [valuation] }
  homEquiv_comp _ _ := rfl

theorem corepresentableBy_homEquiv {A : CommAlgCat.{u} R} (f : coordinateAlgebra R ι κ ⟶ A) :
    (corepresentableBy R c).homEquiv f =
      ⟨fun i => f.hom (X (Sum.inl i)), fun k => f.hom (X (Sum.inr k))⟩ := rfl

end Functor

/-! ### The group scheme -/

section Scheme

variable (R : CommRingCat.{u}) {ι κ : Type} [Fintype ι] [Fintype κ] (c : ι → ι → κ → R)

/-- The vector bilinear coordinate group scheme over `Spec R`. -/
abbrev groupScheme : GroupScheme (Spec R) :=
  Corepresented.groupScheme (functor R c) (corepresentableBy R c)

/-- Points over any test scheme `T` are vector bilinear coordinates in `Γ(T)`. -/
def pointsEquiv (T : Over (Spec R)) :
    (T ⟶ (groupScheme R c).X) ≃* Coordinates (algebraCoefficients R c ((algΓ R).obj T).unop) :=
  Corepresented.pointsEquiv (functor R c) (corepresentableBy R c) T

omit [Fintype κ] in
theorem pointsEquiv_naturality {T T' : Over (Spec R)} (a : T' ⟶ T)
    (x : T ⟶ (groupScheme R c).X) :
    pointsEquiv R c T' (a ≫ x) = (functor R c).map ((algΓ R).map a).unop (pointsEquiv R c T x) :=
  Corepresented.pointsEquiv_naturality (functor R c) (corepresentableBy R c) a x

omit [Fintype κ] in
/-- The vector coordinates of points are natural in the test scheme. -/
theorem vec_pointsEquiv_comp {T T' : Over (Spec R)} (a : T' ⟶ T)
    (x : T ⟶ (groupScheme R c).X) (i : ι) :
    (pointsEquiv R c T' (a ≫ x)).vec i = a.left.appTop ((pointsEquiv R c T x).vec i) :=
  congrArg (fun p => Coordinates.vec p i) (pointsEquiv_naturality R c a x)

omit [Fintype κ] in
/-- The central coordinates of points are natural in the test scheme. -/
theorem center_pointsEquiv_comp {T T' : Over (Spec R)} (a : T' ⟶ T)
    (x : T ⟶ (groupScheme R c).X) (l : κ) :
    (pointsEquiv R c T' (a ≫ x)).center l = a.left.appTop ((pointsEquiv R c T x).center l) :=
  congrArg (fun p => Coordinates.center p l) (pointsEquiv_naturality R c a x)

omit [Fintype κ] in
/-- Points are determined by their coordinates. -/
theorem points_ext {T : Over (Spec R)} {x x' : T ⟶ (groupScheme R c).X}
    (hv : ∀ i, (pointsEquiv R c T x).vec i = (pointsEquiv R c T x').vec i)
    (hc : ∀ l, (pointsEquiv R c T x).center l = (pointsEquiv R c T x').center l) : x = x' :=
  (pointsEquiv R c T).injective (Coordinates.ext (funext hv) (funext hc))

omit [Fintype κ] in
theorem groupScheme_hom :
    (groupScheme R c).X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (ι ⊕ κ) R))) := rfl

instance isAffineHom : IsAffineHom (groupScheme R c).X.hom := by
  change IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (ι ⊕ κ) R))))
  infer_instance

theorem smooth : Smooth (groupScheme R c).X.hom := by
  rw [Corepresented.smooth_groupScheme_iff]
  change Algebra.Smooth R (MvPolynomial (ι ⊕ κ) R)
  exact ⟨inferInstance, inferInstance⟩

instance : Smooth (groupScheme R c).X.hom := smooth R c

instance flat : Flat (groupScheme R c).X.hom := by
  change Flat (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (ι ⊕ κ) R))))
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  change (algebraMap R (MvPolynomial (ι ⊕ κ) R)).Flat
  rw [RingHom.flat_algebraMap_iff]
  infer_instance

instance locallyOfFiniteType : LocallyOfFiniteType (groupScheme R c).X.hom := by
  change LocallyOfFiniteType
    (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (ι ⊕ κ) R))))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  change (algebraMap R (MvPolynomial (ι ⊕ κ) R)).FiniteType
  rw [RingHom.finiteType_algebraMap]
  infer_instance

end Scheme

end Langlands.GroupScheme.VectorBilinearCoordinate
