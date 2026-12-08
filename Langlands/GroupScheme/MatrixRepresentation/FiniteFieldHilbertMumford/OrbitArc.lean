import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.SpecMatrix
import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.LocalFieldArc
import Langlands.GroupScheme.MatrixRepresentation.SchemeAction
import Langlands.GroupScheme.SchemeActionOrbit

/-! # Local-field points on orbits whose closure contains zero -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Matrix ValuativeRel

namespace Langlands.GroupScheme.MatrixRepresentation

set_option backward.isDefEq.respectTransparency false

section General

variable {R : CommRingCat.{u}} {G : GroupScheme (Spec R)} {n : Type} [Fintype n] [DecidableEq n]

/-- The `j`-th coordinate function on coefficient space. -/
def coefficientCoord (n : Type) (R : CommRingCat.{u}) (j : n) :
    Γ((coefficientSpace n R).left, ⊤) :=
  AffineSpace.coord (Spec R) (ULift.up j)

/-- Along a morphism `y : Y → G`, the coordinates of the orbit morphism of a
constant vector `v` are the matrix of `ρ` along `y` applied to `v`. -/
theorem orbitMap_appTop_coord (ρ : MatrixRepresentation G n) (v : n → R) {Y : Scheme.{u}}
    (y : Y ⟶ G.X.left) (j : n) :
    (y ≫ (ρ.schemeAction.orbitMap (constantCoefficientPoint v)).left).appTop
        (coefficientCoord n R j) =
      (ρ.leftMatrix y *ᵥ fun i => (y ≫ G.X.hom).appTop ((Scheme.ΓSpecIso R).inv (v i))) j := by
  let T : Over (Spec R) := Over.mk (y ≫ G.X.hom)
  let h : T ⟶ G.X := Over.homMk y rfl
  have h1 := ρ.schemeAction.comp_orbitMap (constantCoefficientPoint v) h
  have h2 := congrFun (coefficientCoordinates_act ρ h
    (CartesianMonoidalCategory.toUnit T ≫ constantCoefficientPoint v)) j
  rw [← h1, coefficientCoordinates_constant, pointMatrix_eq_leftMatrix] at h2
  exact h2

omit [Fintype n] [DecidableEq n] in
/-- The coordinates of the zero section of affine space vanish. -/
theorem constantCoefficientPoint_zero_appTop_coord (j : n) :
    (constantCoefficientPoint (R := R) (0 : n → R)).left.appTop (coefficientCoord n R j) =
      0 := by
  have h := congrFun (coefficientCoordinates_constant (𝟙 (Over.mk (𝟙 (Spec R)))) (0 : n → R))
    j
  rw [Category.id_comp] at h
  exact h.trans (map_zero _)

/-- The matrix of `ρ` along a morphism from `Spec A` is invertible, so it kills
only the zero vector. -/
theorem specMatrix_mulVec_eq_zero (ρ : MatrixRepresentation G n) {A : CommRingCat.{u}}
    (y : Spec A ⟶ G.X.left) {u : n → A} (h : ρ.specMatrix y *ᵥ u = 0) : u = 0 := by
  let T : Over (Spec R) := Over.mk (y ≫ G.X.hom)
  let P : Matrix.GeneralLinearGroup n A := Matrix.GeneralLinearGroup.map
    (Scheme.ΓSpecIso A).hom.hom (ρ.pointMatrix T (Over.homMk y rfl))
  have hP : (P : Matrix n n A) = ρ.specMatrix y := by
    change ((ρ.pointMatrix T (Over.homMk y rfl) : Matrix n n Γ(T.left, ⊤))).map _ = _
    rw [pointMatrix_eq_leftMatrix]
    rfl
  calc u = ((P⁻¹ * P : Matrix.GeneralLinearGroup n A) : Matrix n n A) *ᵥ u := by
        rw [inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec]
    _ = 0 := by
        rw [Matrix.GeneralLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hP, h, Matrix.mulVec_zero]

/-- At a point `y : Spec A → G` over `f : R → A`, the orbit coordinates of a
constant vector `v` are the coordinates of `ρ(y) f(v)`. -/
theorem specMatrix_mulVec_eq_orbitMap_appTop (ρ : MatrixRepresentation G n) (v : n → R)
    {A : CommRingCat.{u}} (f : R ⟶ A) (y : Spec A ⟶ G.X.left)
    (hy : y ≫ G.X.hom = Spec.map f) (j : n) :
    (ρ.specMatrix y *ᵥ fun i => f (v i)) j =
      (Scheme.ΓSpecIso A).hom
        ((y ≫ (ρ.schemeAction.orbitMap (constantCoefficientPoint v)).left).appTop
          (coefficientCoord n R j)) := by
  have hs : ∀ i, (Scheme.ΓSpecIso A).hom
      ((y ≫ G.X.hom).appTop ((Scheme.ΓSpecIso R).inv (v i))) = f (v i) := by
    intro i
    rw [hy]
    exact ΓSpecIso_scalarMap f (v i)
  rw [orbitMap_appTop_coord, specMatrix, show (fun i => f (v i)) = fun i =>
    (Scheme.ΓSpecIso A).hom ((y ≫ G.X.hom).appTop ((Scheme.ΓSpecIso R).inv (v i))) from
      funext fun i => (hs i).symm]
  exact (RingHom.map_mulVec (Scheme.ΓSpecIso A).hom.hom _ _ j).symm

omit [Fintype n] [DecidableEq n] in
/-- The coordinates of the point of affine space given by a map out of the
polynomial ring are the images of the variables. -/
theorem ΓSpecIso_SpecIso_inv_appTop_coord {A : CommRingCat.{u}}
    (θ : CommRingCat.of (MvPolynomial (ULift.{u} n) R) ⟶ A) (j : n) :
    (Scheme.ΓSpecIso A).hom ((Spec.map θ ≫ (AffineSpace.SpecIso (ULift.{u} n) R).inv).appTop
      (AffineSpace.coord (Spec R) (ULift.up j))) = θ (MvPolynomial.X (ULift.up j)) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.SpecIso_inv_appTop_coord,
    ← CommRingCat.comp_apply _ (Spec.map θ).appTop, ← Scheme.ΓSpecIso_inv_naturality,
    CommRingCat.comp_apply, ← CommRingCat.comp_apply (Scheme.ΓSpecIso A).inv, Iso.inv_hom_id,
    CommRingCat.id_apply]

omit [Fintype n] [DecidableEq n] in
/-- Morphisms into coefficient space agree when they agree over the base and on
every coordinate. -/
theorem coefficientSpace_hom_ext {X : Scheme.{u}} {f g : X ⟶ (coefficientSpace n R).left}
    (h₁ : f ≫ (coefficientSpace n R).hom = g ≫ (coefficientSpace n R).hom)
    (h₂ : ∀ j : n, f.appTop (coefficientCoord n R j) = g.appTop (coefficientCoord n R j)) :
    f = g :=
  AffineSpace.hom_ext h₁ fun j => h₂ j.down

variable (n) in
/-- Coefficient space over `Spec R` is the spectrum of the polynomial ring. -/
def coefficientSpaceSpecIso (R : CommRingCat.{u}) :
    (coefficientSpace n R).left ≅ Spec (CommRingCat.of (MvPolynomial (ULift.{u} n) R)) :=
  AffineSpace.SpecIso (ULift.{u} n) R

omit [Fintype n] [DecidableEq n] in
theorem coefficientSpaceSpecIso_inv_over :
    (coefficientSpaceSpecIso n R).inv ≫ (coefficientSpace n R).hom =
      Spec.map (CommRingCat.ofHom MvPolynomial.C) :=
  AffineSpace.SpecIso_inv_over R

omit [Fintype n] [DecidableEq n] in
/-- `ΓSpecIso_SpecIso_inv_appTop_coord` for `coefficientSpaceSpecIso`. -/
theorem ΓSpecIso_coefficientSpaceSpecIso_inv_appTop_coord {A : CommRingCat.{u}}
    (θ : CommRingCat.of (MvPolynomial (ULift.{u} n) R) ⟶ A) (j : n) :
    (Scheme.ΓSpecIso A).hom ((Spec.map θ ≫ (coefficientSpaceSpecIso n R).inv).appTop
      (coefficientCoord n R j)) = θ (MvPolynomial.X (ULift.up j)) :=
  ΓSpecIso_SpecIso_inv_appTop_coord θ j

variable (n) in
/-- The map of coefficient spaces along `Spec R₂ → Spec R₁`. -/
def coefficientSpaceMap {R₁ R₂ : CommRingCat.{u}} (f : R₁ ⟶ R₂) :
    (coefficientSpace n R₂).left ⟶ (coefficientSpace n R₁).left :=
  AffineSpace.map (ULift.{u} n) (Spec.map f)

omit [Fintype n] [DecidableEq n] in
theorem coefficientSpaceMap_over {R₁ R₂ : CommRingCat.{u}} (f : R₁ ⟶ R₂) :
    coefficientSpaceMap n f ≫ (coefficientSpace n R₁).hom =
      (coefficientSpace n R₂).hom ≫ Spec.map f :=
  AffineSpace.map_over _

omit [Fintype n] [DecidableEq n] in
theorem coefficientSpaceMap_appTop_coord {R₁ R₂ : CommRingCat.{u}} (f : R₁ ⟶ R₂) (j : n) :
    (coefficientSpaceMap n f).appTop (coefficientCoord n R₁ j) = coefficientCoord n R₂ j :=
  AffineSpace.map_appTop_coord _ _

end General

section Descent

variable {R₀ : CommRingCat.{u}} {G : GroupScheme (Spec R₀)} {n : Type} [Fintype n] [DecidableEq n]

/-- For base changes `R₀ → R₁ → R₂`, the map of affine spaces over
`Spec R₂ → Spec R₁` sends the orbit over `R₂` of a vector defined over `R₀`
into its orbit over `R₁`. -/
theorem orbit_mapsTo_baseChange (ρ : MatrixRepresentation G n) (v : n → R₀)
    {R₁ R₂ : CommRingCat.{u}} (f₁ : R₀ ⟶ R₁) (f₂ : R₀ ⟶ R₂) (f : R₁ ⟶ R₂) (hf : f₁ ≫ f = f₂) :
    Set.MapsTo (coefficientSpaceMap n f)
      ((ρ.baseChange (Spec.map f₂)).schemeAction.orbit
        (constantCoefficientPoint fun i => f₂ (v i)))
      ((ρ.baseChange (Spec.map f₁)).schemeAction.orbit
        (constantCoefficientPoint fun i => f₁ (v i))) := by
  let G₁ := (GroupScheme.baseChange (Spec.map f₁)).obj G
  let G₂ := (GroupScheme.baseChange (Spec.map f₂)).obj G
  let o₁ := (ρ.baseChange (Spec.map f₁)).schemeAction.orbitMap
    (constantCoefficientPoint fun i => f₁ (v i))
  let o₂ := (ρ.baseChange (Spec.map f₂)).schemeAction.orbitMap
    (constantCoefficientPoint fun i => f₂ (v i))
  have hcond : pullback.fst G.X.hom (Spec.map f₂) ≫ G.X.hom =
      (pullback.snd G.X.hom (Spec.map f₂) ≫ Spec.map f) ≫ Spec.map f₁ := by
    rw [pullback.condition, Category.assoc, ← Spec.map_comp, hf]
  let q : G₂.X.left ⟶ G₁.X.left :=
    pullback.lift (pullback.fst G.X.hom (Spec.map f₂))
      (pullback.snd G.X.hom (Spec.map f₂) ≫ Spec.map f) hcond
  have hq : q ≫ G₁.X.hom = G₂.X.hom ≫ Spec.map f := pullback.lift_snd _ _ _
  have hs : ∀ c : R₀, (q ≫ G₁.X.hom).appTop ((Scheme.ΓSpecIso R₁).inv (f₁ c)) =
      (𝟙 G₂.X.left ≫ G₂.X.hom).appTop ((Scheme.ΓSpecIso R₂).inv (f₂ c)) := by
    intro c
    rw [hq, Category.id_comp, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      ← CommRingCat.comp_apply _ (Spec.map f).appTop, ← Scheme.ΓSpecIso_inv_naturality,
      CommRingCat.comp_apply, ← CommRingCat.comp_apply f₁, hf]
  have key : o₂.left ≫ coefficientSpaceMap n f = q ≫ o₁.left := by
    apply coefficientSpace_hom_ext
    · have w₁ := Over.w o₁
      have w₂ := Over.w o₂
      rw [Category.assoc, coefficientSpaceMap_over, ← Category.assoc]
      refine (congrArg (· ≫ Spec.map f) w₂).trans ?_
      refine hq.symm.trans ?_
      rw [Category.assoc]
      exact congrArg (q ≫ ·) w₁.symm
    · intro j
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, coefficientSpaceMap_appTop_coord]
      have e₂ := orbitMap_appTop_coord (ρ.baseChange (Spec.map f₂))
        (fun i => f₂ (v i)) (𝟙 G₂.X.left) j
      have e₁ := orbitMap_appTop_coord (ρ.baseChange (Spec.map f₁))
        (fun i => f₁ (v i)) q j
      rw [Category.id_comp] at e₂
      rw [e₂, e₁, leftMatrix_baseChange, leftMatrix_baseChange, pullback.lift_fst,
        Category.id_comp]
      congr 2
      funext i
      exact (hs (v i)).symm
  rintro _ ⟨p, rfl⟩
  refine ⟨q p, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, key]

omit [Fintype n] [DecidableEq n] in
/-- The map of affine spaces along `Spec R₂ → Spec R₁` preserves the zero section. -/
theorem constantCoefficientPoint_zero_map {R₁ R₂ : CommRingCat.{u}} (f : R₁ ⟶ R₂) :
    (constantCoefficientPoint (R := R₂) (0 : n → R₂)).left ≫ coefficientSpaceMap n f =
      Spec.map f ≫ (constantCoefficientPoint (R := R₁) (0 : n → R₁)).left := by
  apply coefficientSpace_hom_ext
  · have w₁ := Over.w (constantCoefficientPoint (R := R₁) (0 : n → R₁))
    have w₂ := Over.w (constantCoefficientPoint (R := R₂) (0 : n → R₂))
    rw [Category.assoc, coefficientSpaceMap_over, ← Category.assoc, Category.assoc]
    refine (congrArg (· ≫ Spec.map f) w₂).trans ?_
    refine Eq.trans ?_ (congrArg (Spec.map f ≫ ·) w₁.symm)
    change 𝟙 _ ≫ Spec.map f = Spec.map f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  · intro j
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, coefficientSpaceMap_appTop_coord,
      constantCoefficientPoint_zero_appTop_coord]
    exact ((congrArg (Spec.map f).appTop
      (constantCoefficientPoint_zero_appTop_coord (R := R₁) j)).trans (map_zero _)).symm

/-- If zero lies in the closure of the orbit over `R₂` of a vector defined over
`R₀`, then zero lies in the closure of its orbit over an intermediate field `R₁`. -/
theorem zero_mem_closure_orbit_of_baseChange (ρ : MatrixRepresentation G n) (v : n → R₀)
    {L B : Type u} [Field L] [Field B] (f₁ : R₀ ⟶ CommRingCat.of L)
    (f₂ : R₀ ⟶ CommRingCat.of B) (f : L →+* B) (hf : f₁ ≫ CommRingCat.ofHom f = f₂)
    (h : (constantCoefficientPoint (R := CommRingCat.of B) (0 : n → B)).left
        (IsLocalRing.closedPoint B) ∈
      closure ((ρ.baseChange (Spec.map f₂)).schemeAction.orbit
        (constantCoefficientPoint fun i => f₂ (v i)))) :
    (constantCoefficientPoint (R := CommRingCat.of L) (0 : n → L)).left
        (IsLocalRing.closedPoint L) ∈
      closure ((ρ.baseChange (Spec.map f₁)).schemeAction.orbit
        (constantCoefficientPoint fun i => f₁ (v i))) := by
  have h' := map_mem_closure (coefficientSpaceMap n (CommRingCat.ofHom f)).continuous h
    (orbit_mapsTo_baseChange ρ v f₁ f₂ (CommRingCat.ofHom f) hf)
  have e : coefficientSpaceMap n (CommRingCat.ofHom f)
      ((constantCoefficientPoint (R := CommRingCat.of B) (0 : n → B)).left
        (IsLocalRing.closedPoint B)) =
      (constantCoefficientPoint (R := CommRingCat.of L) (0 : n → L)).left
        (IsLocalRing.closedPoint L) := by
    rw [← Scheme.Hom.comp_apply, constantCoefficientPoint_zero_map, Scheme.Hom.comp_apply]
    congr 1
    exact Subsingleton.elim (α := PrimeSpectrum L) _ _
  exact e ▸ h'

end Descent

section Arc

variable {L : Type u} [Field L] [Finite L] {G : GroupScheme (Spec (CommRingCat.of L))}
  [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom] {n : Type} [Fintype n] [DecidableEq n]

/-- Let `G` be of finite type over a finite field `L`, and let `w ≠ 0` be a
vector whose orbit closure contains zero. There are a nonarchimedean local
field `F` whose ring of integers is an `L`-algebra and a point
`x : Spec F → G` over `L` such that every coordinate of `ρ(x) w` lies in the
maximal ideal of `𝒪[F]`. -/
theorem exists_localField_point_of_mem_closure_orbit (ρ : MatrixRepresentation G n)
    (w : n → L) (hw : w ≠ 0)
    (h : (constantCoefficientPoint (R := CommRingCat.of L) (0 : n → L)).left
        (IsLocalRing.closedPoint L) ∈
      closure (ρ.schemeAction.orbit (constantCoefficientPoint (R := CommRingCat.of L) w))) :
    ∃ (F : Type u) (_ : Field F) (_ : ValuativeRel F) (_ : TopologicalSpace F)
      (_ : IsNonarchimedeanLocalField F) (_ : Algebra L 𝒪[F])
      (x : Spec (CommRingCat.of F) ⟶ G.X.left),
      x ≫ G.X.hom = Spec.algebraMap 𝒪[F] F ≫ Spec.algebraMap L 𝒪[F] ∧
      ∀ c, ∃ m ∈ IsLocalRing.maximalIdeal 𝒪[F],
        (ρ.specMatrix x *ᵥ fun j => algebraMap 𝒪[F] F (algebraMap L 𝒪[F] (w j))) c =
          algebraMap 𝒪[F] F m := by
  classical
  let R := CommRingCat.of L
  let C := MvPolynomial (ULift.{u} n) L
  let o := ρ.schemeAction.orbitMap (constantCoefficientPoint (R := R) w)
  let I := coefficientSpaceSpecIso n R
  let g : G.X.left ⟶ Spec (CommRingCat.of C) := o.left ≫ I.hom
  have hgC : g ≫ Spec.map (CommRingCat.ofHom (algebraMap L C)) = G.X.hom := by
    have h1 : I.hom ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C) =
        (coefficientSpace n R).hom := by
      rw [← coefficientSpaceSpecIso_inv_over, Iso.hom_inv_id_assoc]
    rw [MvPolynomial.algebraMap_eq]
    simp only [g, Category.assoc]
    rw [h1]
    exact Over.w o
  have : LocallyOfFiniteType (g ≫ Spec.map (CommRingCat.ofHom (algebraMap L C))) := by
    rw [hgC]
    infer_instance
  have : LocallyOfFiniteType g :=
    locallyOfFiniteType_of_comp g (Spec.map (CommRingCat.ofHom (algebraMap L C)))
  have : CompactSpace G.X.left := QuasiCompact.compactSpace_of_compactSpace G.X.hom
  have : QuasiCompact g := inferInstance
  -- the point `0` of affine space
  let ψ : C →+* L := MvPolynomial.constantCoeff
  have hψ : Function.Surjective ψ := fun c => ⟨MvPolynomial.C c, MvPolynomial.constantCoeff_C _ _⟩
  have hz : (constantCoefficientPoint (R := R) (0 : n → L)).left =
      Spec.map (CommRingCat.ofHom ψ) ≫ I.inv := by
    apply coefficientSpace_hom_ext
    · have hw0 := Over.w (constantCoefficientPoint (R := R) (0 : n → L))
      rw [Category.assoc, coefficientSpaceSpecIso_inv_over, ← Spec.map_comp]
      refine hw0.trans ?_
      change 𝟙 _ = _
      rw [show CommRingCat.ofHom MvPolynomial.C ≫ CommRingCat.ofHom ψ = 𝟙 R from by
        exact CommRingCat.hom_ext (RingHom.ext fun c => MvPolynomial.constantCoeff_C _ c),
        Spec.map_id]
    · intro j
      rw [constantCoefficientPoint_zero_appTop_coord]
      have h3 := ΓSpecIso_coefficientSpaceSpecIso_inv_appTop_coord (R := R)
        (CommRingCat.ofHom ψ) j
      have h4 := congrArg (Scheme.ΓSpecIso R).inv h3
      rw [Iso.hom_inv_id_apply] at h4
      refine Eq.trans ?_ h4.symm
      change 0 = (Scheme.ΓSpecIso R).inv (MvPolynomial.constantCoeff (MvPolynomial.X _))
      rw [MvPolynomial.constantCoeff_X, map_zero]
  let t : PrimeSpectrum C := Spec.map (CommRingCat.ofHom ψ) (IsLocalRing.closedPoint L)
  have htI : t.asIdeal = Ideal.comap ψ (IsLocalRing.maximalIdeal L) := rfl
  have : t.asIdeal.IsMaximal := by
    rw [htI]
    exact Ideal.comap_isMaximal_of_surjective ψ hψ
  have hX : ∀ j : n, MvPolynomial.X (ULift.up j) ∈ t.asIdeal := fun j => by
    rw [htI, Ideal.mem_comap]
    change MvPolynomial.constantCoeff (MvPolynomial.X _) ∈ _
    rw [MvPolynomial.constantCoeff_X]
    exact zero_mem _
  have ht : t ∈ closure (Set.range g.base) := by
    have h' := map_mem_closure I.hom.continuous h (f := I.hom)
      (t := Set.range g.base) (by
        rintro _ ⟨p, rfl⟩
        exact ⟨p, rfl⟩)
    rw [hz, ← Scheme.Hom.comp_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h'
    exact h'
  have ht' : t ∉ Set.range g.base := by
    rintro ⟨p, hp⟩
    apply hw
    let y := G.X.left.fromSpecResidueField p
    obtain ⟨θ, hθ⟩ := Spec.map_surjective (y ≫ g)
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (y ≫ G.X.hom)
    have hyo : y ≫ o.left = Spec.map θ ≫ I.inv := by
      rw [hθ]
      simp only [g, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hθX : ∀ j : n, θ (MvPolynomial.X (ULift.up j)) = 0 := by
      intro j
      have hpt : Spec.map θ (IsLocalRing.closedPoint (G.X.left.residueField p)) = t := by
        rw [hθ, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
        exact hp
      have hmem := hX j
      rw [← hpt] at hmem
      change θ (MvPolynomial.X _) ∈ IsLocalRing.maximalIdeal _ at hmem
      rwa [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at hmem
    have hvec : ρ.specMatrix y *ᵥ (fun i => φ (w i)) = 0 := by
      funext j
      rw [specMatrix_mulVec_eq_orbitMap_appTop ρ w φ y hφ.symm j]
      change (Scheme.ΓSpecIso _).hom ((y ≫ o.left).appTop _) = 0
      rw [hyo, ΓSpecIso_coefficientSpaceSpecIso_inv_appTop_coord (R := R) θ j]
      exact hθX j
    have h0 := specMatrix_mulVec_eq_zero ρ y hvec
    funext i
    apply φ.hom.injective
    rw [Pi.zero_apply, map_zero]
    exact congrFun h0 i
  obtain ⟨F, _, _, _, _, φ, x, hφ, hx⟩ :=
    Langlands.AlgebraicGeometry.exists_localFieldArc_of_mem_closure_range L g t ht ht'
  let _ : Algebra L 𝒪[F] := (φ.comp (algebraMap L C)).toAlgebra
  have hxG : x ≫ G.X.hom = Spec.map (CommRingCat.ofHom
      ((algebraMap 𝒪[F] F).comp (algebraMap L 𝒪[F]))) := by
    rw [← hgC, ← Category.assoc, hx, ← Spec.map_comp]
    rfl
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, x, ?_, ?_⟩
  · rw [hxG, ← Spec.map_comp]
    rfl
  · intro c
    refine ⟨φ (MvPolynomial.X (ULift.up c)), ?_, ?_⟩
    · have hmem : MvPolynomial.X (ULift.up c) ∈ (IsLocalRing.maximalIdeal 𝒪[F]).comap φ := by
        rw [hφ]
        exact hX c
      exact hmem
    · have hxo : x ≫ o.left =
          Spec.map (CommRingCat.ofHom ((algebraMap 𝒪[F] F).comp φ)) ≫ I.inv := by
        rw [← hx]
        simp only [g, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      refine (specMatrix_mulVec_eq_orbitMap_appTop ρ w _ x hxG c).trans ?_
      rw [hxo]
      exact ΓSpecIso_coefficientSpaceSpecIso_inv_appTop_coord _ c

end Arc

end Langlands.GroupScheme.MatrixRepresentation
