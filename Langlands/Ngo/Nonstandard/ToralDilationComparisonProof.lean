import Langlands.Ngo.Nonstandard.ToralScalarComparisonProof
import Langlands.GroupScheme.AffineGmAction
import Langlands.AlgebraicGeometry.AffinePointGluing

/-! # Dilation equivariance for paired Cartan and characteristic spaces -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open Langlands.Endoscopy.Nonstandard Langlands.GroupScheme
open Langlands.GroupScheme.GmCoordinateAction
open Langlands.AlgebraicGeometry.AffinePoints
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard

universe u i j y z

section Affine

variable {R : CommRingCat.{u}} {B C D E : CommAlgCat.{u} R}

private abbrev affine (B : CommAlgCat.{u} R) := (algSpec R).obj (op B)

private def points (B C : CommAlgCat.{u} R) : (B ⟶ C) ≃ (affine C ⟶ affine B) :=
  (opEquiv (op C) (op B)).symm.trans algSpec.fullyFaithful.homEquiv

private theorem points_comp (x : B ⟶ C) (f : C ⟶ D) :
    points B D (x ≫ f) = points C D f ≫ points B C x :=
  (algSpec R).map_comp f.op x.op

private theorem points_unit (f : C ⟶ D) (a : Cˣ) :
    points C D f ≫ unitPoint a = unitPoint (Units.map f.hom.toRingHom.toMonoidHom a) :=
  (unitPoint_map f a).symm

private theorem cancel_laurent (i : B ⟶ E) (hi : Function.Injective i.hom)
    {x y : affine (laurentAlgebra B) ⟶ affine C}
    (h : points _ _ (coefficientMap i) ≫ x = points _ _ (coefficientMap i) ≫ y) : x = y := by
  obtain ⟨p, rfl⟩ := (points C _).surjective x
  obtain ⟨q, rfl⟩ := (points C _).surjective y
  rw [← points_comp, ← points_comp] at h
  have e := (points C _).injective h
  apply congrArg
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro c
  apply AddMonoidAlgebra.coeff_injective
  ext1 n
  apply hi
  rw [← coefficientMap_coeff, ← coefficientMap_coeff]
  exact congrArg (fun f : C ⟶ laurentAlgebra E => (f.hom c).coeff n) e

variable (s : SchemeAction (Gm (Spec R)).toGrp (affine B))
    (s' : SchemeAction (Gm (Spec R)).toGrp (affine C)) (k : affine B ⟶ affine C)

private theorem affine_ext {X Y : Over (Spec R)} {f g : X ⟶ Y}
    (h : ∀ (D : CommAlgCat.{u} R) (b : affine D ⟶ X), b ≫ f = b ≫ g) : f = g :=
  over_hom_ext (R := R) fun A _ _ b => h (CommAlgCat.of R A) b

private theorem equivariant_of_affine
    (h : ∀ {D : CommAlgCat.{u} R} (a : Dˣ) (x : B ⟶ D),
      s.act (unitPoint a) (points B D x) ≫ k = s'.act (unitPoint a) (points B D x ≫ k))
    {T : Over (Spec R)} (a : T ⟶ (Gm (Spec R)).X) (x : T ⟶ affine B) :
    s.act a x ≫ k = s'.act a (x ≫ k) := by
  refine affine_ext fun D b => ?_
  rw [← Category.assoc, s.naturality, s'.naturality, ← Category.assoc b x]
  obtain ⟨v, hv⟩ : ∃ v : Dˣ, unitPoint (C := D) v = b ≫ a :=
    (Gm.affinePointsEquiv (affine D).hom).symm.surjective _
  obtain ⟨p, hp⟩ := (points B D).surjective (b ≫ x)
  rw [← hv, ← hp]
  exact h v p

/-- For equivariance into an affine target it suffices to test points lifted along
an affine morphism whose map of coordinate rings is injective. -/
private theorem equivariant_of_lifts (i : B ⟶ E) (hi : Function.Injective i.hom)
    (h : ∀ {T : Over (Spec R)} (a : T ⟶ (Gm (Spec R)).X) (x : T ⟶ affine E),
      s.act a (x ≫ points B E i) ≫ k = s'.act a ((x ≫ points B E i) ≫ k))
    {T : Over (Spec R)} (a : T ⟶ (Gm (Spec R)).X) (x : T ⟶ affine B) :
    s.act a x ≫ k = s'.act a (x ≫ k) := by
  have hu : s.act (unitPoint (universal B)) (points B _ (constant B)) ≫ k =
      s'.act (unitPoint (universal B)) (points B _ (constant B) ≫ k) := by
    apply cancel_laurent i hi
    rw [← Category.assoc, s.naturality, s'.naturality, ← Category.assoc _ _ k,
      points_unit, ← points_comp, map_coefficientMap_universal, constant_coefficientMap,
      points_comp]
    exact h _ _
  refine equivariant_of_affine s s' k ?_ a x
  intro D v p
  have he := congrArg (fun f => points _ D (evaluate p v) ≫ f) hu
  rwa [← Category.assoc, s.naturality, s'.naturality, ← Category.assoc _ _ k,
    points_unit, ← points_comp, map_evaluate_universal, constant_evaluate] at he

end Affine

section Toral

variable {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}} {ψ : Isogeny A B}
    {R : Type u} [CommRing R] {t : toralAlgebra R B.X ≃ₐ[R] toralAlgebra R A.X}
    {c : toralInvariants R B.datum ≃ₐ[R] toralInvariants R A.datum}

private theorem dilate_comp (hm : IsUnit (secondIndex ψ : R)) (ht : IdentifiesLinear ψ t)
    {D : Type u} [CommRing D] [Algebra R D] (a : D) (p : toralAlgebra R A.X →ₐ[R] D) :
    (dilateToralPoint a p).comp t.toAlgHom = dilateToralPoint a (p.comp t.toAlgHom) := by
  apply toralAlgHom_ext_of_intersection ψ (by simpa using hm.map (algebraMap R D))
  intro x y hxy
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ht x y hxy, dilateToralPoint_linear]

private theorem cartan_equivariant (hm : IsUnit (secondIndex ψ : R))
    (ht : IdentifiesLinear ψ t) (d₁ : ToralDilation R A.datum) (d₂ : ToralDilation R B.datum)
    {T : Over (Spec (CommRingCat.of R))} (a : T ⟶ (Gm (Spec (CommRingCat.of R))).X)
    (x : T ⟶ toralSpace R A.X) : d₁.spaceAction.act a x ≫ (cartanIso A B t).hom =
      d₂.spaceAction.act a (x ≫ (cartanIso A B t).hom) := by
  let P := CommAlgCat.of (CommRingCat.of R) (toralAlgebra R A.X)
  let Q := CommAlgCat.of (CommRingCat.of R) (toralAlgebra R B.X)
  let f : Q ⟶ P := CommAlgCat.ofHom t.toAlgHom
  refine equivariant_of_affine (B := P) (C := Q) d₁.spaceAction d₂.spaceAction
    (points Q P f) ?_ a x
  intro D v p
  have h₁ : d₁.spaceAction.act (unitPoint v) (points P D p) =
      points P D (CommAlgCat.ofHom (dilateToralPoint v.val p.hom)) := d₁.linear D v p.hom
  erw [h₁, ← points_comp, ← points_comp]
  refine Eq.trans ?_ (d₂.linear D v (p.hom.comp t.toAlgHom)).symm
  apply congrArg (points Q D)
  apply CommAlgCat.hom_ext
  exact dilate_comp hm ht v.val p.hom

private theorem cover_square (hc : RestrictsToInvariants A B t c) :
    toralCover R A.datum ≫ (characteristicIso A B c).hom =
      (cartanIso A B t).hom ≫ toralCover R B.datum := by
  let P := CommAlgCat.of (CommRingCat.of R) (toralAlgebra R A.X)
  let Q := CommAlgCat.of (CommRingCat.of R) (toralAlgebra R B.X)
  let C := CommAlgCat.of (CommRingCat.of R) (toralInvariants R A.datum)
  let D := CommAlgCat.of (CommRingCat.of R) (toralInvariants R B.datum)
  let i : C ⟶ P := CommAlgCat.ofHom (toralInvariants R A.datum).val
  let j : D ⟶ Q := CommAlgCat.ofHom (toralInvariants R B.datum).val
  let f : Q ⟶ P := CommAlgCat.ofHom t.toAlgHom
  let g : D ⟶ C := CommAlgCat.ofHom c.toAlgHom
  have e : g ≫ i = j ≫ f := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    exact hc
  exact (points_comp g i).symm.trans ((congrArg (points D P) e).trans (points_comp j f))

end Toral

/-- Any compatible comparison intertwines both dilation actions on all test schemes. -/
theorem toralDilationComparison {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
    (ψ : Isogeny A B) (R : Type u) [CommRing R] : ToralDilationComparisonStatement ψ R := by
  intro hm t c ht hc d₁ d₂ T a
  refine ⟨cartan_equivariant hm ht d₁ d₂ a, fun x => ?_⟩
  let P := CommAlgCat.of (CommRingCat.of R) (toralAlgebra R A.X)
  let C := CommAlgCat.of (CommRingCat.of R) (toralInvariants R A.datum)
  let D := CommAlgCat.of (CommRingCat.of R) (toralInvariants R B.datum)
  let i : C ⟶ P := CommAlgCat.ofHom (toralInvariants R A.datum).val
  refine equivariant_of_lifts (B := C) (C := D) d₁.baseAction d₂.baseAction
    (characteristicIso A B c).hom i (fun _ _ h => Subtype.ext h) ?_ a x
  intro U b p
  change U ⟶ toralSpace R A.X at p
  change d₁.baseAction.act b (p ≫ toralCover R A.datum) ≫ (characteristicIso A B c).hom =
    d₂.baseAction.act b ((p ≫ toralCover R A.datum) ≫ (characteristicIso A B c).hom)
  rw [← d₁.equivariant, Category.assoc, Category.assoc, cover_square hc,
    ← Category.assoc, ← Category.assoc p, cartan_equivariant hm ht d₁ d₂, d₂.equivariant]

end Langlands.Ngo.Nonstandard
