import Langlands.Endoscopy.Weighted.FacetGeometricPieces
import Langlands.Endoscopy.Weighted.ToralConjugationProof
import Langlands.GroupScheme.Lie.InnerAdjoint
import Langlands.GroupScheme.Lie.WeightSupportGalois
import Langlands.GroupScheme.Lie.RootOrbitCharacterAction
import Langlands.Ngo.ToralCentralizer

/-! # Automorphisms of the geometric group of split coordinates

For a group `G` over a field `k` and its base change to the algebraic closure `kbar`, this
module records how automorphisms of the geometric group act on the points of `G` with
coefficients in `kbar`-algebras: composition, inner automorphisms, and Galois conjugation
(base change along `Spec σ` read through the canonical descent identification), which on
points is `x ↦ σ (α (σ⁻¹ x))`. For split coordinates it adds the Galois action on the
points of the split torus and on the coordinates, and the separation of torus points by
characters. -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard Opposite
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 40000

variable {k : Type r} [Field k]

local notation "kbar" => AlgebraicClosure k
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k kbar)) G

local instance automorphismsAffineBaseChange {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] : IsAffineHom (extG G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k kbar))
  infer_instance

namespace GeometricAut

section Descent

open _root_.CategoryTheory.Limits

variable {B S : Scheme.{r}} (b : S ⟶ B) (a : S ⟶ S) (ha : a ≫ b = b) (G : GroupScheme B)

/-- The first projection of the base change of `G` along `b`, with the base change as
source. -/
abbrev fstB : ((GroupScheme.baseChange b).obj G).X.left ⟶ G.X.left := pullback.fst G.X.hom b

/-- The second projection of the base change of `G` along `b`, with the base change as
source. -/
abbrev sndB : ((GroupScheme.baseChange b).obj G).X.left ⟶ S := pullback.snd G.X.hom b

/-- The first projection of the base change along `a` of the base change along `b`. -/
abbrev fstA : ((GroupScheme.baseChange a).obj ((GroupScheme.baseChange b).obj G)).X.left ⟶
    ((GroupScheme.baseChange b).obj G).X.left :=
  pullback.fst (pullback.snd G.X.hom b) a

/-- The second projection of the base change along `a` of the base change along `b`. -/
abbrev sndA : ((GroupScheme.baseChange a).obj ((GroupScheme.baseChange b).obj G)).X.left ⟶ S :=
  pullback.snd (pullback.snd G.X.hom b) a

/-- The descent identification `a^* b^* G ≅ b^* G` on underlying schemes. -/
abbrev descHom : ((GroupScheme.baseChange a).obj ((GroupScheme.baseChange b).obj G)).X.left ⟶
    ((GroupScheme.baseChange b).obj G).X.left :=
  (descentBaseChangeIso b a ha G).hom.hom.hom.left

/-- The inverse descent identification on underlying schemes. -/
abbrev descInv : ((GroupScheme.baseChange b).obj G).X.left ⟶
    ((GroupScheme.baseChange a).obj ((GroupScheme.baseChange b).obj G)).X.left :=
  (descentBaseChangeIso b a ha G).inv.hom.hom.left

theorem baseChange_hom_ext {W : Scheme.{r}} {f g : W ⟶ ((GroupScheme.baseChange b).obj G).X.left}
    (h₀ : f ≫ fstB b G = g ≫ fstB b G) (h₁ : f ≫ sndB b G = g ≫ sndB b G) : f = g :=
  pullback.hom_ext h₀ h₁

theorem descInv_descHom : descInv b a ha G ≫ descHom b a ha G = 𝟙 _ :=
  congrArg (fun f => f.hom.hom.left) (descentBaseChangeIso b a ha G).inv_hom_id

theorem descHom_fstB : descHom b a ha G ≫ fstB b G = fstA b a G ≫ fstB b G :=
  descentBaseChangeIso_hom_fst b a ha G

theorem descInv_sndA : descInv b a ha G ≫ sndA b a G = sndB b G :=
  Over.w (descentBaseChangeIso b a ha G).inv.hom.hom

theorem fstA_sndB : fstA b a G ≫ sndB b G = sndA b a G ≫ a :=
  pullback.condition

theorem baseChangeMap_fstA
    (α : (GroupScheme.baseChange b).obj G ⟶ (GroupScheme.baseChange b).obj G) :
    ((GroupScheme.baseChange a).map α).hom.hom.left ≫ fstA b a G =
      fstA b a G ≫ α.hom.hom.left :=
  pullback.lift_fst _ _ _

/-- The transport of an endomorphism `α` of `b^* G` along an endomorphism `a` of the base
with `a ≫ b = b`: the base change of `α` along `a`, read on `b^* G` through the descent
identification `a^* b^* G ≅ b^* G`. -/
def transportHom (α : (GroupScheme.baseChange b).obj G ⟶ (GroupScheme.baseChange b).obj G) :
    (GroupScheme.baseChange b).obj G ⟶ (GroupScheme.baseChange b).obj G :=
  (descentBaseChangeIso b a ha G).inv ≫ (GroupScheme.baseChange a).map α ≫
    (descentBaseChangeIso b a ha G).hom

/-- The scheme endomorphism of `b^* G` covering `a`: it fixes the first projection to `G` and
moves the second projection by `a`. It is an automorphism when `a` is. -/
def twistMap :
    ((GroupScheme.baseChange b).obj G).X.left ⟶ ((GroupScheme.baseChange b).obj G).X.left :=
  descInv b a ha G ≫ fstA b a G

theorem twistMap_fst : twistMap b a ha G ≫ fstB b G = fstB b G := by
  rw [twistMap, Category.assoc, ← descHom_fstB b a ha G, ← Category.assoc, descInv_descHom,
    Category.id_comp]

theorem twistMap_snd : twistMap b a ha G ≫ sndB b G = sndB b G ≫ a := by
  rw [twistMap, Category.assoc, fstA_sndB, ← Category.assoc, descInv_sndA]

theorem transportHom_left
    (α : (GroupScheme.baseChange b).obj G ⟶ (GroupScheme.baseChange b).obj G) :
    (transportHom b a ha G α).hom.hom.left =
      descInv b a ha G ≫ ((GroupScheme.baseChange a).map α).hom.hom.left ≫ descHom b a ha G :=
  rfl

/-- On underlying schemes, followed by the projection to `G`, the transport of `α` is `α`
after the twist covering `a`. -/
theorem transportHom_left_fst
    (α : (GroupScheme.baseChange b).obj G ⟶ (GroupScheme.baseChange b).obj G) :
    (transportHom b a ha G α).hom.hom.left ≫ fstB b G =
      twistMap b a ha G ≫ α.hom.hom.left ≫ fstB b G := by
  rw [transportHom_left, Category.assoc, Category.assoc, descHom_fstB,
    ← Category.assoc _ (fstA b a G), baseChangeMap_fstA, twistMap, Category.assoc,
    Category.assoc]

end Descent

variable {K : Type r} [Field K] [Algebra k K] (G : GroupScheme (Spec (CommRingCat.of k)))

local notation "extK" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G

/-- An endomorphism `α` of the base change of `G` to `K` acting on the points of `G` with
coefficients in a `K`-algebra `A`, through the comparison of the points of the base change
with the points of `G`. -/
def points (α : (extK G) ⟶ (extK G)) (A : Type r) [CommRing A] [Algebra k A]
    [Algebra K A] [IsScalarTower k K A] (x : Lie.AffinePoints G A) :
    Lie.AffinePoints G A :=
  Lie.affineBaseChangeEquiv k K G A
    ((Lie.affineBaseChangeEquiv k K G A).symm x ≫ α.hom.hom)

variable {A : Type r} [CommRing A] [Algebra k A] [Algebra K A] [IsScalarTower k K A]
  {A' : Type r} [CommRing A'] [Algebra k A'] [Algebra K A'] [IsScalarTower k K A']

theorem points_comp (α β : (extK G) ⟶ (extK G)) (x : Lie.AffinePoints G A) :
    points G (α ≫ β) A x = points G β A (points G α A x) := by
  simp only [points, MulEquiv.symm_apply_apply, Grp.comp_hom_hom, Category.assoc]

theorem points_id (x : Lie.AffinePoints G A) : points G (𝟙 (extK G)) A x = x := by
  simp only [points, Grp.id_hom_hom, Category.comp_id, MulEquiv.apply_symm_apply]

theorem points_apply (α : (extK G) ⟶ (extK G)) (z : Lie.AffinePoints (extK G) A) :
    points G α A (Lie.affineBaseChangeEquiv k K G A z) =
      Lie.affineBaseChangeEquiv k K G A (z ≫ α.hom.hom) := by
  rw [points, MulEquiv.symm_apply_apply]

variable (A) in
theorem affineBaseChangeEquiv_left_fstB (z : Lie.AffinePoints (extK G) A) :
    (Lie.affineBaseChangeEquiv k K G A z).left = z.left ≫ fstB (algebraBaseMap k K) G :=
  Lie.affineBaseChangeEquiv_left k K G A z

omit [IsScalarTower k K A] [IsScalarTower k K A'] in
/-- The spectrum map of a coefficient map, between the spectra viewed over `K`. -/
def specMap (f : A →ₐ[k] A') :
    ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K A'))).left ⟶
      ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K A))).left :=
  Spec.map (CommRingCat.ofHom f.toRingHom)

omit [IsScalarTower k K A'] in
theorem affineMap_affineBaseChangeEquiv_left (f : A →ₐ[k] A')
    (z : Lie.AffinePoints (extK G) A) :
    (Lie.affineMap G f (Lie.affineBaseChangeEquiv k K G A z)).left =
      specMap f ≫ z.left ≫ fstB (algebraBaseMap k K) G := by
  rw [Lie.affineMap_apply, Over.comp_left, affineBaseChangeEquiv_left_fstB]
  rfl

variable (σ : K ≃ₐ[k] K)

omit [IsScalarTower k K A] [IsScalarTower k K A'] in
theorem algSpec_hom_specMap (f : A →ₐ[k] A')
    (hf : ∀ c : K, f (algebraMap K A c) = algebraMap K A' (σ.symm c)) :
    ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K A'))).hom =
      specMap f ≫ ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K A))).hom ≫
        galoisBaseMap k K σ := by
  change Spec.map (CommRingCat.ofHom (algebraMap K A')) =
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)) ≫
      Spec.map (CommRingCat.ofHom σ.toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  refine congrArg Spec.map ?_
  ext c
  change algebraMap K A' c = f (algebraMap K A (σ c))
  rw [hf, AlgEquiv.symm_apply_apply]

omit [IsScalarTower k K A] [IsScalarTower k K A'] in
/-- A `k`-algebra map which is `σ⁻¹`-semilinear over `K`, read as a `K`-algebra map out of
the test algebra twisted by `σ`. -/
def twistedTestMap (f : A →ₐ[k] A')
    (hf : ∀ c : K, f (algebraMap K A c) = algebraMap K A' (σ.symm c)) :
    Lie.GaloisTestAlgebra σ A →ₐ[K] A' where
  toRingHom := (f.toRingHom : A →+* A')
  commutes' c := by
    change f (algebraMap K A (σ c)) = algebraMap K A' c
    rw [hf, AlgEquiv.symm_apply_apply]

/-- The twisted test point, mapped by a semilinear coefficient map, is the image of the
original point under that coefficient map. -/
theorem affineMap_galoisTestPoint (f : A →ₐ[k] A')
    (hf : ∀ c : K, f (algebraMap K A c) = algebraMap K A' (σ.symm c))
    (y : Lie.AffinePoints (extK G) A) :
    Lie.affineMap (extK G) (twistedTestMap σ f hf) (Lie.galoisTestPoint k K σ A G y) =
      (Lie.affineBaseChangeEquiv k K G A').symm
        (Lie.affineMap G f (Lie.affineBaseChangeEquiv k K G A y)) := by
  apply (Lie.affineBaseChangeEquiv k K G A').injective
  rw [Lie.affineBaseChangeEquiv_naturality, Lie.affineBaseChangeEquiv_galoisTestPoint,
    MulEquiv.apply_symm_apply]
  rfl

/-- The Galois conjugate of an endomorphism `α` of the base change of `G` to `K`: the base
change of `α` along `Spec σ`, read on the base change through the canonical descent
identification. -/
def galoisConj (α : (extK G) ⟶ (extK G)) : (extK G) ⟶ (extK G) :=
  transportHom (algebraBaseMap k K) (galoisBaseMap k K σ) (galoisBaseMap_over k K σ) G α

/-- The Galois conjugate intertwines with semilinear coefficient maps: for a
`σ⁻¹`-semilinear coefficient map `f`, applying `f` after the conjugate is applying `α` after
`f`. When the induced map on points is bijective, as for `f = σ⁻¹` on `K`-points, the
conjugate thus acts as `σ α σ⁻¹`. -/
theorem points_galoisConj (α : (extK G) ⟶ (extK G)) (f : A →ₐ[k] A')
    (hf : ∀ c : K, f (algebraMap K A c) = algebraMap K A' (σ.symm c))
    (x : Lie.AffinePoints G A) :
    points G α A' (Lie.affineMap G f x) =
      Lie.affineMap G f (points G (galoisConj G σ α) A x) := by
  obtain ⟨y, rfl⟩ := (Lie.affineBaseChangeEquiv k K G A).surjective x
  obtain ⟨y', hy'⟩ := (Lie.affineBaseChangeEquiv k K G A').surjective
    (Lie.affineMap G f (Lie.affineBaseChangeEquiv k K G A y))
  rw [← hy', points_apply, points_apply]
  have hw := affineMap_affineBaseChangeEquiv_left G f y
  have hw' := affineBaseChangeEquiv_left_fstB G A' y'
  rw [hy'] at hw'
  have e1 : y.left ≫ sndB (algebraBaseMap k K) G =
      ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K A))).hom := Over.w y
  have e2 : y'.left ≫ sndB (algebraBaseMap k K) G =
      ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K A'))).hom := Over.w y'
  have hyy : specMap f ≫ y.left ≫
      twistMap (algebraBaseMap k K) (galoisBaseMap k K σ) (galoisBaseMap_over k K σ) G =
        y'.left := by
    apply baseChange_hom_ext
    · rw [Category.assoc, Category.assoc, twistMap_fst]
      exact hw.symm.trans hw'
    · rw [Category.assoc, Category.assoc, twistMap_snd, ← Category.assoc y.left, e1, e2]
      exact (algSpec_hom_specMap σ f hf).symm
  apply Over.OverMorphism.ext
  rw [affineMap_affineBaseChangeEquiv_left, affineBaseChangeEquiv_left_fstB, Over.comp_left,
    Over.comp_left, Category.assoc, Category.assoc, galoisConj, transportHom_left_fst, ← hyy]
  simp only [Category.assoc]

/-- The Galois conjugate of an automorphism of the base change of `G` to `K`. -/
def galoisConjAut (α : Aut (extK G)) : Aut (extK G) :=
  Aut.of ((descentBaseChangeIso (algebraBaseMap k K) (galoisBaseMap k K σ)
      (galoisBaseMap_over k K σ) G).symm ≪≫
    (GroupScheme.baseChange (galoisBaseMap k K σ)).mapIso α.asIso ≪≫
      descentBaseChangeIso (algebraBaseMap k K) (galoisBaseMap k K σ)
        (galoisBaseMap_over k K σ) G)

theorem galoisConjAut_hom (α : Aut (extK G)) :
    (galoisConjAut G σ α).asIso.hom = galoisConj G σ α.asIso.hom := rfl

/-- The coefficientwise action of a `k`-automorphism of `K` on the dual numbers over `K`. -/
abbrev dualMap (τ : K ≃ₐ[k] K) :=
  GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of k) τ.toAlgHom

omit [Algebra K A] [IsScalarTower k K A] in
/-- Coefficient maps `f` and `g` with `f ∘ g = id` act on points with `f ∘ g = id`. -/
theorem affineMap_affineMap_of_leftInverse (f g : A →ₐ[k] A) (hfg : Function.LeftInverse f g)
    (x : Lie.AffinePoints G A) :
    Lie.affineMap G f (Lie.affineMap G g x) = x := by
  rw [← Lie.affineMap_comp]
  have e : f.comp g = AlgHom.id k A := AlgHom.ext hfg
  rw [e, Lie.affineMap_id]

/-- The Galois conjugate acts as `σ α σ⁻¹` through a coefficient map `g` whose inverse `f`
on points is `σ⁻¹`-semilinear over `K`. -/
theorem points_galoisConj_of_inverse (α : (extK G) ⟶ (extK G)) (f g : A →ₐ[k] A)
    (hf : ∀ c : K, f (algebraMap K A c) = algebraMap K A (σ.symm c))
    (hfg : ∀ x : Lie.AffinePoints G A, Lie.affineMap G f (Lie.affineMap G g x) = x)
    (hgf : ∀ x : Lie.AffinePoints G A, Lie.affineMap G g (Lie.affineMap G f x) = x)
    (x : Lie.AffinePoints G A) :
    points G (galoisConj G σ α) A (Lie.affineMap G g x) =
      Lie.affineMap G g (points G α A x) := by
  have h := points_galoisConj G σ α f hf (Lie.affineMap G g x)
  rw [hfg] at h
  rw [h, hgf]

end GeometricAut

/-- The geometric points of a split torus are determined by the values of the characters. -/
theorem eq_of_characterValue_eq {K : Type r} [Field K]
    {T : CommGroupScheme (Spec (CommRingCat.of K))} (hT : IsSplitTorus T.toGrp)
    {B : Type r} [CommRing B] [Algebra K B] {h h' : Lie.AffinePoints T.toGrp B}
    (hc : ∀ χ : characterLattice T, Lie.characterValue χ h = Lie.characterValue χ h') :
    h = h' := by
  obtain ⟨I, hI, ⟨e⟩⟩ := hT
  let eC : T ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of K)) I :=
    CommGroupScheme.isoOfGroupIso e
  have key : h ≫ e.hom.hom.hom = h' ≫ e.hom.hom.hom := by
    apply (splitTorus.pointsEquiv I _).injective
    funext a
    rw [← splitTorus.comp_proj, ← splitTorus.comp_proj]
    have hχ := hc (eC.hom ≫ splitTorus.proj _ I a)
    unfold Lie.characterValue at hχ
    have hχ' := (Gm.affinePointsEquiv _).injective hχ
    rw [comp_groupHom_comp, comp_groupHom_comp] at hχ'
    exact congrArg (Gm.pointsEquiv _ _) hχ'
  have h1 : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ :=
    congrArg (fun f => f.hom.hom) e.hom_inv_id
  calc h = (h ≫ e.hom.hom.hom) ≫ e.inv.hom.hom := by rw [Category.assoc, h1, Category.comp_id]
    _ = (h' ≫ e.hom.hom.hom) ≫ e.inv.hom.hom := by rw [key]
    _ = h' := by rw [Category.assoc, h1, Category.comp_id]

namespace SplitChart

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} (S : SplitChart R k)

local instance automorphismsRootsFinite : Fintype R := Fintype.ofFinite R

/-- The action of an automorphism on geometric points, unfolded. -/
theorem autPoints_eq (α : Aut (extG S.G)) (x : GeometricLie.Points kbar S.G) :
    S.autPoints α x = GeometricAut.points S.G α.asIso.hom kbar x := rfl

/-- The action of an automorphism on the geometric Lie kernel, on underlying dual-number
points. -/
theorem autLie_val (α : Aut (extG S.G)) (X : Additive (lieKernel S.G kbar)) :
    (S.autLie α X).toMul.val =
      GeometricAut.points S.G α.asIso.hom (DualNumber kbar) X.toMul.val := rfl

/-- The action on geometric points is multiplicative. -/
theorem autPoints_mul (α β : Aut (extG S.G)) (x : GeometricLie.Points kbar S.G) :
    S.autPoints (α * β) x = S.autPoints α (S.autPoints β x) :=
  GeometricAut.points_comp S.G β.asIso.hom α.asIso.hom x

theorem autPoints_one (x : GeometricLie.Points kbar S.G) : S.autPoints 1 x = x :=
  GeometricAut.points_id S.G x

/-- A power of an automorphism acts on geometric points by iteration. -/
theorem autPoints_pow (α : Aut (extG S.G)) (n : ℕ) (x : GeometricLie.Points kbar S.G) :
    S.autPoints (α ^ n) x = (S.autPoints α)^[n] x := by
  induction n generalizing x with
  | zero => rw [pow_zero, Function.iterate_zero_apply]; exact S.autPoints_one x
  | succ n ih => rw [pow_succ, autPoints_mul, ih, Function.iterate_succ_apply]

/-- The action on the geometric Lie kernel is multiplicative. -/
theorem autLie_mul (α β : Aut (extG S.G)) (X : Additive (lieKernel S.G kbar)) :
    S.autLie (α * β) X = S.autLie α (S.autLie β X) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [autLie_val, autLie_val, autLie_val]
  exact GeometricAut.points_comp S.G β.asIso.hom α.asIso.hom _

theorem autLie_one (X : Additive (lieKernel S.G kbar)) : S.autLie 1 X = X := by
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [autLie_val]
  exact GeometricAut.points_id S.G _

/-- A power of an automorphism acts on the geometric Lie kernel by iteration. -/
theorem autLie_pow (α : Aut (extG S.G)) (n : ℕ) (X : Additive (lieKernel S.G kbar)) :
    S.autLie (α ^ n) X = (S.autLie α)^[n] X := by
  induction n generalizing X with
  | zero => rw [pow_zero, Function.iterate_zero_apply]; exact S.autLie_one X
  | succ n ih => rw [pow_succ, autLie_mul, ih, Function.iterate_succ_apply]

/-- The inner automorphism of the geometric group given by a geometric point. -/
def innerAut (g : GeometricLie.Points kbar S.G) : Aut (extG S.G) :=
  Aut.of ((extG S.G).innerIso (GeometricLie.sectionOver kbar g))

/-- The inner automorphism of `g` acts on geometric points by conjugation. -/
theorem autPoints_innerAut (g x : GeometricLie.Points kbar S.G) :
    S.autPoints (S.innerAut g) x = g * x * g⁻¹ := by
  change Lie.affineBaseChangeEquiv k kbar S.G kbar
    ((Lie.affineBaseChangeEquiv k kbar S.G kbar).symm x ≫
      ((extG S.G).innerIso (GeometricLie.sectionOver kbar g)).hom.hom.hom) = _
  rw [comp_innerIso_hom, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply,
    GeometricLie.affineBaseChangeEquiv_constantPoint_sectionOver]

/-- The inner automorphism of `g` acts on the geometric Lie kernel by the adjoint action. -/
theorem autLie_innerAut (g : GeometricLie.Points kbar S.G) (X : Additive (lieKernel S.G kbar)) :
    S.autLie (S.innerAut g) X = adjoint S.G kbar g X := by
  change Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar
    (Lie.targetMapLinear ((extG S.G).innerIso (GeometricLie.sectionOver kbar g)).hom kbar
      ((Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).symm X)) = _
  rw [Lie.targetMapLinear_innerIso, Lie.kernelBaseChangeLinearEquiv_adjoint,
    LinearEquiv.apply_symm_apply,
    GeometricLie.affineBaseChangeEquiv_constantPoint_sectionOver]

/-- Applying `σ` and then `σ⁻¹` to a geometric point gives it back. -/
theorem affineMap_symm_affineMap (σ : Gal(kbar/k)) (x : GeometricLie.Points kbar S.G) :
    Lie.affineMap S.G σ.symm.toAlgHom (Lie.affineMap S.G σ.toAlgHom x) = x := by
  rw [← Lie.affineMap_comp]
  have he : σ.symm.toAlgHom.comp σ.toAlgHom = AlgHom.id k kbar := by
    ext c; exact σ.symm_apply_apply c
  rw [he, Lie.affineMap_id]

/-- Applying `σ⁻¹` and then `σ` to a geometric point gives it back. -/
theorem affineMap_affineMap_symm (σ : Gal(kbar/k)) (x : GeometricLie.Points kbar S.G) :
    Lie.affineMap S.G σ.toAlgHom (Lie.affineMap S.G σ.symm.toAlgHom x) = x := by
  rw [← Lie.affineMap_comp]
  have he : σ.toAlgHom.comp σ.symm.toAlgHom = AlgHom.id k kbar := by
    ext c; exact σ.apply_symm_apply c
  rw [he, Lie.affineMap_id]

/-- The Galois action on geometric points is the base-change map of `σ`. -/
theorem smul_points_eq (σ : Gal(kbar/k)) (x : GeometricLie.Points kbar S.G) :
    σ • x = Lie.affineMap S.G σ.toAlgHom x := rfl

/-- `σ⁻¹` commutes with the structure map `kbar → kbar` used for geometric points. -/
theorem galoisSymm_algebraMap (σ : Gal(kbar/k)) (c : kbar) :
    σ.symm.toAlgHom (algebraMap kbar kbar c) = algebraMap kbar kbar (σ.symm c) := rfl

/-- `GeometricAut.points_galoisConj` specialized to `σ⁻¹` on geometric points. -/
theorem points_galoisConj_symm (σ : Gal(kbar/k)) (α : Aut (extG S.G))
    (x : GeometricLie.Points kbar S.G) :
    GeometricAut.points S.G α.asIso.hom kbar (Lie.affineMap S.G σ.symm.toAlgHom x) =
      Lie.affineMap S.G σ.symm.toAlgHom
        (GeometricAut.points S.G (GeometricAut.galoisConj S.G σ α.asIso.hom) kbar x) :=
  GeometricAut.points_galoisConj S.G σ α.asIso.hom σ.symm.toAlgHom (galoisSymm_algebraMap σ) x

/-- The Galois conjugate `σ α σ⁻¹` carries `σ • x` to `σ • α x`, written with base-change
maps. -/
theorem points_galoisConj_smul (σ : Gal(kbar/k)) (α : Aut (extG S.G))
    (x : GeometricLie.Points kbar S.G) :
    GeometricAut.points S.G (GeometricAut.galoisConj S.G σ α.asIso.hom) kbar
        (Lie.affineMap S.G σ.toAlgHom x) =
      Lie.affineMap S.G σ.toAlgHom (GeometricAut.points S.G α.asIso.hom kbar x) := by
  have h := S.points_galoisConj_symm σ α (Lie.affineMap S.G σ.toAlgHom x)
  rw [affineMap_symm_affineMap] at h
  rw [h, affineMap_affineMap_symm]

/-- The Galois conjugate of an automorphism acts on geometric points as `σ α σ⁻¹`. -/
theorem autPoints_galoisConjAut (σ : Gal(kbar/k)) (α : Aut (extG S.G))
    (x : GeometricLie.Points kbar S.G) :
    S.autPoints (GeometricAut.galoisConjAut S.G σ α) (σ • x) = σ • S.autPoints α x := by
  rw [autPoints_eq, autPoints_eq, GeometricAut.galoisConjAut_hom, smul_points_eq,
    smul_points_eq]
  exact S.points_galoisConj_smul σ α x

/-- The Galois action on the geometric Lie kernel is the base-change map of `σ` on dual
numbers. -/
theorem smul_lieKernel_val (σ : Gal(kbar/k)) (X : Additive (lieKernel S.G kbar)) :
    (σ • X).toMul.val = Lie.affineMap S.G (GeometricAut.dualMap σ) X.toMul.val := rfl

/-- The Galois conjugate of an automorphism acts on the geometric Lie algebra as
`σ α σ⁻¹`. -/
theorem autLie_galoisConjAut (σ : Gal(kbar/k)) (α : Aut (extG S.G))
    (X : Additive (lieKernel S.G kbar)) :
    S.autLie (GeometricAut.galoisConjAut S.G σ α) (σ • X) = σ • S.autLie α X := by
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [autLie_val, smul_lieKernel_val, smul_lieKernel_val, autLie_val,
    GeometricAut.galoisConjAut_hom]
  refine GeometricAut.points_galoisConj_of_inverse S.G σ α.asIso.hom ?f _ ?hf ?hfg ?hgf _
  case f => exact GeometricAut.dualMap σ.symm
  case hf =>
    intro c
    apply TrivSqZeroExt.ext
    · rfl
    · exact map_zero σ.symm
  case hfg =>
    intro y
    apply GeometricAut.affineMap_affineMap_of_leftInverse
    intro z
    exact TrivSqZeroExt.ext (σ.symm_apply_apply z.fst) (σ.symm_apply_apply z.snd)
  case hgf =>
    intro y
    apply GeometricAut.affineMap_affineMap_of_leftInverse
    intro z
    exact TrivSqZeroExt.ext (σ.apply_symm_apply z.fst) (σ.apply_symm_apply z.snd)

/-- The Galois action on the geometric points of the split torus, through the torus over
`k`. -/
def torusGalois (σ : Gal(kbar/k))
    (h : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar) :
    Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar :=
  (Lie.affineBaseChangeEquiv k kbar S.p.torus.toGrp kbar).symm
    (Lie.affineMap S.p.torus.toGrp σ.toAlgHom
      (Lie.affineBaseChangeEquiv k kbar S.p.torus.toGrp kbar h))

/-- The Galois action on the geometric point of a torus point. -/
theorem smul_point (σ : Gal(kbar/k)) (h : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar) :
    σ • S.point h = S.point (S.torusGalois σ h) := by
  change Lie.affineMap S.G σ.toAlgHom
      (Lie.affineBaseChangeEquiv k kbar S.G kbar
        (h ≫ ((GroupScheme.baseChange (algebraBaseMap k kbar)).map S.p.inclusion).hom.hom)) =
    Lie.affineBaseChangeEquiv k kbar S.G kbar
      (S.torusGalois σ h ≫
        ((GroupScheme.baseChange (algebraBaseMap k kbar)).map S.p.inclusion).hom.hom)
  rw [affineBaseChangeEquiv_comp_baseChange, affineBaseChangeEquiv_comp_baseChange, torusGalois,
    MulEquiv.apply_symm_apply, Lie.affineMap_apply, Lie.affineMap_apply, Category.assoc]

/-- `σ` undoes `σ⁻¹` on geometric torus points. -/
theorem torusGalois_torusGalois_inv (σ : Gal(kbar/k))
    (h : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar) :
    S.torusGalois σ (S.torusGalois σ⁻¹ h) = h := by
  rw [torusGalois, torusGalois, MulEquiv.apply_symm_apply, ← Lie.affineMap_comp]
  have he : σ.toAlgHom.comp (σ⁻¹).toAlgHom = AlgHom.id k kbar := by
    ext c; exact σ.apply_symm_apply c
  rw [he, Lie.affineMap_id, MulEquiv.symm_apply_apply]

/-- The characters of the split torus are fixed by the Galois action: the torus is split
over `k`. -/
theorem galoisRepresentation_eq (σ : Gal(kbar/k))
    (χ : characterLattice S.p.toSplitPinning.torus) :
    characterLattice.galoisRepresentation k kbar S.p.torus σ χ = χ := by
  have h := congrArg (fun e : RootPairing.Aut S.p.toSplitPinning.rootDatum => e.weightMap χ)
    (S.split σ)
  exact h

/-- The Galois action on torus points is the Galois action on character values. -/
theorem characterValue_torusGalois (σ : Gal(kbar/k))
    (χ : characterLattice S.p.toSplitPinning.torus)
    (h : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar) :
    (Lie.characterValue χ (S.torusGalois σ h) : kbar) = σ (Lie.characterValue χ h : kbar) := by
  have e := Lie.characterValue_galoisRepresentation k kbar σ⁻¹ kbar S.p.torus χ h
  rw [S.galoisRepresentation_eq] at e
  have hf : ∀ c : kbar, σ.toAlgHom (algebraMap kbar kbar c) = algebraMap kbar kbar ((σ⁻¹).symm c) :=
    fun c => rfl
  have hp := GeometricAut.affineMap_galoisTestPoint S.p.torus.toGrp σ⁻¹ (A := kbar) (A' := kbar)
    σ.toAlgHom hf h
  have ht : S.torusGalois σ h =
      Lie.affineMap S.p.toSplitPinning.torus.toGrp
        (GeometricAut.twistedTestMap σ⁻¹ σ.toAlgHom hf)
        (Lie.galoisTestPoint k kbar σ⁻¹ kbar S.p.torus.toGrp h) := hp.symm
  rw [ht, CoordinateWeights.characterValue_affineMap]
  exact congrArg (fun u : kbarˣ => σ (u : kbar)) e.symm

/-- Characters separate the geometric points of the split torus. -/
theorem torus_ext {h h' : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar}
    (hc : ∀ χ : D.X, Lie.characterValue (S.L.weight χ) h = Lie.characterValue (S.L.weight χ) h') :
    h = h' := by
  apply eq_of_characterValue_eq S.p.toSplitPinning.isSplitTorus
  intro χ
  obtain ⟨χ', rfl⟩ := S.L.weight.surjective χ
  exact hc χ'

/-- The Galois action on the graded coordinates, coordinatewise. -/
def galoisResidues (σ : Gal(kbar/k)) (z : Residues R k) : Residues R k :=
  (σ.toAlgHom.toRingHom.toAddMonoidHom.toIntLinearMap.comp z.1, fun a => σ (z.2 a))

/-- `σ` undoes `σ⁻¹` on graded coordinates. -/
theorem galoisResidues_inv (σ : Gal(kbar/k)) (z : Residues R k) :
    galoisResidues σ (galoisResidues σ⁻¹ z) = z := by
  refine Prod.ext (LinearMap.ext fun χ => ?_) (funext fun a => ?_)
  · exact σ.apply_symm_apply (z.1 χ)
  · exact σ.apply_symm_apply (z.2 a)

/-- The expansion of graded coordinates is its toral part plus the root vectors weighted by
the root coordinates. -/
theorem expand_eq_add_sum (w : Residues R k) :
    S.expand w = S.expand (w.1, 0) + ∑ a : R, w.2 a • S.root a := by
  have hw : w = (w.1, 0) + (0, w.2) := Prod.ext (by simp) (by simp)
  conv_lhs => rw [hw]
  rw [map_add, S.roots]
  rfl

/-- For rational split coordinates, the Galois action on the geometric Lie algebra is the
coordinatewise Galois action on graded coordinates. -/
theorem smul_expand {S : SplitChart R k} (hS : S.Rational) (σ : Gal(kbar/k)) (z : Residues R k) :
    σ • S.expand z = S.expand (galoisResidues σ z) := by
  rw [S.expand_eq_add_sum z, S.expand_eq_add_sum (galoisResidues σ z)]
  change lieKernelMapLinear S.G σ.toAlgHom (S.expand (z.1, 0) + ∑ a : R, z.2 a • S.root a) = _
  rw [map_add, map_sum]
  congr 1
  · exact hS.tangent σ z.1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [LinearMap.map_smulₛₗ]
    change σ (z.2 a) • (σ • S.root a) = σ (z.2 a) • S.root a
    rw [hS.root σ a]

end SplitChart

end Langlands.Endoscopy.Weighted.Facet
