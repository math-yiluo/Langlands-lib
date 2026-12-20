import Langlands.Ngo.CameralSectionPoints

/-! # Extending points of the stabilizer of the section -/

noncomputable section
open CategoryTheory Opposite AlgebraicGeometry Langlands.GroupScheme
universe u
namespace Langlands.Ngo.Cameral.Wall
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

section Affine
variable {k : CommRingCat.{u}} {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- Maps to an affine scheme can be compared after an injection of coefficients. -/
theorem cancel_affine {X : Over (Spec k)} [IsAffineHom X.hom]
    (f : A →ₐ[k] B) (hf : Function.Injective f)
    {x y : (algSpec k).obj (op (CommAlgCat.of k A)) ⟶ X}
    (he : (algSpec k).map (CommAlgCat.ofHom f).op ≫ x =
      (algSpec k).map (CommAlgCat.ofHom f).op ≫ y) : x = y := by
  obtain ⟨D, ⟨e⟩⟩ := (essImage_algSpec (G := X)).mpr (isAffine_of_isAffineHom X.hom)
  let a := algSpec.fullyFaithful.preimage (x ≫ e.inv)
  let b := algSpec.fullyFaithful.preimage (y ≫ e.inv)
  have ha : (algSpec k).map a = x ≫ e.inv := algSpec.fullyFaithful.map_preimage _
  have hb : (algSpec k).map b = y ≫ e.inv := algSpec.fullyFaithful.map_preimage _
  have h : (CommAlgCat.ofHom f).op ≫ a = (CommAlgCat.ofHom f).op ≫ b := by
    apply (algSpec k).map_injective
    rw [Functor.map_comp, Functor.map_comp, ha, hb, ← Category.assoc, he, Category.assoc]
  have hab : a = b := by
    apply Quiver.Hom.unop_inj
    ext d
    exact hf (ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop h) d)
  apply (cancel_mono e.inv).mp
  rw [← ha, ← hb, hab]

end Affine

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (b : SchemeAction G (Lie.vectorScheme G))
    (ε : Over.mk (algebraBaseMap k R) ⟶ Lie.vectorScheme G)
    {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [Algebra R A] [Algebra R B] [IsScalarTower k R A] [IsScalarTower k R B]

local notation "J" => regularCentralizer b ε
local notation "spec" => algSpec (CommRingCat.of k)

private theorem stabilizes (f : A →ₐ[R] B) (hf : Function.Injective f)
    (g : Lie.AffinePoints G A)
    (h : b.act (Lie.affineMap G (f.restrictScalars k) g)
        ((spec).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R B)).op ≫ ε) =
          (spec).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R B)).op ≫ ε) :
    b.act g ((spec).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R A)).op ≫ ε) =
      (spec).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R A)).op ≫ ε := by
  apply cancel_affine (k := CommRingCat.of k) (f.restrictScalars k) hf
  have hc : (spec).map (CommAlgCat.ofHom (f.restrictScalars k)).op ≫
      (spec).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R A)).op =
      (spec).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R B)).op := by
    rw [← Functor.map_comp]
    apply congrArg (algSpec (CommRingCat.of k)).map
    apply Quiver.Hom.unop_inj
    ext r
    exact f.commutes r
  rw [b.naturality, ← Category.assoc, hc]
  exact h

omit [IsAffineHom G.X.hom] in
private theorem ambient_descent {H : GroupScheme (Spec (CommRingCat.of R))}
    (i : H ⟶ (GroupScheme.baseChange (algebraBaseMap k R)).obj G)
    (f : A →ₐ[R] B) (x : Lie.AffinePoints H B) (g : Lie.AffinePoints G A)
    (hi : Function.Injective (ambientPoint B i))
    (hg : Lie.affineMap G (f.restrictScalars k) g = ambientPoint B i x)
    (hy : ∃ y, ambientPoint A i y = g) :
    ∃ y : Lie.AffinePoints H A, Lie.affineMap H f y = x := by
  obtain ⟨y, rfl⟩ := hy
  exact ⟨y, hi ((ambientPoint_map i f y).trans hg)⟩

private theorem in_stabilizer {g : Lie.AffinePoints G A} {x : Lie.AffinePoints (R := CommRingCat.of R) J B}
    (f : A →ₐ[R] B) (hf : Function.Injective f)
    (hg : Lie.affineMap G (f.restrictScalars k) g = jPoint b ε B x) :
    ∃ y, jPoint b ε A y = g := by
  apply (exists_jPoint_iff b ε g).mpr
  apply stabilizes b ε f hf g
  rw [hg]
  exact (exists_jPoint_iff b ε (jPoint b ε B x)).mp ⟨x, rfl⟩

/-- An extension in the ambient group automatically lies in the stabilizer. -/
theorem lift_stabilizer (f : A →ₐ[R] B) (hf : Function.Injective f)
    {x : Lie.AffinePoints (R := CommRingCat.of R) J B} {g : Lie.AffinePoints G A}
    (hg : Lie.affineMap G (f.restrictScalars k) g = jPoint b ε B x) :
    ∃ y : Lie.AffinePoints (R := CommRingCat.of R) J A,
      Lie.affineMap (R := CommRingCat.of R) J f y = x := by
  exact ambient_descent (H := J) (regularCentralizerInclusion b ε) f x g
    (jPoint_injective b ε B) hg (in_stabilizer b ε f hf hg)

theorem lift_stabilizer_left (f : A →ₐ[R] B) (hf : Function.Injective f)
    (u : A →ₐ[k] B) (hu : ∀ a, u a = f a)
    {x : Lie.AffinePoints (R := CommRingCat.of R) J B} (g : Lie.AffinePoints G A)
    (hg : (x ≫ (regularCentralizerInclusion b ε).hom.hom).left ≫
      Limits.pullback.fst G.X.hom (algebraBaseMap k R) =
        (Lie.affineMap G u g).left) :
    ∃ y : Lie.AffinePoints (R := CommRingCat.of R) J A,
      Lie.affineMap (R := CommRingCat.of R) J f y = x := by
  apply lift_stabilizer b ε f hf (g := g)
  rw [show f.restrictScalars k = u from (AlgHom.ext hu).symm]
  ext1
  exact hg.symm.trans (jPoint_left b ε B x).symm

end Langlands.Ngo.Cameral.Wall
