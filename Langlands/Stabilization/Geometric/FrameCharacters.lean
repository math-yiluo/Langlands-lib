import Langlands.Stabilization.Geometric.Descent.FrameCenter

/-! # Rational characters on different components of a multiple group -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.GroupScheme.LocalGroupIso

variable {B S : Scheme.{u}} {b : S ⟶ B} {M N Z : GroupScheme B}
    (e : LocalGroupIso M N (Over.mk b)) (p : N ⟶ Z)

/-- A composite with a local isomorphism can descend when only the
composite is invariant under changes of cover point. -/
theorem compatible_postcomp (a : S ⟶ S) (ha : a ≫ b = b)
    (h : ∀ {T : Over B} (c : T ⟶ Over.mk b) (x : T ⟶ M.X),
      e.toFun (c ≫ coverMap b a ha) x ≫ p.hom.hom = e.toFun c x ≫ p.hom.hom) :
    (Over.pullback a).mapGrp.map (e.toBaseChangeIso.hom ≫ (Over.pullback b).mapGrp.map p) ≫
      (descentBaseChangeIso b a ha Z).hom = (descentBaseChangeIso b a ha M).hom ≫
        e.toBaseChangeIso.hom ≫ (Over.pullback b).mapGrp.map p := by
  rw [Functor.map_comp, Category.assoc, descentBaseChangeIso_naturality,
    ← Category.assoc, ← Category.assoc (descentBaseChangeIso b a ha M).hom]
  apply hom_ext_points
  intro T x
  apply (baseChangePointsEquiv b Z T).injective
  rw [comp_comp_hom,comp_comp_hom,comp_comp_hom,comp_comp_hom]
  simp only [GroupScheme.baseChange,baseChangePointsEquiv_comp]
  rw [compatible_left,compatible_right]
  erw [← e.naturality (descentTestIso b a ha T).hom
    (baseChangeTestPoint (U := Over.mk b) ((Over.map a).obj T)),testPoint_descent,h]
  rfl

theorem comp_eq_of_baseChange_postcomp (f : M ⟶ Z)
    (hf : (Over.pullback b).mapGrp.map f = e.toBaseChangeIso.hom ≫ (Over.pullback b).mapGrp.map p)
    {T : Over B} (c : T ⟶ Over.mk b) (x : T ⟶ M.X) :
    x ≫ f.hom.hom = e.toFun c x ≫ p.hom.hom := by
  let U : Over S := Over.mk c.left
  let i : (Over.map b).obj U ≅ T :=
    Over.isoMk (Iso.refl _) (by rw [Iso.refl_hom,Category.id_comp]; exact (Over.w c).symm)
  have hi : i.hom ≫ c = baseChangeTestPoint (U := Over.mk b) U :=
    Over.OverMorphism.ext (Category.id_comp _)
  apply (cancel_epi i.hom).mp
  have h1 := baseChangePointsEquiv_comp b f U ((baseChangePointsEquiv b M U).symm (i.hom ≫ x))
  rw [MulEquiv.apply_symm_apply,hf,comp_comp_hom,baseChangePointsEquiv_comp] at h1
  erw [e.toBaseChangeIso_hom_points] at h1
  simp only [Over.mk_hom] at h1
  rw [MulEquiv.apply_symm_apply,← hi,e.naturality,Category.assoc,Category.assoc] at h1
  exact h1.symm

end Langlands.GroupScheme.LocalGroupIso

namespace Langlands.Stabilization.Geometric
open GroupScheme

variable {F : Type u} [Field F] [CharZero F] {G : MultipleGroup F} {i j : G.Index}

namespace MultipleGroup

/-- Match two rational characters on all geometric test points using any
frame of the specified inner class. -/
def CharacterMatch (G : MultipleGroup F) (i j : G.Index)
    (χ : rationalCharacters (G.component i).G) (ψ : rationalCharacters (G.component j).G) : Prop :=
  ∀ f ∈ G.frames, ∀ {T : Over (Spec (CommRingCat.of F))} (a : T ⟶ barSpec F)
    (x : T ⟶ (G.component j).G.X),
    x ≫ ψ.toMul.hom.hom = (f.ψ i j).toFun a x ≫ χ.toMul.hom.hom

omit [CharZero F] in
private theorem character_conj {A : GroupScheme (Spec (CommRingCat.of F))}
    (χ : rationalCharacters A) {T : Over (Spec (CommRingCat.of F))} (g y : T ⟶ A.X) :
    MulAut.conj g y ≫ χ.toMul.hom.hom = y ≫ χ.toMul.hom.hom := by
  apply (Gm.pointsEquiv _ T).injective
  change characterEval χ T (MulAut.conj g y) = characterEval χ T y
  rw [MulAut.conj_apply,map_mul,map_mul,map_inv,mul_comm _ (characterEval χ _ y),
    mul_inv_cancel_right]

set_option maxHeartbeats 500000 in
theorem exists_match (G : MultipleGroup F) (i j : G.Index)
    (χ : rationalCharacters (G.component i).G) :
    ∃ ψ, G.CharacterMatch i j χ ψ := by
  obtain ⟨f,hf,hclass⟩ := G.isClass
  let b := algebraBaseMap F (AlgebraicClosure F)
  let e : LocalGroupIso (G.component j).G (G.component i).G (Over.mk b) := f.ψ i j
  let := (G.component j).reductive.isAffineHom
  let := isAffine_of_isAffineHom (G.component j).G.X.hom
  let Z := (Gm (Spec (CommRingCat.of F))).toGrp
  let : IsAffineHom Z.X.hom := isSplitTorus_gm.isAffineHom
  let := isAffine_of_isAffineHom Z.X.hom
  let : Flat b := (fieldExtension_fpqc F (AlgebraicClosure F)).2.1
  let : Surjective b := (fieldExtension_fpqc F (AlgebraicClosure F)).1
  obtain ⟨p,hp⟩ := GroupScheme.Descent.GaloisHom.exists_hom (k := F) (L := AlgebraicClosure F)
    (G := (G.component j).G) (H := Z)
    (e.toBaseChangeIso.hom ≫ (GroupScheme.baseChange b).map χ.toMul) (fun σ =>
      e.compatible_postcomp χ.toMul _ (galoisBaseMap_over F (AlgebraicClosure F) σ) (by
        intro T a x
        exact (character_conj χ _ _).symm.trans
          (congrArg (· ≫ χ.toMul.hom.hom) (f.inner i j σ a x).symm)))
  refine ⟨Additive.ofMul p,?_⟩
  intro f' hf' T a x
  obtain ⟨g,hg,_⟩ := (hclass f').mp hf'
  rw [hg,character_conj]
  exact e.comp_eq_of_baseChange_postcomp χ.toMul p hp a x

variable {χ : rationalCharacters (G.component i).G} {ψ ψ' : rationalCharacters (G.component j).G}

theorem CharacterMatch.unique (h : G.CharacterMatch i j χ ψ)
    (h' : G.CharacterMatch i j χ ψ') : ψ = ψ' := by
  obtain ⟨f,hf,_⟩ := G.isClass
  apply Additive.toMul.injective
  apply hom_ext_bar
  intro T a x
  exact (h f hf a x).trans (h' f hf a x).symm

theorem CharacterMatch.refl : G.CharacterMatch i i χ χ := by
  intro f _ T a x
  have hid := ((f.ψ i i).toFun a).injective (f.comp i i i a x)
  rw [← hid]

theorem CharacterMatch.trans {k : G.Index} {φ : rationalCharacters (G.component k).G}
    (h : G.CharacterMatch i j χ ψ) (h' : G.CharacterMatch j k ψ φ) :
    G.CharacterMatch i k χ φ := by
  intro f hf T a x
  rw [h' f hf a,h f hf a,← f.comp]

theorem CharacterMatch.symm (h : G.CharacterMatch i j χ ψ) : G.CharacterMatch j i ψ χ := by
  obtain ⟨φ,hφ⟩ := G.exists_match j i ψ
  exact (CharacterMatch.unique (h.trans hφ) .refl) ▸ hφ

theorem CharacterMatch.central (h : G.CharacterMatch i j χ ψ) (Z : CentralTorus G) :
    characterRestrict (Z.embed i) χ = characterRestrict (Z.embed j) ψ := by
  obtain ⟨f,hf,_⟩ := G.isClass
  apply Additive.toMul.injective
  apply hom_ext_bar
  intro T a z
  change z ≫ (Z.embed i).hom.hom ≫ χ.toMul.hom.hom =
    z ≫ (Z.embed j).hom.hom ≫ ψ.toMul.hom.hom
  rw [← Category.assoc,← Category.assoc,h f hf a,Z.compatible f hf]

end MultipleGroup
end Langlands.Stabilization.Geometric
