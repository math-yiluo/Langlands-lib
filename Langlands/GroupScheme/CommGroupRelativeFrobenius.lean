import Langlands.GroupScheme.CommGroupRelativeFrobeniusStatement

/-! # Naturality and global sections of the relative Frobenius -/

noncomputable section

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Langlands

open GroupScheme.HomScheme

private theorem relativeFrobeniusFamily {S : Scheme.{u}} {p : ℕ} (hp : p.Prime)
    (hS : (p : Γ(S, ⊤)) = 0) (φ : S ⟶ S) (hφ : φ = S.iterateFrobenius hp hS 1) :
    ∃ r : ∀ G : CommGroupScheme S, G ⟶ (CommGroupScheme.baseChange φ).obj G,
      (∀ G : CommGroupScheme S, (r G).toMul.hom.hom.left ≫ pullback.fst G.X.hom φ =
        G.X.left.iterateFrobenius hp (Scheme.IsOfCharacteristic.of_hom hS G.X.hom) 1) ∧
      ∀ (G H : CommGroupScheme S) (f : G ⟶ H),
        f ≫ r H = r G ≫ (CommGroupScheme.baseChange φ).map f := by
  subst φ
  let η : 𝟭 (Over S) ⟶ Over.pullback (S.iterateFrobenius hp hS 1) := {
    app X := Over.homMk (Scheme.relativeIterateFrobenius hp hS 1 X.hom)
      (Scheme.relativeIterateFrobenius_snd hp hS 1 X.hom)
    naturality := by
      intro X Y f
      apply Over.OverMorphism.ext
      exact (Scheme.relativeIterateFrobenius_naturality hp hS 1 X.hom Y.hom f.left (Over.w f)).symm }
  let F : 𝟭 (Grp (Over S)) ⟶ GroupScheme.baseChange (S.iterateFrobenius hp hS 1) :=
    Functor.mapGrpIdIso.inv ≫ Functor.mapGrpNatTrans η
  refine ⟨fun G => Additive.ofMul (F.app G.toGrp), ?_, ?_⟩
  · intro G
    change (𝟙 _ ≫ Scheme.relativeIterateFrobenius hp hS 1 G.X.hom) ≫ _ = _
    rw [Category.id_comp, Scheme.relativeIterateFrobenius_fst]
  · intro G H f
    apply Additive.toMul.injective
    exact F.naturality (CommGroupScheme.groupHom f)

/-- Relative Frobenius for all commutative group schemes over a field of characteristic `p`. -/
theorem commGroupRelativeFrobenius (p : ℕ) [Fact p.Prime] (k : Type u)
    [Field k] [CharP k p] : CommGroupRelativeFrobeniusStatement p k := by
  let : Algebra k k := (frobenius k p).toAlgebra
  have hp : p.Prime := Fact.out
  have hk : (p : CommRingCat.of k) = 0 := CharP.cast_eq_zero k p
  have hS : (p : Γ(Spec (CommRingCat.of k), ⊤)) = 0 := by
    rw [← map_natCast (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom, hk, map_zero]
  have hφ : specBase k k = (Spec (CommRingCat.of k)).iterateFrobenius hp hS 1 := by
    rw [Scheme.iterateFrobenius_Spec hp _ hk]
    have he : frobenius k p = iterateFrobeniusOfPrime k hp hk 1 := by
      ext a
      rw [frobenius_def, iterateFrobeniusOfPrime_apply, pow_one]
    exact congrArg (fun f : k →+* k => Spec.map (CommRingCat.ofHom f)) he
  obtain ⟨r, hr, hnat⟩ := relativeFrobeniusFamily hp hS (specBase k k) hφ
  refine ⟨r, fun G => ⟨_, hr G⟩, hnat, ?_⟩
  intro G a
  change ((r G).toMul.hom.hom.left ≫ pullback.fst G.X.hom (specBase k k)).appTop a = a ^ p
  rw [hr G]
  exact Scheme.absoluteFrobenius_app_apply hp G.X.left
    (Scheme.IsOfCharacteristic.of_hom hS G.X.hom) ⊤ a

end Langlands
end
