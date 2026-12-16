import Langlands.GroupScheme.GLFrame.Equivalence
import Langlands.GroupScheme.GLFrame.CocycleDescent
import Langlands.GroupScheme.GLFrame.RecognitionProof
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! # Frame realizations are equivalences over affine bases -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped MatrixGroups CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme

namespace FppfTorsor

variable {S : Scheme.{u}} {G : GroupScheme S}

/-- An equivariant map of torsors becomes an isomorphism after taking the product with the
source. -/
theorem isIso_whiskerRight (X Y : FppfTorsor G) (ψ : X.X ⟶ Y.X)
    (hψ : ∀ {Z : Over S} (g : Z ⟶ G.X) (x : Z ⟶ X.X), (g • x) ≫ ψ = g • (x ≫ ψ)) :
    IsIso (ψ ▷ X.X) := by
  rw [isIso_iff_yoneda_map_bijective]
  intro Z
  constructor
  · intro u v huv
    have h₁ : u ≫ snd X.X X.X = v ≫ snd X.X X.X := by
      have := congrArg (· ≫ snd Y.X X.X) huv
      simpa only [Category.assoc, whiskerRight_snd] using this
    have h₂ : (u ≫ fst X.X X.X) ≫ ψ = (v ≫ fst X.X X.X) ≫ ψ := by
      have := congrArg (· ≫ fst Y.X X.X) huv
      simpa only [Category.assoc, whiskerRight_fst] using this
    obtain ⟨g, hg, -⟩ := X.simplyTransitive (u ≫ snd X.X X.X) (u ≫ fst X.X X.X)
    obtain ⟨g', hg', -⟩ := X.simplyTransitive (u ≫ snd X.X X.X) (v ≫ fst X.X X.X)
    have hgg : g = g' := by
      obtain ⟨k, -, hk⟩ := Y.simplyTransitive ((u ≫ snd X.X X.X) ≫ ψ)
        ((u ≫ fst X.X X.X) ≫ ψ)
      have e₁ : g • ((u ≫ snd X.X X.X) ≫ ψ) = (u ≫ fst X.X X.X) ≫ ψ := by
        rw [← hψ, hg]
      have e₂ : g' • ((u ≫ snd X.X X.X) ≫ ψ) = (u ≫ fst X.X X.X) ≫ ψ := by
        rw [← hψ, hg', h₂]
      exact (hk g e₁).trans (hk g' e₂).symm
    apply CartesianMonoidalCategory.hom_ext
    · rw [← hg, ← hg', hgg]
    · exact h₁
  · intro w
    obtain ⟨g, hg, -⟩ := Y.simplyTransitive ((w ≫ snd Y.X X.X) ≫ ψ) (w ≫ fst Y.X X.X)
    rw [Category.assoc] at hg
    refine ⟨lift (g • (w ≫ snd Y.X X.X)) (w ≫ snd Y.X X.X), ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, whiskerRight_fst, lift_fst_assoc, hψ, hg]
    · simp only [Category.assoc, whiskerRight_snd, lift_snd]

/-- An equivariant map between fppf torsors is an isomorphism: after pulling back along the
fppf projection of the source it becomes the isomorphism `isIso_whiskerRight`, and being an
isomorphism descends along fppf morphisms. -/
theorem isIso_of_equivariant (X Y : FppfTorsor G) (ψ : X.X ⟶ Y.X)
    (hψ : ∀ {Z : Over S} (g : Z ⟶ G.X) (x : Z ⟶ X.X), (g • x) ≫ ψ = g • (x ≫ ψ)) :
    IsIso ψ := by
  have : IsIso (ψ ▷ X.X) := isIso_whiskerRight X Y ψ hψ
  have h₁ : IsIso (ψ ▷ X.X).left := inferInstanceAs (IsIso ((Over.forget S).map (ψ ▷ X.X)))
  have hpb : IsPullback (ψ ▷ X.X).left (pullback.fst X.X.hom X.X.hom)
      (pullback.fst Y.X.hom X.X.hom) ψ.left := by
    refine IsPullback.of_right (h₁₂ := pullback.snd Y.X.hom X.X.hom) (h₂₂ := Y.X.hom)
      ?_ (Over.whiskerRight_left_fst ψ) (IsPullback.of_hasPullback Y.X.hom X.X.hom).flip
    rw [Over.whiskerRight_left_snd, Over.w ψ]
    exact (IsPullback.of_hasPullback X.X.hom X.X.hom).flip
  have := X.surjective
  have := X.flat
  have := X.lfp
  have hQ : (@Surjective.{u} ⊓ @Flat.{u} ⊓ @LocallyOfFinitePresentation.{u} :
      MorphismProperty Scheme.{u}) (pullback.fst Y.X.hom X.X.hom) :=
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have : IsIso ψ.left :=
    MorphismProperty.of_isPullback_of_descendsAlong
      (P := MorphismProperty.isomorphisms Scheme.{u}) hpb hQ h₁
  have : IsIso ((Over.forget S).map ψ) := by
    change IsIso ψ.left
    infer_instance
  exact isIso_of_reflects_iso ψ (Over.forget S)

end FppfTorsor

namespace GLFrame

variable {R : CommRingCat.{u}} {r : ℕ}

/-- Equivariance on affine tests implies equivariance on all tests, once the product of the
group with the source is affine. -/
theorem equivariant_of_affine {G : GroupScheme (Spec R)} {X Y : Over (Spec R)}
    [ModObj G.X X] [ModObj G.X Y] (ψ : X ⟶ Y) [IsAffine (G.X ⊗ X).left]
    (h : ∀ {S : CommAlgCat.{u} R} (g : Over.mk (Spec.map (test S)) ⟶ G.X)
      (x : Over.mk (Spec.map (test S)) ⟶ X), (g • x) ≫ ψ = g • (x ≫ ψ))
    {Z : Over (Spec R)} (g : Z ⟶ G.X) (x : Z ⟶ X) : (g • x) ≫ ψ = g • (x ≫ ψ) := by
  obtain ⟨B, ⟨i⟩⟩ := (essImage_algSpec (G := G.X ⊗ X)).mpr inferInstance
  let j : Over.mk (Spec.map (test B.unop)) ≅ G.X ⊗ X := i
  have univ : (fst G.X X • snd G.X X) ≫ ψ = fst G.X X • (snd G.X X ≫ ψ) := by
    rw [← cancel_epi j.hom, ← Category.assoc, ModObj.comp_smul, ModObj.comp_smul, h,
      Category.assoc]
  have hgx : g • x = lift g x ≫ (fst G.X X • snd G.X X) := by
    rw [ModObj.comp_smul, lift_fst, lift_snd]
  rw [hgx, Category.assoc, univ, ModObj.comp_smul, lift_fst, ← Category.assoc, lift_snd]

/-- The morphism of affine test schemes induced by a morphism of test algebras. -/
def testMap {S T : CommAlgCat.{u} R} (g : S ⟶ T) :
    Over.mk (Spec.map (test T)) ⟶ Over.mk (Spec.map (test S)) :=
  (algSpec R).map g.op

theorem testMap_comp {S T U : CommAlgCat.{u} R} (g : S ⟶ T) (h : T ⟶ U) :
    testMap (g ≫ h) = testMap h ≫ testMap g :=
  (algSpec R).map_comp h.op g.op

theorem testMap_id (S : CommAlgCat.{u} R) : testMap (𝟙 S) = 𝟙 _ :=
  (algSpec R).map_id (op S)

/-- An affine chart of a torsor: an algebra whose spectrum is identified with the torsor. -/
structure Chart (X : Torsor R r) where
  A : CommAlgCat.{u} R
  iso : Over.mk (Spec.map (test A)) ≅ X.X

instance (X : Torsor R r) : IsAffineHom X.X.hom := FppfTorsor.affine X

instance (X : Torsor R r) : IsAffine X.X.left := isAffine_of_isAffineHom X.X.hom

theorem nonempty_chart (X : Torsor R r) : Nonempty (Chart X) := by
  obtain ⟨A, ⟨i⟩⟩ := (essImage_algSpec (G := X.X)).mpr inferInstance
  exact ⟨⟨A.unop, i⟩⟩

namespace Chart

variable {X : Torsor R r} (c : Chart X)

/-- The point of the torsor given by an algebra map out of the chart. -/
def pt {S : CommAlgCat.{u} R} (x : c.A ⟶ S) : Point X (test S) :=
  testMap x ≫ c.iso.hom

theorem pt_comp {S T : CommAlgCat.{u} R} (x : c.A ⟶ S) (g : S ⟶ T) :
    c.pt (x ≫ g) = testMap g ≫ c.pt x := by
  simp only [pt, testMap_comp, Category.assoc]

theorem pt_id : c.pt (𝟙 c.A) = c.iso.hom := by
  simp only [pt, testMap_id, Category.id_comp]

/-- Every point of the torsor on an affine test comes from an algebra map out of the chart. -/
theorem pt_surjective {S : CommAlgCat.{u} R} (u : Point X (test S)) :
    ∃ x : c.A ⟶ S, c.pt x = u := by
  obtain ⟨y, hy⟩ : ∃ y : op S ⟶ op c.A, testMap y.unop = u ≫ c.iso.inv :=
    ⟨algSpec.fullyFaithful.preimage (X := op S) (Y := op c.A) (u ≫ c.iso.inv),
      algSpec.fullyFaithful.map_preimage (X := op S) (Y := op c.A) (u ≫ c.iso.inv)⟩
  refine ⟨y.unop, ?_⟩
  rw [← cancel_mono c.iso.inv]
  simp only [pt, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact hy

/-- The chart algebra is faithfully flat, since the torsor is flat and surjective. -/
theorem faithfullyFlat : (test c.A).hom.FaithfullyFlat := by
  rw [← flat_and_surjective_SpecMap_iff]
  have h : Spec.map (test c.A) = c.iso.hom.left ≫ X.X.hom := (Over.w c.iso.hom).symm
  have : IsIso c.iso.hom.left := inferInstanceAs (IsIso ((Over.forget _).map c.iso.hom))
  have hf : Flat (c.iso.hom.left ≫ X.X.hom) := by
    set_option backward.isDefEq.respectTransparency false in
    exact (MorphismProperty.cancel_left_of_respectsIso @Flat _ _).mpr X.flat
  rw [h]
  exact ⟨hf, (MorphismProperty.cancel_left_of_respectsIso @Surjective _ _).mpr X.surjective⟩

end Chart

/-- Matrices of group points are natural in the affine test. -/
theorem matrix_testMap {S T : CommAlgCat.{u} R} (g : S ⟶ T)
    (k : Over.mk (Spec.map (test S)) ⟶ (group R r).X) :
    matrix r (test T) (testMap g ≫ k) =
      Matrix.GeneralLinearGroup.map g.hom.toRingHom (matrix r (test S) k) := by
  let φ : (S : Type u) →+* T := g.hom.toRingHom
  have hφ : ∀ a : R, φ (algebraMap R S a) = algebraMap R T a := g.hom.commutes
  let iS : Algebra R S := (algebraMap R S).toAlgebra
  let iT : Algebra R T := (algebraMap R T).toAlgebra
  let g' : CommAlgCat.of R S ⟶ CommAlgCat.of R T :=
    CommAlgCat.ofHom { toRingHom := φ, commutes' := hφ }
  exact GeneralLinear.affinePointsEquiv_naturality (n := Fin r) (R := R) g' k

namespace Chart

variable {X : Torsor R r} (c : Chart X)

/-- The transition matrices of the torsor on pairs of points of the chart. -/
def cocycle : Cocycle c.A r where
  matrix {S} x y := matrix r (test S) (torsorDiff X.isIso_leftSMul (c.pt x) (c.pt y))
  natural {S T} g x y := by
    dsimp only
    rw [c.pt_comp, c.pt_comp, ← matrix_testMap]
    congr 1
    symm
    apply eq_torsorDiff
    rw [← ModObj.comp_smul, torsorDiff_smul]
  cocycle {S} x y z := by
    dsimp only
    rw [← map_mul]
    congr 1
    apply eq_torsorDiff
    rw [mul_smul, torsorDiff_smul, torsorDiff_smul]

theorem cocycle_matrix {S : CommAlgCat.{u} R} (x y : c.A ⟶ S) :
    c.cocycle.matrix x y = matrix r (test S) (torsorDiff X.isIso_leftSMul (c.pt x) (c.pt y)) :=
  rfl

end Chart

namespace Realization

variable (F : Realization.{u} r)

/-- The frame of a point restricted along an algebra map of affine tests. -/
theorem point_testMap (P : Projective R r) {S T : CommAlgCat.{u} R} (g : S ⟶ T)
    (u : Point ((F.functor R).obj P) (test S)) :
    F.point P (test T) (testMap g ≫ u) = restrictAlg g (F.point P (test S) u) := by
  unfold restrictAlg
  rw [← F.natural]
  have key : ∀ (f : R ⟶ CommRingCat.of T) (h : f = test T)
      (v : Point ((F.functor R).obj P) f),
      v.left = (testMap g ≫ u).left →
      F.point P (test T) (testMap g ≫ u) = h ▸ F.point P f v := by
    rintro f rfl v hv
    exact congrArg (F.point P (test T)) (Over.OverMorphism.ext hv.symm)
  exact key _ (test_comp g) _ rfl

end Realization

namespace Chart

variable {X : Torsor R r} (c : Chart X) (F : Realization.{u} r)

/-- An equivariant map from the torsor to a realization gives a solution of its cocycle. -/
def solution (P : Projective R r) (ψ : X.X ⟶ ((F.functor R).obj P).X)
    (hψ : ∀ {Z : Over (Spec R)} (g : Z ⟶ (group R r).X) (x : Z ⟶ X.X),
      (g • x) ≫ ψ = g • (x ≫ ψ)) :
    Solution c.cocycle P where
  frame {S} x := F.point P (test S) (c.pt x ≫ ψ)
  natural {S T} g x := by
    rw [c.pt_comp, Category.assoc]
    exact F.point_testMap P g _
  transition {S} x y := by
    rw [cocycle_matrix, ← F.equivariant, ← hψ, torsorDiff_smul]

theorem solution_frame (P : Projective R r) (ψ : X.X ⟶ ((F.functor R).obj P).X)
    (hψ : ∀ {Z : Over (Spec R)} (g : Z ⟶ (group R r).X) (x : Z ⟶ X.X),
      (g • x) ≫ ψ = g • (x ≫ ψ)) {S : CommAlgCat.{u} R} (x : c.A ⟶ S) :
    (c.solution F P ψ hψ).frame x = F.point P (test S) (c.pt x ≫ ψ) :=
  rfl

end Chart

variable (F : Realization.{u} r)

theorem full_of_recognition (hR : RecognitionStatement.{u}) (R : CommRingCat.{u}) :
    (F.functor R).Full where
  map_surjective {P Q} φ := by
    obtain ⟨c⟩ := nonempty_chart ((F.functor R).obj P)
    let b := c.solution F P (𝟙 _) (fun g x => by simp only [Category.comp_id])
    let d := c.solution F Q φ.iso.hom φ.equivariant
    obtain ⟨e, he, -⟩ := hR R r c.A c.faithfullyFlat c.cocycle P Q b d
    refine ⟨e, ?_⟩
    apply FppfTorsor.Hom.ext
    apply Iso.ext
    rw [← cancel_epi c.iso.hom]
    apply (F.point Q (test c.A)).injective
    have h₁ : F.point Q (test c.A) (c.iso.hom ≫ ((F.functor R).map e).iso.hom) =
        mapFrame e (F.point P (test c.A) c.iso.hom) :=
      F.map_point e (test c.A) c.iso.hom
    have h₂ := he c.A (𝟙 c.A)
    rw [c.solution_frame, c.solution_frame, Category.comp_id, c.pt_id] at h₂
    exact h₁.trans h₂

theorem faithful_of_recognition (hR : RecognitionStatement.{u}) (R : CommRingCat.{u}) :
    (F.functor R).Faithful where
  map_injective {P Q} {e₁ e₂} h := by
    obtain ⟨c⟩ := nonempty_chart ((F.functor R).obj P)
    let b := c.solution F P (𝟙 _) (fun g x => by simp only [Category.comp_id])
    let d := c.solution F Q ((F.functor R).map e₁).iso.hom ((F.functor R).map e₁).equivariant
    obtain ⟨e, -, he⟩ := hR R r c.A c.faithfullyFlat c.cocycle P Q b d
    have k : ∀ e' : P ⟶ Q, (F.functor R).map e' = (F.functor R).map e₁ →
        ∀ (S : CommAlgCat.{u} R) (x : c.A ⟶ S), mapFrame e' (b.frame x) = d.frame x := by
      intro e' he' S x
      rw [c.solution_frame, c.solution_frame, ← he', ← F.map_point, Category.comp_id]
    exact (he e₁ (k e₁ rfl)).trans (he e₂ (k e₂ h.symm)).symm

theorem essSurj_of_cocycleDescent (hD : CocycleDescentStatement.{u}) (R : CommRingCat.{u}) :
    (F.functor R).EssSurj where
  mem_essImage X := by
    obtain ⟨c⟩ := nonempty_chart X
    obtain ⟨P, ⟨b⟩⟩ := hD R r c.A c.faithfullyFlat c.cocycle
    obtain ⟨q, hq⟩ : ∃ q : Point ((F.functor R).obj P) (test c.A),
        F.point P (test c.A) q = b.frame (𝟙 c.A) :=
      ⟨_, Equiv.apply_symm_apply _ _⟩
    let ψ : X.X ⟶ ((F.functor R).obj P).X := c.iso.inv ≫ q
    have hb : ∀ {S : CommAlgCat.{u} R} (x : c.A ⟶ S),
        F.point P (test S) (c.pt x ≫ ψ) = b.frame x := by
      intro S x
      have hx : c.pt x ≫ ψ = testMap x ≫ q := by
        simp only [Chart.pt, ψ, Category.assoc, Iso.hom_inv_id_assoc]
      rw [hx, F.point_testMap, hq, ← b.natural, Category.id_comp]
    have haff : ∀ {S : CommAlgCat.{u} R} (g : Over.mk (Spec.map (test S)) ⟶ (group R r).X)
        (u : Point X (test S)), (g • u) ≫ ψ = g • (u ≫ ψ) := by
      intro S g u
      obtain ⟨x, rfl⟩ := c.pt_surjective u
      obtain ⟨y, hy⟩ := c.pt_surjective (g • c.pt x)
      have hg : g = torsorDiff X.isIso_leftSMul (c.pt x) (c.pt y) := eq_torsorDiff _ hy.symm
      apply (F.point P (test S)).injective
      have e₁ : F.point P (test S) ((g • c.pt x) ≫ ψ) = b.frame y := by
        rw [← hy]
        exact hb y
      have e₂ : F.point P (test S) (g • (c.pt x ≫ ψ)) =
          act (matrix r (test S) g) (F.point P (test S) (c.pt x ≫ ψ)) :=
        F.equivariant P (test S) g (c.pt x ≫ ψ)
      rw [e₁, e₂, hb, b.transition x y, Chart.cocycle_matrix, hg]
    have : IsAffine (group R r).X.left := isAffine_of_isAffineHom (group R r).X.hom
    have : IsAffine ((group R r).X ⊗ X.X).left :=
      inferInstanceAs (IsAffine (pullback (group R r).X.hom X.X.hom))
    have hψ : ∀ {Z : Over (Spec R)} (g : Z ⟶ (group R r).X) (x : Z ⟶ X.X),
        (g • x) ≫ ψ = g • (x ≫ ψ) :=
      fun g x => equivariant_of_affine ψ haff g x
    have : IsIso ψ := FppfTorsor.isIso_of_equivariant X ((F.functor R).obj P) ψ hψ
    let e : X ⟶ (F.functor R).obj P := (⟨asIso ψ, hψ⟩ : FppfTorsor.Hom X ((F.functor R).obj P))
    exact ⟨P, ⟨(asIso e).symm⟩⟩

/-- The frame realization is an equivalence, given effective descent of cocycles and the
recognition of module isomorphisms from frames. -/
theorem equivalence_of (hD : CocycleDescentStatement.{u}) (hR : RecognitionStatement.{u}) :
    EquivalenceStatement.{u} := by
  intro r F R
  have := full_of_recognition F hR R
  have := faithful_of_recognition F hR R
  have := essSurj_of_cocycleDescent F hD R
  exact { }

/-- Every frame realization over an affine base `Spec R` is an equivalence between the groupoid
of finite projective `R`-modules of constant rank `r` and fppf `GL_r`-torsors over `Spec R`. -/
theorem equivalence : EquivalenceStatement.{u} :=
  equivalence_of cocycleDescent recognition

end GLFrame

end Langlands.GroupScheme
