import Langlands.AlgebraicGeometry.BundlePatch.Sections
import Langlands.AlgebraicGeometry.Modules.CoherentGraph
import Langlands.AlgebraicGeometry.Modules.OpenCoverModuleGluingProof
import Langlands.GroupScheme.TorsorCartier.Charts

/-! # The sheaf of matching pairs and its universal property -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite Function
open AlgebraicGeometry.Scheme.Modules Langlands.Scheme.Modules

namespace Langlands.AlgebraicGeometry.BundlePatch

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {S T : Scheme.{u}} {U D K : Over S} {i : K ⟶ U} {j : K ⟶ D}

/-- The adjoint of a map out of the inverse image. -/
abbrev adj (f : T ⟶ S) {M : S.Modules} {N : T.Modules} (a : (pullback f).obj M ⟶ N) :=
  (pullbackPushforwardAdjunction f).homEquiv _ _ a

lemma adj_app (f : T ⟶ S) {M : S.Modules} {N : T.Modules} (a : (pullback f).obj M ⟶ N)
    (V : S.Opens) (m : Γ(M, V)) :
    (adj f a).app V m = a.app (f ⁻¹ᵁ V) (sectionPullback f M V m) := rfl

/-- Restriction from a direct image to the direct image from the overlap. -/
def edge (i : K ⟶ U) (A : U.left.Modules) :
    (pushforward U.hom).obj A ⟶ (pushforward K.hom).obj ((pullback i.left).obj A) :=
  (pushforward U.hom).map ((pullbackPushforwardAdjunction i.left).unit.app A) ≫
    (pushforwardComp i.left U.hom).hom.app _ ≫ (pushforwardCongr (Over.w i)).hom.app _

lemma edge_app (i : K ⟶ U) (A : U.left.Modules) (V : S.Opens) (a : Γ(A, U.hom ⁻¹ᵁ V)) :
    (edge i A).app V a = sectionPullbackLE i.left A (AffinePatching.preimage i V).ge a := rfl

lemma overlap_app (i : K ⟶ U) (j : K ⟶ D) (M : S.Modules) (V : S.Opens) (m : Γ(M, V)) :
    ((overlapIso i j).hom.app M).app (K.hom ⁻¹ᵁ V)
      ((edge i _).app V (sectionPullback U.hom M V m)) =
      (edge j _).app V (sectionPullback D.hom M V m) := by
  have h := squarePullbackIso_hom_sectionPullbackLE D.hom i.left j.left U.hom
    ((Over.w i).trans (Over.w j).symm) M (le_refl (U.hom ⁻¹ᵁ V)) (le_refl (D.hom ⁻¹ᵁ V))
    (AffinePatching.preimage i V).ge (AffinePatching.preimage j V).ge m
  rw [sectionPullbackLE_self, sectionPullbackLE_self] at h
  exact h

private lemma edge_ext (i : K ⟶ U) {M : S.Modules} {N : K.left.Modules}
    (a b : (pullback i.left).obj ((pullback U.hom).obj M) ⟶ N)
    (h : ∀ (V : S.Opens) (m : Γ(M, V)),
      a.app (K.hom ⁻¹ᵁ V) ((edge i _).app V (sectionPullback U.hom M V m)) =
      b.app (K.hom ⁻¹ᵁ V) ((edge i _).app V (sectionPullback U.hom M V m))) : a = b := by
  apply ((pullbackPushforwardAdjunction i.left).homEquiv _ _).injective
  apply ((pullbackPushforwardAdjunction U.hom).homEquiv _ _).injective
  apply Scheme.Modules.hom_ext
  intro V
  ext m
  have H : ∀ (W : K.left.Opens) (e : W = i.left ⁻¹ᵁ U.hom ⁻¹ᵁ V),
      a.app W (sectionPullbackLE i.left _ e.le (sectionPullback U.hom M V m)) =
      b.app W (sectionPullbackLE i.left _ e.le (sectionPullback U.hom M V m)) ↔
      a.app (i.left ⁻¹ᵁ U.hom ⁻¹ᵁ V) (sectionPullback i.left _ _ (sectionPullback U.hom M V m)) =
      b.app (i.left ⁻¹ᵁ U.hom ⁻¹ᵁ V) (sectionPullback i.left _ _ (sectionPullback U.hom M V m)) := by
    intro W e
    subst W
    rw [sectionPullbackLE_self]
  exact (H _ (AffinePatching.preimage i V).symm).mp (h V m)

lemma edge_naturality (i : K ⟶ U) {A A' : U.left.Modules} (a : A ⟶ A')
    (V : S.Opens) (x : Γ(A, U.hom ⁻¹ᵁ V)) :
    ((pullback i.left).map a).app (K.hom ⁻¹ᵁ V) ((edge i A).app V x) =
      (edge i A').app V (a.app (U.hom ⁻¹ᵁ V) x) :=
  pullback_map_app_sectionPullbackLE i.left a (AffinePatching.preimage i V).ge x

variable (X : Comparison i j)

/-- The left edge followed by the given comparison on the overlap. -/
def compareEdge : (pushforward U.hom).obj X.left ⟶
    (pushforward K.hom).obj ((pullback j.left).obj X.right) :=
  edge i X.left ≫ (pushforward K.hom).map X.hom

lemma compareEdge_app (V : S.Opens) (x : Γ(X.left, U.hom ⁻¹ᵁ V)) :
    (compareEdge X).app V x = X.hom.app (K.hom ⁻¹ᵁ V) ((edge i X.left).app V x) := rfl

/-- The comma condition expressed in terms of direct images. -/
lemma compatible_iff {M : S.Modules} (a : (pullback U.hom).obj M ⟶ X.left)
    (b : (pullback D.hom).obj M ⟶ X.right) :
    (pullback i.left).map a ≫ X.hom = (overlapIso i j).hom.app M ≫ (pullback j.left).map b ↔
    adj U.hom a ≫ compareEdge X = adj D.hom b ≫ edge j X.right := by
  constructor
  · intro h
    apply Scheme.Modules.hom_ext
    intro V
    ext m
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, adj_app, compareEdge_app]
    rw [← edge_naturality i a, ← edge_naturality j b, ← overlap_app i j]
    exact congrArg (fun k => Scheme.Modules.Hom.app k (K.hom ⁻¹ᵁ V)
      ((edge i _).app V (sectionPullback U.hom M V m))) h
  · intro h
    apply edge_ext i
    intro V m
    have e := congrArg (fun k => Scheme.Modules.Hom.app k V m) h
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, adj_app, compareEdge_app] at e
    rw [← edge_naturality i a, ← edge_naturality j b, ← overlap_app i j] at e
    exact e

/-- The sheaf on the base whose sections are the matching pairs. -/
def glue : S.Modules := Limits.pullback (compareEdge X) (edge j X.right)

def fst : glue X ⟶ (pushforward U.hom).obj X.left := Limits.pullback.fst _ _
def snd : glue X ⟶ (pushforward D.hom).obj X.right := Limits.pullback.snd _ _

lemma condition : fst X ≫ compareEdge X = snd X ≫ edge j X.right := Limits.pullback.condition

lemma pairs (V : S.Opens) :
    Pairs ((fst X).app V) ((snd X).app V) ((compareEdge X).app V) ((edge j X.right).app V) := by
  have h := (IsPullback.of_hasPullback (compareEdge X) (edge j X.right)).map
    (OpenCoverModuleGluing.secFun V)
  refine ⟨fun m => congrArg (fun k => Scheme.Modules.Hom.app k V m) (condition X), ?_⟩
  intro x y e
  obtain ⟨m, hm, hm'⟩ := Limits.Types.exists_of_isPullback h x y e
  exact ⟨m, ⟨hm, hm'⟩, fun n hn => Limits.Types.ext_of_isPullback h
    (hn.1.trans hm.symm) (hn.2.trans hm'.symm)⟩

lemma glue_qc [IsAffineHom U.hom] [IsAffineHom D.hom] [IsAffineHom K.hom]
    [X.left.IsQuasicoherent] [X.right.IsQuasicoherent] : (glue X).IsQuasicoherent := by
  have := Modules.QuasicoherentLocal.isQuasicoherent_pushforward U.hom X.left
  have := Modules.QuasicoherentLocal.isQuasicoherent_pushforward D.hom X.right
  have := Modules.QuasicoherentLocal.isQuasicoherent_pushforward K.hom ((pullback j.left).obj X.right)
  exact Modules.QuasicoherentLocal.isQuasicoherent_pullback (compareEdge X) (edge j X.right)

/-- Comparison to the original data, given by the two adjoint projections. -/
def comparison : (compareModules i j).obj (glue X) ⟶ X where
  left := ((pullbackPushforwardAdjunction U.hom).homEquiv _ _).symm (fst X)
  right := ((pullbackPushforwardAdjunction D.hom).homEquiv _ _).symm (snd X)
  w := by
    apply (compatible_iff X _ _).mpr
    simpa only [adj, Equiv.apply_symm_apply] using condition X

lemma adj_left : adj U.hom (comparison X).left = fst X := Equiv.apply_symm_apply _ _
lemma adj_right : adj D.hom (comparison X).right = snd X := Equiv.apply_symm_apply _ _

variable {X} {M : S.Modules}

/-- Factor a map of comparisons through the sheaf of pairs. -/
def lift (f : (compareModules i j).obj M ⟶ X) : M ⟶ glue X :=
  Limits.pullback.lift _ _ ((compatible_iff X f.left f.right).mp f.w)

lemma lift_fst (f : (compareModules i j).obj M ⟶ X) :
    lift f ≫ fst X = adj U.hom f.left := Limits.pullback.lift_fst _ _ _
lemma lift_snd (f : (compareModules i j).obj M ⟶ X) :
    lift f ≫ snd X = adj D.hom f.right := Limits.pullback.lift_snd _ _ _

lemma lift_injective : Injective (lift (M := M) (X := X)) := by
  intro f g e
  ext1
  · apply ((pullbackPushforwardAdjunction U.hom).homEquiv _ _).injective
    change adj U.hom f.left = adj U.hom g.left
    rw [← lift_fst, ← lift_fst, e]
  · apply ((pullbackPushforwardAdjunction D.hom).homEquiv _ _).injective
    change adj D.hom f.right = adj D.hom g.right
    rw [← lift_snd, ← lift_snd, e]

def unit (i : K ⟶ U) (j : K ⟶ D) (M : S.Modules) :
    M ⟶ glue ((compareModules i j).obj M) := lift (𝟙 _)

lemma lift_map {N : S.Modules} (i : K ⟶ U) (j : K ⟶ D) (a : M ⟶ N) :
    lift ((compareModules i j).map a) = a ≫ unit i j N := by
  apply Limits.pullback.hom_ext
  · change _ ≫ fst _ = _ ≫ fst _
    rw [lift_fst, Category.assoc, unit, lift_fst]
    have h := (pullbackPushforwardAdjunction U.hom).homEquiv_naturality_left a (𝟙 ((pullback U.hom).obj N))
    rw [Category.comp_id] at h
    exact h
  · change _ ≫ snd _ = _ ≫ snd _
    rw [lift_snd, Category.assoc, unit, lift_snd]
    have h := (pullbackPushforwardAdjunction D.hom).homEquiv_naturality_left a (𝟙 ((pullback D.hom).obj N))
    rw [Category.comp_id] at h
    exact h

end Langlands.AlgebraicGeometry.BundlePatch
