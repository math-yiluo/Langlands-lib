import Langlands.GroupScheme.Loop.CameralFrameMap
import Langlands.GroupScheme.Loop.SectionTangent

/-! # Lie transport by framed cameral covers and its reduction -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.Ngo Langlands.Ngo.Cameral
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u v w z

namespace Langlands.GroupScheme.Loop.CameralFrameMap

open Langlands.GroupScheme.Lie SectionTangent ActionStabilizer

variable {k : Type u} [Field k] {I : Type w} [Finite I] {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D : Type v} [Group D] {ρ : EtaleRightTorsor S D}
  {a : D →* P.Aut} {A : ToralTwist f ρ a}
  {T U V : Over S} {c d : T ⟶ A.base.bundle} (F : CameralFrameMap d c)

private theorem ext_map {F F' : CameralFrameMap d c}
    (h : ∀ {U} (g : U ⟶ T) {b b'} (hd : g ≫ d = b) (hc : g ≫ c = b') (p : Frame A (.id ρ) b),
      F.map g hd hc p = F'.map g hd hc p) : F = F' := by
  cases F
  cases F'
  congr 1
  funext U g b b' hd hc p
  exact h g hd hc p

private theorem same_map {l l' : U ⟶ T} (hl : l = l') {b b' : U ⟶ A.base.bundle}
    (h : l ≫ d = b) (h' : l ≫ c = b') (t : l' ≫ d = b) (t' : l' ≫ c = b')
    (p : Frame A (.id ρ) b) : F.map l h h' p = F.map l' t t' p := by
  subst l'
  rfl

private theorem proj_comp (g : U ⟶ T) {b : U ⟶ A.base.bundle} (hc : g ≫ c = b) :
    infinitesimalMap g ≫ infinitesimalProj T ≫ c = infinitesimalProj U ≫ b := by
  rw [infinitesimalMap_proj_assoc, hc]

theorem restrict_thickening (g : U ⟶ T) {b b' : U ⟶ A.base.bundle}
    (hd : g ≫ d = b) (hc : g ≫ c = b') :
    (F.restrict (infinitesimalProj T) rfl rfl).restrict (infinitesimalMap g)
      (proj_comp g hd) (proj_comp g hc) =
        (F.restrict g hd hc).restrict (infinitesimalProj U) rfl rfl := by
  apply ext_map
  intro V l z z' hz hz' p
  exact F.same_map (show (l ≫ infinitesimalMap g) ≫ infinitesimalProj T =
      (l ≫ infinitesimalProj U) ≫ g by rw [Category.assoc, infinitesimalMap_proj, Category.assoc])
    _ _ _ _ p

variable {M : GroupScheme A.base.bundle.left} {e : Evaluation A M} (he : e.IsRoot)

private theorem zero_comp (c : T ⟶ A.base.bundle) :
    infinitesimalZero T ≫ infinitesimalProj T ≫ c = c := by
  rw [← Category.assoc, zero_proj, Category.id_comp]

/-- Transport a Lie vector using evaluation on the entire infinitesimal thickening. -/
def pullTangent (x : relativeKernel M (Over.mk c.left)) : relativeKernel M (Over.mk d.left) := by
  let H := F.restrict (infinitesimalProj T) rfl rfl
  refine ⟨H.pull he x.val, ?_⟩
  have h := H.pull_naturality he x.val (infinitesimalZero T) (zero_comp d) (zero_comp c)
  refine h.trans ?_
  change (H.restrict _ (zero_comp d) (zero_comp c)).pull he
    (infinitesimalZero (Over.mk c.left) ≫ x.val) = 1
  rw [x.property, map_one]

theorem pullTangent_naturality (x : relativeKernel M (Over.mk c.left))
    (g : U ⟶ T) {b b' : U ⟶ A.base.bundle} (hd : g ≫ d = b) (hc : g ≫ c = b') :
    relativeKernelMap M (overParameter g hd) (F.pullTangent he x) =
      (F.restrict g hd hc).pullTangent he (relativeKernelMap M (overParameter g hc) x) := by
  apply Subtype.ext
  have h := (F.restrict (infinitesimalProj T) rfl rfl).pull_naturality he x.val
    (infinitesimalMap g) (proj_comp g hd) (proj_comp g hc)
  rw [F.restrict_thickening g hd hc] at h
  exact h

/-- Character formula on any infinitesimal test over the given base. -/
theorem eval_pullTangent (x : relativeKernel M (Over.mk c.left))
    (g : U ⟶ infinitesimal T) {b b' : U ⟶ A.base.bundle}
    (hd : g ≫ infinitesimalProj T ≫ d = b) (hc : g ≫ infinitesimalProj T ≫ c = b')
    (p : Frame A (.id ρ) b) :
    e.eval p (overParameter g hd ≫ (F.pullTangent he x).val) =
      e.eval (F.map (g ≫ infinitesimalProj T) ((Category.assoc _ _ _).trans hd)
        ((Category.assoc _ _ _).trans hc) p) (overParameter g hc ≫ x.val) :=
  (F.restrict (infinitesimalProj T) rfl rfl).eval_pull he x.val g hd hc p

private theorem map_identity (g : U ⟶ T) (h : g ≫ d = g ≫ c) (hi : F.IdentityOver g h)
    (m : V ⟶ U) {z : V ⟶ A.base.bundle} (hz : m ≫ g ≫ c = z) (p : Frame A (.id ρ) z) :
    (F.restrict g h rfl).map m hz hz p = p := by
  subst z
  exact hi m p

theorem pullTangent_eq_of_identity (x : relativeKernel M (Over.mk c.left))
    (g : U ⟶ T) (h : g ≫ d = g ≫ c) (hi : F.IdentityOver g h) :
    relativeKernelMap M (overParameter g h) (F.pullTangent he x) =
      relativeKernelMap M (overParameter g (c := c) rfl) x := by
  rw [F.pullTangent_naturality he x g h rfl]
  let y := relativeKernelMap M (overParameter g (c := c) rfl) x
  let H := (F.restrict g h rfl).restrict (infinitesimalProj U) rfl rfl
  apply Subtype.ext
  change H.pull he y.val = y.val
  apply (he (.id ρ) _).1
  rw [pull_spec]
  apply Subtype.ext
  funext V l p
  have hm : H.map l rfl rfl p = p := by
    have h₀ : (l ≫ infinitesimalProj U) ≫ g ≫ c = l ≫ infinitesimalProj U ≫ g ≫ c :=
      Category.assoc _ _ _
    exact F.map_identity g h hi _ h₀ p
  exact congrArg (fun q => (e.inFrames (.id ρ) (infinitesimalProj U ≫ g ≫ c) y.val).val _ l q) hm

section Ambient

variable {G : GroupScheme S} [b : ModObj G.X V] (ε : A.base.bundle ⟶ V)
  (L : LieChart G V) {E : Evaluation A (fibreGroup b ε)} (hE : E.IsRoot)

/-- The ambient Lie vector defined by transport of a centralizer tangent. -/
def vector (j : relativeKernel (fibreGroup b ε) (Over.mk c.left)) : T ⟶ V :=
  (L.points T).symm (differential ε d (F.pullTangent hE j))

theorem vector_points (j : relativeKernel (fibreGroup b ε) (Over.mk c.left)) :
    L.points T (F.vector ε L hE j) = differential ε d (F.pullTangent hE j) :=
  Equiv.apply_symm_apply _ _

theorem vector_naturality (j : relativeKernel (fibreGroup b ε) (Over.mk c.left))
    (g : U ⟶ T) {z z' : U ⟶ A.base.bundle} (hd : g ≫ d = z) (hc : g ≫ c = z') :
    g ≫ F.vector ε L hE j = (F.restrict g hd hc).vector ε L hE
      (relativeKernelMap (fibreGroup b ε) (overParameter g hc) j) := by
  apply (L.points U).injective
  apply Subtype.ext
  rw [L.naturality, vector_points, vector_points]
  have hs := differential_comp ε d g hd (F.pullTangent hE j)
  refine (congrArg Subtype.val hs.symm).trans ?_
  exact congrArg (fun y => (differential ε z y).val) (F.pullTangent_naturality hE j g hd hc)

theorem vector_reduction (j : relativeKernel (fibreGroup b ε) (Over.mk c.left))
    (hj : differential ε c j = L.points T (c ≫ ε))
    (g : U ⟶ T) (h : g ≫ d = g ≫ c) (hi : F.IdentityOver g h) :
    g ≫ F.vector ε L hE j = g ≫ c ≫ ε := by
  apply (L.points U).injective
  apply Subtype.ext
  rw [L.naturality, L.naturality, F.vector_points, ← hj]
  suffices hh : relativeKernelMap G g (differential ε d (F.pullTangent hE j)) =
      relativeKernelMap G g (differential ε c j) from congrArg Subtype.val hh
  rw [← differential_comp ε d g h, ← differential_comp ε c g rfl]
  exact congrArg (differential ε (g ≫ c)) (F.pullTangent_eq_of_identity hE j g h hi)

end Ambient
end Langlands.GroupScheme.Loop.CameralFrameMap
