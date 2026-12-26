import Langlands.Ngo.Hitchin.RigidifiedEvaluation
import Langlands.Ngo.Hitchin.TorusEvaluation
import Langlands.Ngo.Hitchin.MarkedSplitCameralProof
import Langlands.GroupScheme.Dynamic.Uniqueness

/-! # Detection of centralizer sections on the marked cameral fibre -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.TorusEvaluation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {B : Scheme.{u}} {X A : Over B} {T C P : Over X.left}
  {rs : C.left.Opens} {π : T ⟶ C} {J : CommGroupScheme C.left} {M : Type u} [AddCommGroup M]
  {a : Parameter X C A} (e : TorusEvaluation X π P J M a)
  {H : RegularTorusChart rs π P J M} (he : e.Extends H)

local notation "U₀" => Over.mk (Over.Hom.left a)
local notation "J₀" => centralizer X J a

private def onTest (V : Over (family X A).left) (s : U₀ ⟶ J.X) : V ⟶ (J₀).X :=
  (baseChangePointsEquiv a.left J.toGrp V).symm (testProjection U₀ V ≫ s)

private lemma onTest_left (V : Over (family X A).left) (s : U₀ ⟶ J.X) :
    (onTest V s).left ≫ pullback.fst J.X.hom a.left = V.hom ≫ s.left :=
  congrArg Over.Hom.left ((baseChangePointsEquiv a.left J.toGrp V).apply_symm_apply
    (testProjection U₀ V ≫ s))

variable {V : Over (family X A).left} (F : RegularTorusFrame ⊤ π P ((Over.map a.left).obj V))

/-- Characters of a global section in the given frame on a cover. -/
def characters (s : U₀ ⟶ J.X) : Multiplicative M →* Γ(V.left, ⊤)ˣ :=
  e.ev F (onTest V s)

private lemma ev_restrict {W : Over (family X A).left} (f : W ⟶ V) {s t : U₀ ⟶ J.X}
    (h : e.characters F s = e.characters F t) :
    e.ev (F.restrict ((Over.map a.left).map f)) (f ≫ onTest V s) =
      e.ev (F.restrict ((Over.map a.left).map f)) (f ≫ onTest V t) := by
  apply MonoidHom.ext
  intro m
  obtain ⟨χ, rfl⟩ := Multiplicative.ofAdd.surjective m
  unfold characters at h
  rw [e.natural, e.natural, h]

include he in
/-- A compatible evaluation into a torus on a flat surjective cover detects
sections when the regular open is schematically dense. -/
theorem characters_injective [IsSeparated J.X.hom] [Flat V.hom] [Surjective V.hom]
    [QuasiCompact (regularOpen X rs a).ι]
    [IsSchemeTheoreticallyDominant (regularOpen X rs a).ι] :
    Function.Injective (e.characters F) := by
  intro s t h
  let O := regularOpen X rs a
  let W := Over.mk (pullback.snd O.ι V.hom ≫ V.hom)
  let f : W ⟶ V := Over.homMk (pullback.snd O.ι V.hom) rfl
  let L := F.restrict ((Over.map a.left).map f)
  have hr : Set.range ((Over.map a.left).obj W).hom ⊆ rs := by
    rintro _ ⟨x, rfl⟩
    change (pullback.snd O.ι V.hom ≫ V.hom) x ∈ O
    rw [← pullback.condition, Scheme.Hom.comp_apply]
    exact (pullback.fst O.ι V.hom x).property
  let R : RegularTorusFrame rs π P ((Over.map a.left).obj W) :=
    ⟨L.b, L.w, L.toral, hr, L.outer⟩
  have h' : f ≫ onTest V s = f ≫ onTest V t := by
    apply (H.chart X a W R).injective
    rw [← he, ← he]
    exact e.ev_restrict F f h
  have heq : V.hom ≫ s.left = V.hom ≫ t.left := by
    refine Langlands.GroupScheme.ext_of_isSchemeTheoreticallyDominant J.X.hom ?_
      (pullback.snd O.ι V.hom) ?_
    · rw [Category.assoc, Category.assoc, Over.w, Over.w]
    · rw [← onTest_left V s, ← onTest_left V t, ← Category.assoc, ← Category.assoc]
      exact congrArg (fun i => i.left ≫ pullback.fst J.X.hom a.left) h'
  have : Epi V.hom := Flat.epi_of_flat_of_surjective _
  exact Over.OverMorphism.ext ((cancel_epi V.hom).mp heq)

include he F in
/-- It suffices that regular functions on the framing cover be detected on
the inverse image of the mark. -/
theorem restriction_injective [IsSeparated J.X.hom] [Flat V.hom] [Surjective V.hom]
    [QuasiCompact (regularOpen X rs a).ι]
    [IsSchemeTheoreticallyDominant (regularOpen X rs a).ι] (Z : Over (family X A).left)
    (hZ : Function.Injective (pullback.fst V.hom Z.hom).appTop) :
    Function.Injective (fun s : U₀ ⟶ J.X => testProjection U₀ Z ≫ s) := by
  intro s t h
  let W := Over.mk (pullback.fst V.hom Z.hom ≫ V.hom)
  let f : W ⟶ V := Over.homMk (pullback.fst V.hom Z.hom) rfl
  have h' : f ≫ onTest V s = f ≫ onTest V t := by
    apply (baseChangePointsEquiv a.left J.toGrp W).injective
    apply Over.OverMorphism.ext
    have em : Z.hom ≫ s.left = Z.hom ≫ t.left := congrArg Over.Hom.left h
    change (pullback.fst V.hom Z.hom ≫ (onTest V s).left) ≫ pullback.fst J.X.hom a.left =
      (pullback.fst V.hom Z.hom ≫ (onTest V t).left) ≫ pullback.fst J.X.hom a.left
    rw [Category.assoc, Category.assoc, onTest_left, onTest_left, pullback.condition_assoc,
      pullback.condition_assoc, em]
  apply e.characters_injective he F
  apply MonoidHom.ext
  intro m
  obtain ⟨χ, rfl⟩ := Multiplicative.ofAdd.surjective m
  apply Units.ext
  apply hZ
  have hu := e.natural F f (onTest V s) χ
  rw [h', e.natural] at hu
  exact congrArg Units.val hu.symm

include he in
/-- The split cameral cover carries both lifts tautologically. -/
theorem split_restriction_injective [IsSeparated J.X.hom]
    [Flat π.left] [Surjective π.left] [Flat P.hom] [Surjective P.hom]
    [QuasiCompact (regularOpen X rs a).ι]
    [IsSchemeTheoreticallyDominant (regularOpen X rs a).ι] (Z : Over (family X A).left)
    (hZ : Function.Injective (pullback.fst (splitCameralCover X P π a).hom Z.hom).appTop) :
    Function.Injective (fun s : U₀ ⟶ J.X => testProjection U₀ Z ≫ s) := by
  let W := splitCameralCover X P π a
  have : Surjective W.hom := MarkedSplitCameralProof.split_surjective X a π
  let l : W ⟶ Over.mk (𝟙 W.left ≫ W.hom) :=
    Over.homMk (𝟙 W.left) (by simp)
  let F := RegularTorusFrame.ofLift (π := π) (P := P) (a := a) (𝟙 W.left)
    (range_subset_regularOpen_top W) l
  exact e.restriction_injective he F Z hZ

variable (x : A ⟶ X) (R : Over A.left)
local notation "a₁" => testParameter X a R
local notation "Z₁" => markedTest X (testProjection A R ≫ x)

/-- Evaluation on the actual marked test curve is injective if functions
on its split cameral cover are detected on the marked fibre. -/
theorem marked_injective [IsSeparated J.X.hom] [Flat π.left] [Surjective π.left]
    [Flat P.hom] [Surjective P.hom] [QuasiCompact (regularOpen X rs a₁).ι]
    [IsSchemeTheoreticallyDominant (regularOpen X rs a₁).ι]
    (ev : TorusEvaluation X π P J M a₁) (h : ev.Extends H)
    (hz : Function.Injective (pullback.fst (splitCameralCover X P π a₁).hom (Z₁).hom).appTop) :
    Function.Injective (markedEvaluation X J a x R) :=
  ev.split_restriction_injective h Z₁ hz

end Langlands.Ngo.Hitchin.TorusEvaluation
