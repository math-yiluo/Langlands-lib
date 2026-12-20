import Langlands.Endoscopy.CoTempered.StarCompact

/-! # The selected standard inclusion under refinement -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.SortedModel
open Langlands.Endoscopy.Classification GenericIntertwining Aubert.General
open Induction.BinaryTensor _root_.CategoryTheory MeasureTheory
open scoped TensorProduct

universe u g r i o
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

section
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] (Q : Parabolic G)

def coarse (hc : IsClosed (Q.P : Set G)) (h : Continuous Q.split.projection) :
    ParabolicModel G Q.M where
  P := Q.P
  closed := hc
  project := Q.split.projection
  lift := Subgroup.inclusion Q.split.levi_le
  section_eq := Q.split.projection_levi
  contProject := h
  contLift := continuous_subtype_val.subtype_mk _
  half := Q.half

variable {H : Type g} [Group H] [TopologicalSpace H] {V : Type r} [AddCommGroup V] [Module ℂ V]
  {P : ParabolicModel G H} {hc : IsClosed (Q.P : Set G)} {h : Continuous Q.split.projection}
  {e : Q.M ≃ₜ* H} {T : SmoothRep.{0,g,r} ℂ Q.M} {σ : Representation ℂ H V}

def changeValues (hP : P = (coarse Q hc h).reindex e) (b : T.representation.Equiv
    (σ.comp e.toMonoidHom)) : (Q.ind T.representation).Equiv (P.ind σ) := by
  subst P
  exact ParabolicModel.indReindex e σ b (coarse Q hc h)

theorem changeValues_eval (hP : P = (coarse Q hc h).reindex e) (b : T.representation.Equiv
    (σ.comp e.toMonoidHom)) (f : Q.sections T.representation) (x : G) :
    (changeValues Q hP b f).1.1 x = b (f.1.1 x) := by
  subst P
  rfl

end

variable {X : StarData.{u,g,max g r,i,o}} [NonarchimedeanGroup X.G]
  {A : SortedModel X} {Q : Parabolic X.G}

/-- In the coarse Levi, the two inducing spaces in product coordinates
are the positive GL factors tensored with the selected residual member
and with its ambient induction, respectively. -/
structure Refined (A : SortedModel X) (Q : Parabolic X.G) where
  O : OuterParabolic Q.P Q.M Q.N
  closed : IsClosed (Q.P : Set X.G)
  S : Refinement O
  π : SmoothRep.{0,g,max g r} ℂ S.M
  T : SmoothRep.{0,g,max g r} ℂ Q.M
  e : Q.M ≃ₜ* (A.H × X.residual.group.X)
  model : A.P = (coarse Q closed O.continuous).reindex e
  small : T.representation.Equiv ((external A.ρ X.τ.representation).comp e.toMonoidHom)
  large : (S.inside π).representation.Equiv
    ((external A.ρ A.Y.representation).comp e.toMonoidHom)

namespace Refined
variable (C : Refined A Q)

abbrev F : Parabolic X.G := ⟨C.S.P, C.S.M, C.S.N, C.S.split, C.S.closed⟩

def tensor {V W : Type (max g r)} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ X.residual.group.X V} {τ : Representation ℂ X.residual.group.X W}
    (t : σ.IntertwiningMap τ) :
    Representation.IntertwiningMap ((external A.ρ σ).comp C.e.toMonoidHom)
      ((external A.ρ τ).comp C.e.toMonoidHom) :=
  let f := Representation.IntertwiningMap.id
    (A.ρ.comp (MonoidHom.fst A.H X.residual.group.X))
  let d : Representation.IntertwiningMap (σ.comp (MonoidHom.snd A.H X.residual.group.X))
      (τ.comp (MonoidHom.snd A.H X.residual.group.X)) :=
    ⟨t.toLinearMap, fun x => t.isIntertwining' x.2⟩
  ⟨(f.tensor d).toLinearMap, fun m => (f.tensor d).isIntertwining' (C.e m)⟩

def j : C.T ⟶ C.S.inside C.π := SmoothRep.ofHom
  (C.large.symm.toIntertwiningMap.comp ((C.tensor A.ι).comp C.small.toIntertwiningMap))

def p : C.S.inside C.π ⟶ C.T := SmoothRep.ofHom
  (C.small.symm.toIntertwiningMap.comp ((C.tensor A.pr).comp C.large.toIntertwiningMap))

theorem split : C.j ≫ C.p = 𝟙 C.T := by
  rw [← SmoothRep.ofHom_hom (C.j ≫ C.p), ← SmoothRep.ofHom_hom (𝟙 C.T)]
  apply congrArg (SmoothRep.ofHom (A := C.T) (B := C.T))
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  change C.small.symm (TensorProduct.map LinearMap.id A.pr.toLinearMap
    (C.large (C.large.symm (TensorProduct.map LinearMap.id A.ι.toLinearMap (C.small v))))) = v
  have h : A.pr.toLinearMap.comp A.ι.toLinearMap = LinearMap.id := LinearMap.ext A.split
  rw [Representation.Equiv.apply_symm_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
    h, LinearMap.id_comp, TensorProduct.map_id, LinearMap.id_apply, Representation.Equiv.symm_apply_apply]

abbrev I := normalizedInductionFunctor.{g,max g r} C.O.split C.O.closedRadical

def standard : (C.I.obj C.T).representation.Equiv X.std.act :=
  (changeValues Q C.model C.small).trans A.standard.symm

def full : (C.I.obj (C.S.inside C.π)).representation.Equiv A.P₂.act :=
  changeValues Q C.model C.large

theorem selected (f : C.I.obj C.T) :
    A.into (C.standard f) = C.full (SmoothRep.hom (C.I.map C.j) f) := by
  change A.residualMap A.ι (A.standard (A.standard.symm (changeValues Q C.model C.small f))) =
    changeValues Q C.model C.large _
  rw [Representation.Equiv.apply_symm_apply]
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change TensorProduct.map LinearMap.id A.ι.toLinearMap
    ((changeValues Q C.model C.small f).1.1 x) =
    (changeValues Q C.model C.large (SmoothRep.hom (C.I.map C.j) f)).1.1 x
  rw [changeValues_eval, changeValues_eval]
  exact (C.large.toLinearEquiv.apply_symm_apply
    (TensorProduct.map LinearMap.id A.ι.toLinearMap (C.small (f.1.1 x)))).symm

variable [SecondCountableTopology X.G]

def source : A.P₂.act.Equiv (C.F.ind C.π.representation) :=
  C.full.symm.trans (C.S.expand C.π).symm

theorem expand_source (f : C.I.obj C.T) :
    C.S.expand C.π (C.source (A.into (C.standard f))) = SmoothRep.hom (C.I.map C.j) f := by
  rw [C.selected]
  change C.S.expand C.π ((C.S.expand C.π).symm (C.full.symm (C.full _))) = _
  rw [Representation.Equiv.apply_symm_apply, Representation.Equiv.symm_apply_apply]

/-- Use the actual reordering integral in the fine induction and the split
map on the residual representation in the coarse induction. -/
theorem reordering (D : A.Decomposition) (paired : X.I.act.IntertwiningMap X.I.act)
    (V : Column A.P₂ X.I) {B : Subgroup X.G} {E : Parabolic X.G} {w : Lift C.F E}
    [MeasurableSpace w.domain] [BorelSpace w.domain] (μ : Measure w.domain)
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (J : (C.F.ind C.π.representation).IntertwiningMap (E.ind (w.act C.π.representation)))
    (e₁ : V.P₁.act.Equiv (E.ind (w.act C.π.representation)))
    (closed : IsClosed (C.F.M : Set X.G)) (flags : ReorderingFlags.{u,g} w Q.P B)
    (integral : w.Realizes C.π.representation μ J) {c : ℂ} (hc : c ≠ 0)
    (norm : ∀ f, e₁ (V.reorder f) = c • J (C.source f)) :
    (D.maps V paired).Reordering V Q B :=
  ⟨C.O, C.S, C.π, C.T, C.j, C.p, E, w, inferInstance, inferInstance, μ, inferInstance,
    inferInstance, J, C.source, e₁, C.standard, c, closed, flags, integral, C.split,
    fun _ => C.expand_source, hc, norm⟩

variable {K : OpenSubgroup X.G} (W : WeylDiagram.{g,max g r} K)
  (a : (W.P₂.induced 0).act.Equiv (C.F.ind C.π.representation))
  (b : X.I.act.Equiv (W.I.induced 0).act)

/-- The left column in product coordinates, using transitivity before
changing coordinates at the top. -/
def column : Column A.P₂ X.I :=
  (W.left.column 0).change (C.source.trans a.symm) b

theorem compact_reordering (D : A.Decomposition) (paired : X.I.act.IntertwiningMap X.I.act)
    {B : Subgroup X.G} {E : Parabolic X.G} {w : Lift C.F E}
    [MeasurableSpace w.domain] [BorelSpace w.domain] (μ : Measure w.domain)
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (J : (C.F.ind C.π.representation).IntertwiningMap (E.ind (w.act C.π.representation)))
    (e₁ : (W.left.P₁.induced 0).act.Equiv (E.ind (w.act C.π.representation)))
    (closed : IsClosed (C.F.M : Set X.G)) (flags : ReorderingFlags.{u,g} w Q.P B)
    (integral : w.Realizes C.π.representation μ J) {c : ℂ} (hc : c ≠ 0)
    (norm : ∀ f, e₁ (W.left.reorder 0 f) = c • J (a f)) :
    (D.maps (C.column W a b) paired).Reordering (C.column W a b) Q B := by
  apply C.reordering D paired _ μ J e₁ closed flags integral hc
  intro f
  change e₁ (W.left.reorder 0 (a.symm (C.source f))) = _
  rw [norm, Representation.Equiv.apply_symm_apply]

end Refined
end Langlands.Endoscopy.CoTempered.MainDiagram.SortedModel
