import Langlands.Representation.Aubert.Twisted.FaceTransport

/-! # Transport through the normalized functors in Levi coordinates -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open CategoryTheory
universe uG uV

namespace Langlands.Aubert.Twisted
open General General.GroupTransport General.FaceStage Jacquet.Localization

variable {G B : Type uG} [Group G] [Group B] [TopologicalSpace G] [TopologicalSpace B]
  {θ : G ≃ₜ* G} {σ : B ≃ₜ* B}

/-- Regard an intertwiner over an automorphism as an ordinary map to the pullback. -/
def Transport.hom {X Y : SmoothRep.{0,uG,uV} ℂ G} (T : Transport θ X Y) :
    X ⟶ (SmoothRep.pullbackFunctor θ).obj Y :=
  SmoothRep.ofHom ⟨T.lin, fun g => LinearMap.ext (T.comm g)⟩

/-- Compatibility of the two automorphisms with a parabolic and its Levi chart. -/
structure LeviCompatibility (Q N : Subgroup G) {M : Subgroup G} (b : B ≃ₜ* M)
    (θ : G ≃ₜ* G) (σ : B ≃ₜ* B) : Prop where
  parabolic : ∀ g, g ∈ Q ↔ θ g ∈ Q
  radical : ∀ g, g ∈ N ↔ θ g ∈ N
  chart : ∀ x, θ (b x : G) = (b (σ x) : G)

namespace LeviCompatibility
variable {Q M N : Subgroup G} {b : B ≃ₜ* M}
  (L : LeviCompatibility Q N b θ σ)

include L in
theorem levi (g : G) : g ∈ M ↔ θ g ∈ M := by
  constructor
  · intro hg
    obtain ⟨x, hx⟩ := b.surjective ⟨g, hg⟩
    have h := L.chart x
    rw [hx] at h
    exact h.symm ▸ (b (σ x)).property
  · intro hg
    obtain ⟨x, hx⟩ := b.surjective ⟨θ g, hg⟩
    have h : (b (σ.symm x) : G) = g := by
      apply θ.injective
      rw [L.chart, σ.apply_symm_apply, hx]
    exact h ▸ (b (σ.symm x)).property

theorem chart_apply (x : B) : subgroupEquiv θ L.levi (b x) = b (σ x) :=
  Subtype.ext (L.chart x)

theorem chart_symm (m : M) : b.symm (subgroupEquiv θ L.levi m) = σ (b.symm m) := by
  apply b.injective
  rw [b.apply_symm_apply, ← L.chart_apply, b.apply_symm_apply]

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
  (h : IsSemidirectDecomposition Q M N) (hc : IsClosed (N : Set G))

/-- Apply normalized Jacquet restriction and use the chosen Levi coordinates. -/
def restrict {X Y : SmoothRep.{0,uG,uV} ℂ G} (T : Transport θ X Y) :
    Transport σ ((coarseJacquet h hc b).obj X) ((coarseJacquet h hc b).obj Y) where
  lin := (SmoothRep.hom ((jacquetFunctor h hc).map T.hom ≫
    (jacquetIsoApp h h θ L.levi L.radical hc hc Y).inv)).toLinearMap
  comm x v := by
    let f := (jacquetFunctor h hc).map T.hom ≫
      (jacquetIsoApp h h θ L.levi L.radical hc hc Y).inv
    have hf := Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom f) (b x) v
    change _ = ((jacquetFunctor h hc).obj Y).representation
      (subgroupEquiv θ L.levi (b x)) (SmoothRep.hom f v) at hf
    rw [L.chart_apply] at hf
    exact hf

theorem restrict_mk {X Y : SmoothRep.{0,uG,uV} ℂ G} (T : Transport θ X Y) (v : X) :
    (L.restrict h hc T).lin (Jacquet.Localization.mk X.representation N 1 v) =
      Jacquet.Localization.mk Y.representation N 1 (T.lin v) := rfl

private def pullMap {X Y : SmoothRep.{0,uG,uV} ℂ B} (T : Transport σ X Y) :
    (SmoothRep.pullbackFunctor b.symm).obj X ⟶ (SmoothRep.pullbackFunctor
      (subgroupEquiv θ L.levi)).obj ((SmoothRep.pullbackFunctor b.symm).obj Y) :=
  SmoothRep.ofHom ⟨T.lin, fun m => LinearMap.ext fun v => by
    change T.lin (X.representation (b.symm m) v) =
      Y.representation (b.symm (subgroupEquiv θ L.levi m)) (T.lin v)
    rw [T.comm, L.chart_symm]⟩

/-- Apply normalized induction from the chosen Levi coordinates. -/
def induce {X Y : SmoothRep.{0,uG,max uG uV} ℂ B} (T : Transport σ X Y) :
    Transport θ ((coarseInduction.{uG,uV} h hc b).obj X)
      ((coarseInduction.{uG,uV} h hc b).obj Y) :=
  let f := (normalizedInductionFunctor.{uG,max uG uV} h hc).map (L.pullMap T) ≫
    (inductionIsoApp.{uG,max uG uV} h h θ L.parabolic L.levi L.radical hc hc
      ((SmoothRep.pullbackFunctor b.symm).obj Y)).inv
  ⟨(SmoothRep.hom f).toLinearMap, Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom f)⟩

theorem induce_eval {X Y : SmoothRep.{0,uG,max uG uV} ℂ B} (T : Transport σ X Y)
    (f : (coarseInduction.{uG,uV} h hc b).obj X) (g : G) :
    coarseEval.{uG,uV} h hc b Y ((induce.{uG,uV} L h hc T).lin f) g =
      T.lin (coarseEval.{uG,uV} h hc b X f (θ.symm g)) := rfl

end LeviCompatibility
end Langlands.Aubert.Twisted
