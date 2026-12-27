import Langlands.Endoscopy.Weighted.DiagramDerivedCover

/-! # Torus comparisons from three pinned derived covers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open GroupScheme Nonstandard LocalDuality

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {D : BasedDatum.{0,0,0}} {m a h b g v : DiagramPinned F K}

theorem DiagramDerivedCover.liftStar (p : DiagramDerivedCover a m) (σ : K ≃ₐ[F] K)
    (w : m.datum.datum.weylGroup) :
    ∃ u : a.datum.datum.weylGroup, ∀ y,
      (w.val * (pinningStar m.pin σ).val).coweightEquiv.symm (p.e y) =
        p.e ((u.val * (pinningStar a.pin σ).val).coweightEquiv.symm y) := by
  obtain ⟨u, hu, he⟩ := DiagramLieCoverLattice.weyl_to_A p.e p.index
    p.cover.roots p.cover.coroots w.property
  refine ⟨⟨u, hu⟩, fun y => ?_⟩
  rw [DiagramActionsProof.cw_symm_mul, DiagramActionsProof.cw_symm_mul]
  exact (congrArg w.val.coweightEquiv.symm (p.cover.star σ y).symm).trans (he _)

/-- A quotient by the twist, its fixed torus, the three derived covers
and the inverse barred torus identification. -/
structure DiagramCoverTori (D : BasedDatum.{0,0,0}) (m a h b g v : DiagramPinned F K) where
  θ : D.datum.Aut
  n : ℕ
  π : D.Y →+ m.datum.Y
  quotient : DiagramTorusQuotient D m.datum θ n π
  ι : g.datum.Y →ₗ[ℤ] D.Y
  injective : Function.Injective ι
  fixed : ∀ x, x ∈ LinearMap.range ι ↔ diagramTwist (D := D) θ x = x
  first : DiagramDerivedCover a m
  second : DiagramDerivedCover b h
  upper : DiagramDerivedCover v g
  ident : h.datum.Y ≃ₗ[ℤ] v.datum.Y

namespace DiagramCoverTori
variable (X : DiagramCoverTori D m a h b g v)

def maps : DiagramTorusMaps D m.datum v.datum a.datum b.datum where
  θ := X.θ
  n := X.n
  π := X.π
  quotient := X.quotient
  f := (X.ι.comp X.upper.e).toAddMonoidHom
  fixed y := (X.fixed _).mp ⟨X.upper.e y, rfl⟩
  e₁ := X.first.e.toAddMonoidHom
  e₂ := (X.ident.toLinearMap.comp X.second.e).toAddMonoidHom
  inj_f := X.injective.comp X.upper.injective
  inj₁ := X.first.injective
  inj₂ := X.ident.injective.comp X.second.injective

theorem second_map :
    X.ident.symm.toLinearMap.comp X.maps.e₂.toIntLinearMap = X.second.e := by
  exact LinearMap.ext fun y => X.ident.symm_apply_apply (X.second.e y)

/-- The Weyl corrections are specified on the three lower groups only. -/
def Compatible : Prop :=
  ∀ σ : K ≃ₐ[F] K, ∃ (l : D.Y ≃ₗ[ℤ] D.Y) (w : m.datum.datum.weylGroup)
    (u : g.datum.datum.weylGroup) (r : h.datum.datum.weylGroup),
    (∀ y, X.π (l y) = (w.val * (pinningStar m.pin σ).val).coweightEquiv.symm (X.π y)) ∧
    (∀ y, l (X.ι y) = X.ι ((u.val * (pinningStar g.pin σ).val).coweightEquiv.symm y)) ∧
    ∀ y, X.upper.e (X.ident ((r.val * (pinningStar h.pin σ).val).coweightEquiv.symm y)) =
      (u.val * (pinningStar g.pin σ).val).coweightEquiv.symm (X.upper.e (X.ident y))

/-- The three root evaluations on the groups below the covers. -/
structure Evaluations (P : DiagramRootTable X.maps) where
  index : a.datum.I → g.datum.I
  first : ∀ i x, m.datum.datum.root' (X.first.index i) (X.π x) =
    ((P.row i).secondRootFactor * (P.row i).normFactor) •
      diagramRootSum (D := D) X.θ (P.d i) (P.ambient i) x
  barred : ∀ i y, g.datum.datum.root' (index i) y =
    (P.row i).secondRootFactor • D.datum.root' (P.ambient i) (X.ι y)
  second : ∀ i y, h.datum.datum.root' (X.second.index (P.matchRoot i)) y =
    g.datum.datum.root' (index i) (X.upper.e (X.ident y))

variable {X} {P : DiagramRootTable X.maps} (R : X.Evaluations P)

def Evaluations.ambient : DiagramAmbient P h.datum g.datum where
  g := X.ι
  inj_g := X.injective
  fixed := X.fixed
  e := X.upper.e
  cover := X.upper.image
  lift _ := rfl
  h := X.ident
  firstCover := X.first.image
  secondCover := by rw [X.second_map]; exact X.second.image
  firstIndex := X.first.index
  secondIndex := X.second.index
  barredIndex := R.index
  first := R.first
  barred := R.barred
  second := R.second

def Evaluations.lie (hc : X.Compatible) : DiagramLieData m a h b g where
  D := D
  E := v.datum
  T := X.maps
  P := P
  C := R.ambient
  firstMap := X.first.π
  secondMap := X.second.π
  firstCover := X.first.cover
  secondCover := by
    change IsDiagramLieCover b.pin h.pin X.second.π
      (X.ident.symm.toLinearMap.comp X.maps.e₂.toIntLinearMap) X.second.index
    rw [X.second_map]
    exact X.second.cover
  first := X.first.semisimple
  second := X.second.semisimple
  transport σ := by
    obtain ⟨l, w, u, r, hπ, hι, hr⟩ := hc σ
    obtain ⟨w₁, h₁⟩ := X.first.liftStar σ w
    obtain ⟨w₂, h₂⟩ := X.second.liftStar σ r
    refine ⟨l, w₁, w₂, w, r, u, hπ, hι, fun y => ?_, h₁, fun y => ?_⟩
    · exact (hι _).trans (congrArg X.ι (hr y).symm)
    · have he (z) : R.ambient.h.symm (X.maps.e₂ z) = X.second.e z :=
        X.ident.symm_apply_apply _
      rw [he, he]
      exact h₂ y

end DiagramCoverTori
end Langlands.Endoscopy.Weighted
