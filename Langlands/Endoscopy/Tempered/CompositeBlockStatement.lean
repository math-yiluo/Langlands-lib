import Langlands.Endoscopy.Tempered.PrincipalBlockStatement

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis BaseChange Whittaker

universe u v w i g r o a e l b d

/-- A chart on the twisted GL coset for a composite twisted endoscopic datum
`G₊ × G₋`, whose factors are the groups of the keys `yp` and `ym`. It carries the
prescribed extension operator on the GL representation and the matching relation
for the composite embedding, with arbitrary functions on the product as targets. -/
structure CompositeData {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (yp ym : Key K) where
  glGroup : LocalGroup.{g}
  rep : LocalGroup.Irr.{g,r} glGroup
  extension : (glGroup.model rep) ≃ₗ[ℂ] (glGroup.model rep)
  twist : MulAut glGroup.X
  intertwines : ∀ z v, extension ((glGroup.model rep).representation z v) =
    (glGroup.model rep).representation (twist z) (extension v)
  Embedding : Type a
  embedding : Embedding
  matching : Embedding → SchwartzBruhat glGroup.X →
    (B.S.Point (B.P yp).group × B.S.Point (B.P ym).group → ℂ) → Prop

namespace CompositeData

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {yp ym : Key K}
  (Q : CompositeData.{u,v,w,i,g,r,o,a} B yp ym)

/-- `f` matches the finite sum of the tensors `hp k ⊗ hm k` for the composite
embedding. -/
def Matches (f : SchwartzBruhat Q.glGroup.X) {n : ℕ}
    (hp : Fin n → B.S.ConnectedTest (B.P yp).group)
    (hm : Fin n → B.S.ConnectedTest (B.P ym).group) : Prop :=
  Q.matching Q.embedding f (∑ k, B.S.tensor (hp k) (hm k))

/-- The product of the two stable packet distributions on a finite sum of tensors. -/
def value (_Q : CompositeData.{u,v,w,i,g,r,o,a} B yp ym) {n : ℕ} (hp : Fin n → B.S.ConnectedTest (B.P yp).group)
    (hm : Fin n → B.S.ConnectedTest (B.P ym).group) : ℂ :=
  ∑ k, B.S.connectedValue (B.P yp) (B.packet yp) (hp k) *
    B.S.connectedValue (B.P ym) (B.packet ym) (hm k)

/-- The twisted character of the GL representation with the prescribed extension. -/
def extendedTheta (f : SchwartzBruhat Q.glGroup.X) : ℂ :=
  twistedDistribution Q.glGroup.haar (Q.glGroup.model Q.rep).representation Q.rep.property
    Q.extension.toLinearMap f

/-- The composite character identity in the prescribed normalization, on every
matching pair. -/
def Identity : Prop :=
  ∀ (f : SchwartzBruhat Q.glGroup.X) (n : ℕ)
    (hp : Fin n → B.S.ConnectedTest (B.P yp).group)
    (hm : Fin n → B.S.ConnectedTest (B.P ym).group),
    Q.Matches f hp hm → Q.extendedTheta f = Q.value hp hm

end CompositeData

/-- Composite endoscopic values on the twisted GL coset, written in the source
coordinates and allowing finite combinations of matches. -/
def CompositeMatch {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {yp ym : Key K}
    (Q : CompositeData.{u,v,w,i,g,r,o,a} B yp ym)
    {H : Type e} [Group H] [TopologicalSpace H] (α : H ≃ₜ* Q.glGroup.X)
    (f : SchwartzBruhat H) (z : ℂ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℂ) (φ : Fin n → SchwartzBruhat Q.glGroup.X) (m : Fin n → ℕ)
    (hp : ∀ k, Fin (m k) → B.S.ConnectedTest (B.P yp).group)
    (hm : ∀ k, Fin (m k) → B.S.ConnectedTest (B.P ym).group),
    (∀ k, Q.Matches (φ k) (hp k) (hm k)) ∧
    Hecke.TestFunction.pullback α.symm.toHomeomorph f = ∑ k, c k • φ k ∧
    (∑ k, c k * Q.value (hp k) (hm k)) = z

/-- For a composite datum, transport the composite identity from the prescribed
extension to the Whittaker-normalized extension of the generic quotient of a
standard module. -/
def CompositeBlockStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {yp ym : Key K}
    (Q : CompositeData.{u,v,w,i,g,r,o,a} B yp ym), Q.Identity →
    ∀ {F : Type l} [Field F] {E : Type e} [Field E] [Algebra F E]
      [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] (n : ℕ)
      [LocallyCompactSpace (GeneralLinear n E)] [TotallyDisconnectedSpace (GeneralLinear n E)]
      [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]
      (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (μ : Measure (GeneralLinear n E)) [μ.IsHaarMeasure]
      (α : GeneralLinear n E ≃ₜ* Q.glGroup.X),
      μ.map α = Q.glGroup.haar →
      (∀ h, α (glTwist σ n hσ h) = Q.twist (α h)) →
    ∀ {V : Type b} [AddCommGroup V] [Module ℂ V] {Y : Type d} [AddCommGroup Y] [Module ℂ Y]
      (π : Representation ℂ (GeneralLinear n E) V) (ha : IsAdmissible π)
      (eπ : π.Equiv (((Q.glGroup.model Q.rep).representation).comp α.toMonoidHom))
      (I : Representation ℂ (GeneralLinear n E) Y) (q : I.IntertwiningMap π),
      Function.Surjective q →
    ∀ (U : Subgroup (GeneralLinear n E)) (χ : U →* ℂˣ) (Ω : functionals U χ I)
      (T : WhittakerTwist (glTwist σ n hσ) I Ω),
      (∀ ℓ : functionals U χ I, ∃ c : ℂ, ℓ = c • Ω) →
      (∀ y, Q.extension (eπ (q y)) = eπ (q (T.op y))) →
    ∃ A : Extension (glTwist σ n hσ) π,
      (∀ y, A (q y) = q (T.op y)) ∧
      (∀ ℓ : functionals U χ π, ℓ.val.comp A.toLinearMap = ℓ.val) ∧
      ∀ f z, CompositeMatch Q α f z → twistedDistribution μ π ha A.toLinearMap f = z

end Langlands.Endoscopy.Tempered
