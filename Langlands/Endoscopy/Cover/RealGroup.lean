import Langlands.Endoscopy.Cover.RealTorus
import Langlands.Endoscopy.Cover.MaximalTorus

/-! # Comparison of the real group covers by descent along an admissible torus -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open GroupTheory Representation

universe u v r s w l

section Diagram
variable {Γ M N Z : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  [AddCommGroup N] [AddCommGroup Z] {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
  {π : Representation ℤ Γ Z} {W : Type v} [Group W] [TopologicalSpace W] {q : W →ₜ* Γ}
  {T U G : Type r} {H : Type s} [CommGroup T] [CommGroup U] [Group G] [Group H]
  [TopologicalSpace T] [TopologicalSpace U] [TopologicalSpace H]
  {A : Type w} [CommGroup A] [TopologicalSpace A] {X : Type l} [Group X] [TopologicalSpace X]
  (P : TorusPresentation U H G T) (f : IntertwiningMap τ ρ) (p : IntertwiningMap ρ π)
  (L : TorusInput ρ q T) (J : TorusInput τ q U)
  (D : GroupExtension (RealKernel ρ) A T) (B : GroupExtension (RealKernel π) X G)
  (F : ∀ t : TwoCocycle ρ, ParameterCochain t q → (A →ₜ* ℂˣ))

/-- The quotient on the classical side of the comparison. For each point of
    the simply connected torus one lift of the relation suffices. On this lift
    we require ordinary restriction of the projective characters whose types
    come from the centre of the dual group. -/
structure RealPresentation where
  descend : Pullback D.rightHom P.torus →* X
  quotient : IsOpenQuotientMap descend
  projection : ∀ x, B.rightHom (descend x) = P.row.rightHom x.val.2
  periods : ∀ m : M, descend ((pullbackExtension D P.torus).inl (.ofAdd (Coinvariants.mk ρ m))) =
    B.inl (.ofAdd (Coinvariants.mk π (p m)))
  restrict : ∀ u : U, ∃ x : Pullback D.rightHom P.torus,
    x.val.2 = P.row.inl u⁻¹ ∧ descend x = 1 ∧
    ∀ (b : BoundedPairs ρ q) (t : TwoCocycle π), negativeDifferential ρ q b = adjointCocycle p t →
      ∀ a : ordinaryCocycles τ q, (∀ w, a.val w = analyticPull f ((boundedParameter ρ q b).val w)) →
        F _ (boundedParameter ρ q b) x.val.1 = J.llc a u

variable (σ : U →* FamilyCover f q (MonoidHom.id _) L.llc L.ordinary)
  (hσ : (L.fullRow f).rightHom.comp σ = P.torusMap)

/-- The map on the lifted presentation before projection to the smaller kernel. -/
def realPresentationMap (g : A →ₜ* L.Total) (hg : ∀ a, L.row.rightHom (g a) = D.rightHom a) :
    Pullback D.rightHom P.torus →* P.CoverGroup (L.fullRow f) σ hσ :=
  (P.quotientMap (L.fullRow f) σ hσ).comp (pullbackLift _ _
    (((toFamily f q (MonoidHom.id _) L.llc L.ordinary).comp g).toMonoidHom.comp
      (pullbackFst D.rightHom P.torus)) (pullbackSnd D.rightHom P.torus)
    (MonoidHom.ext fun x => (hg x.val.1).trans x.property))

/-- The real group map is determined on the lifted semidirect product by
    the compact parts of projective characters and the identity on `Gsc`. -/
def RealGroupAt (c : RealConjugation Γ) [TopologicalSpace (RealKernel π)]
    [DiscreteTopology (RealKernel π)] (V : RealPresentation P f p J D B F)
    (h : ∀ n, p (f n) = 0) (hb : B.inl.range ≤ Subgroup.center X)
    (hc : (P.extension (L.fullRow f) σ hσ).inl.range ≤ Subgroup.center _) : Prop :=
  let E := P.extension (L.fullRow f) σ hσ
  let z := PontryaginDual.map (centralPair f p h)
  let R := changeKernel E hc z
  ∃ (g : A →ₜ* L.Total) (hg : ∀ a, L.row.rightHom (g a) = D.rightHom a),
    (∀ a b, (g a).val.2 b = circlePart (F _ (boundedParameter ρ q b) a)) ∧
    ∃ hr : R.inl.range ≤ Subgroup.center _,
      ∃! j : X →ₜ* CentralPushout E hc (kernelToCenter z),
        RealComparison B hb R hr (realKernelMap c π) j ∧
        ∀ x, j (V.descend x) = changeKernelMap E hc z (realPresentationMap P f L D σ hσ g hg x)

end Diagram

/-- Kaletha, Corollaries 2.9.5 and 2.9.6, in the real point presentation
    used in the proof of Corollary 2.9.5. -/
def RealGroupStatement : Prop :=
  ∀ {Γ M N Z : Type u} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup Z]
    {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N} {π : Representation ℤ Γ Z}
    {W : Type v} [Group W] [TopologicalSpace W] [IsTopologicalGroup W] {q : W →ₜ* Γ}
    {T U G : Type r} {H : Type s} [CommGroup T] [CommGroup U] [Group G] [Group H]
    [TopologicalSpace T] [TopologicalSpace U] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup T] [IsTopologicalGroup H] [T2Space T] [T2Space G] [T2Space H]
    [LocallyCompactSpace T] [LocallyCompactSpace H]
    [TopologicalSpace (RealKernel ρ)] [DiscreteTopology (RealKernel ρ)]
    [TopologicalSpace (RealKernel π)] [DiscreteTopology (RealKernel π)]
    {A : Type w} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    {X : Type l} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
    (c : RealConjugation Γ) (P : TorusPresentation U H G T)
    (f : IntertwiningMap τ ρ) (p : IntertwiningMap ρ π) (L : TorusInput ρ q T) (J : TorusInput τ q U)
    (D : GroupExtension (RealKernel ρ) A T) (B : GroupExtension (RealKernel π) X G)
    (F : ∀ t : TwoCocycle ρ, ParameterCochain t q → (A →ₜ* ℂˣ))
    (V : RealPresentation P f p J D B F)
    (σ : U →* FamilyCover f q (MonoidHom.id _) L.llc L.ordinary)
    (hσ : (L.fullRow f).rightHom.comp σ = P.torusMap)
    (h : ∀ n, p (f n) = 0) (hb : B.inl.range ≤ Subgroup.center X)
    (hc : (P.extension (L.fullRow f) σ hσ).inl.range ≤ Subgroup.center _),
    Function.Surjective p → IsAdamsVoganFamily c ρ q L.llc D F →
    TopologicalGroup.IsSES D.inl D.rightHom → TopologicalGroup.IsSES B.inl B.rightHom →
    TopologicalGroup.IsSES P.row.inl P.row.rightHom → Continuous P.torus →
    Continuous P.sectionHom → Continuous σ →
    (∀ u x, Circle.toUnits ((σ u).val.2 x) = J.llc (correctedCocycle f q (MonoidHom.id _) x) u) →
    RealGroupAt P f p L J D B F σ hσ c V h hb hc

end Langlands.Endoscopy.Cover
