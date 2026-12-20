import Langlands.Endoscopy.Weighted.CentralProjection.StableProjection

/-! # The two central projections after (21) in twisted weighted descent -/

noncomputable section

open CategoryTheory AlgebraicGeometry ValuativeRel
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.CentralProjection

open GroupScheme Nonstandard Module

universe i v u w t t'

/-- From the center and covering torus of the intermediate group to the
coinvariant torus of the twist, in geometric character coordinates. -/
def descentMap {E : Type u} [Field E] {Y : Type v} [AddCommGroup Y]
    {Γ : Type w} [Group Γ] (ρ : Representation ℤ Γ Y)
    (G : BasedDatum.{i,v,v}) (eG : Dual ℤ ρ.invariants ≃+ G.X)
    (v : CenterTangent G E × CoverTangent G E) : ρ.dual.invariants →+ E :=
  ((centralDifferential G E v).comp eG.toAddMonoidHom).comp (fixedPull ρ)

/-- A single positive geometric argument gives the two stable comparisons.
`D` and `B` are the two ambient data of the projections, with the character
lattices of their respective Levi tori. -/
def DescentProjectionStatement : Prop :=
  ∀ {E : Type u} [Field E] [ValuativeRel E] (K : ModelField E)
    (T : CommGroupScheme (Spec (CommRingCat.of E))) (x : lieKernel T.toGrp E)
    (p : ℕ) [CharP (IsLocalRing.ResidueField (valuation E).integer) p], p.Prime →
    (∀ χ : characterLattice T, valuation E (Lie.characterValue χ x.val : DualNumber E).snd < 1) →
    ∀ {Y : Type v} {Γ : Type w} [AddCommGroup Y] [Module.Free ℤ Y] [Module.Finite ℤ Y]
      [Group Γ] [Finite Γ] (ρ : Representation ℤ Γ Y), Function.Injective ρ →
      ∀ N e : ℕ, finrank ℤ Y ≤ N → 0 < e → N * e + 1 < p →
      ∀ (D G B : BasedDatum.{i,v,v}) (eT : D.X ≃+ characterLattice T)
        (eM : ρ.dual.invariants ≃+ D.X) (eG : Dual ℤ ρ.invariants ≃+ G.X)
        (eH : B.X ≃+ Dual ℤ (corootLattice G)),
        let m := (torusEval x).comp eT.toAddMonoidHom
        (∃! v : CenterTangent G E × CoverTangent G E,
          descentMap ρ G eG v = m.comp eM.toAddMonoidHom) ∧
        ∀ v : CenterTangent G E × CoverTangent G E,
          descentMap ρ G eG v = m.comp eM.toAddMonoidHom →
          let b := v.2.comp eH.toAddMonoidHom
          Positive (centralDifferential G E v) ∧ Positive v.1 ∧ Positive v.2 ∧ Positive b ∧
          ∀ (W : ProjectionFamily.{i,v,u,t} K D m) (L : ProjectionFamily.{i,v,u,t'} K B b),
            (W.NodeComparison ∧ W.StableComparison) ∧ (L.NodeComparison ∧ L.StableComparison)

end Langlands.Endoscopy.Weighted.CentralProjection
