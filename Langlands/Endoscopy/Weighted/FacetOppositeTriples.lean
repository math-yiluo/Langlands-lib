import Langlands.Endoscopy.Weighted.FacetSplitTorus
import Langlands.BruhatTits.IntegralModels.HyperspecialOppositeTriples

/-! # Integral opposite-root triples for a test pinning -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.BruhatTits.IntegralModels Langlands.GroupScheme Langlands.Geometry.Building
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u g
set_option backward.isDefEq.respectTransparency false

variable {D : BasedDatum.{i,x,y}} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {S : Set D.I} {Γ : Type g} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
  {ρ : Γ →* D.datum.Aut}

local notation "K" => SeparableClosure F

/-- Let `C` be integral and let `a` be a test pinning of `C`. The chart of every expansion at the
origin has a maximal split torus `iT` of the group whose geometric points lie in the chart
apartment, such that every relative root `α` of `iT` has a nonidentity point `g` of its root
group, integral for the model `C.B`, together with an opposite factor pair `(g', g'')` in the root
group of `-α` with integral factors, so that `g' * g * g''` normalizes `iT`. -/
theorem TestPinning.exists_integralOppositeTriples {C : LocalLevi π ρ S} (hC : C.Integral)
    (a : TestPinning C) {w : Words (Set.univ : Set D.I)} (e : (a.data P).Expansion w) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (_ : IsAffineHom T.toGrp.X.hom)
      (iT : T.toGrp ⟶ C.G),
      IsMaximalSplitTorus iT ∧
      (∀ s : GeometricLie.Points K T.toGrp, ∃ b, s ≫ iT.hom.hom = e.chart.point b) ∧
      ∀ α ∈ relativeRoots iT, ∃ g ∈ rootGroupPoints iT α, g ≠ 1 ∧ g ∈ C.B.integralPoints ∧
        ∃ p : rationalPoints C.G × rationalPoints C.G,
          RelativeRoot.IsOppositeFactorPair iT α g p ∧
            p.1 ∈ C.B.integralPoints ∧ p.2 ∈ C.B.integralPoints := by
  obtain ⟨T, hT, jQ, -, hmax, hpts⟩ := a.exists_originalSplitTorus e
  obtain ⟨𝒯, j, h𝒯, hj, -, t, ht⟩ := hC.torus
  let Dm := C.B.relativeComponentData_of_reductive_localField C.redG C.special
  have hQ : CommGroupScheme.groupHom C.torus.inv ≫ C.P.inclusion ≫ C.i = C.Q.inclusion := by
    rw [C.commutes]
    change CommGroupScheme.groupHom (C.torus.inv ≫ C.torus.hom) ≫ C.Q.inclusion = _
    rw [Iso.inv_hom_id]
    exact Category.id_comp _
  have hg : Dm.neutral.genericTorusMap 𝒯 j =
      CommGroupScheme.groupHom t.hom ≫ C.P.inclusion ≫ C.i := ht
  have h3 : CommGroupScheme.groupHom ((C.torus.inv ≫ t.inv) ≫ t.hom) =
      CommGroupScheme.groupHom (C.torus.inv ≫ t.inv) ≫ CommGroupScheme.groupHom t.hom := rfl
  have hf : (jQ ≫ CommGroupScheme.groupHom (C.torus.inv ≫ t.inv)) ≫
      Dm.neutral.genericTorusMap 𝒯 j = jQ ≫ C.Q.inclusion := by
    rw [hg, ← hQ]
    simp only [Category.assoc]
    congr 1
    rw [← Category.assoc, ← h3, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  obtain ⟨Ti, hTi⟩ := exists_integralTorusData_of_relativeTorus hmax.1 Dm 𝒯 h𝒯 j hj _ hf
  refine ⟨T, hT, jQ ≫ C.Q.inclusion, hmax, hpts, fun α hα => ?_⟩
  exact exists_integral_oppositeTriple_of_integralTorus C.redG hmax Dm C.special Ti hTi hα

end Langlands.Endoscopy.Weighted.Facet
