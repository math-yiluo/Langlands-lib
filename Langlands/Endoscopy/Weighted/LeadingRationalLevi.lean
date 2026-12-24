import Langlands.Endoscopy.Weighted.LeadingOrbitLevi
import Langlands.GroupScheme.Lie.CommutingSemisimpleTorus
import Langlands.GroupScheme.Rational.TorusCentralizerFactorization

/-! # Rational Levi structure after passage to the leading centralizer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie GeometricLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {F : Type u} [Field F]

private theorem central_fixes {G U : GroupScheme (Spec (CommRingCat.of F))} {i : U ⟶ G}
    (hi : IsCentral i) (z : lieKernel G F) :
    SubgroupFunctor.range i ≤ Lie.elementCentralizer G z := by
  intro T g hg
  obtain ⟨v, rfl⟩ := SubgroupFunctor.mem_range.mp hg
  intro K _ _ a
  rw [Lie.constant, Lie.affineMap_apply, ← Category.assoc a, ← Category.assoc]
  exact commute_of_mem_center (hi _ _) _

variable {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {t : Transport R k}
  {v₀ : ToralPoint D ℚ} {d : ℚ} {Z : ToralPoint D (AlgebraicClosure k)}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {Y : Inherited t S W v₀ e P} {o : Y.LeadingInput d Z}

namespace Inherited.OrbitCharts

variable (Q : OrbitCharts o)

/-- The square represents the scheme-theoretic intersection with the old Levi. -/
theorem intersection : SubgroupFunctor.range Q.i = (SubgroupFunctor.range Y.i).comap Q.H.j := by
  ext U a
  rw [SubgroupFunctor.mem_comap, SubgroupFunctor.mem_range, SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨v ≫ Q.L.j.hom.hom, ?_⟩
    rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, Q.square]
  · rintro ⟨v, hv⟩
    have h : v ∈ (Lie.elementCentralizer Y.M.G o.z.toMul).carrier U := by
      apply Lie.mem_elementCentralizer_of_comp_mono Y.i Y.levi.closed.mono_overHom
      rw [hv]
      exact (Q.H.rep.pointsEquiv U a).property
    obtain ⟨b, hb⟩ := SubgroupFunctor.mem_range.mp (Q.L.rep.2.symm ▸ h :
      v ∈ (SubgroupFunctor.range Q.L.j).carrier U)
    refine ⟨b, Q.H.rep.1.right_cancellation _ _ ?_⟩
    rw [Category.assoc, ← Grp.comp_hom_hom, Q.square, Grp.comp_hom_hom, ← Category.assoc,
      hb, hv]

/-- A cocharacter cutting out the original rational Levi can be factored
through the Levi centralizer without changing the original cocharacter in the
ambient group. Its centralizer in the smaller group is the required Levi. -/
theorem exists_direction :
    ∃ χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ Q.H.E.G,
      (Dynamic.centralizer χ).IsRepresentedBy Q.i := by
  let p := Y.parabolics.chart 0
  obtain ⟨χ, _, hχ⟩ := DynamicLeviConjugacy.exists_cocharacter_parabolic_levi
    parabolicDynamic dynamicGeometricUnipotentRadical Y.C.redG p.parabolic p.levi
  rw [p.inclusion] at hχ
  have hj : (torusCentralizer χ).IsRepresentedBy Y.i :=
    ⟨Y.levi.closed.mono_overHom, hχ.trans (torusCentralizer_gm_eq_dynamicCentralizer χ).symm⟩
  let a := torusCentralizerFactor χ hj
  have ha : SubgroupFunctor.range a ≤ Lie.elementCentralizer Y.M.G o.z.toMul :=
    central_fixes (isCentral_torusCentralizerFactor χ hj) _
  let b := Q.L.rep.factorHom a ha
  have hb : b ≫ Q.L.j = a := Q.L.rep.factorHom_comp a ha
  have he : (b ≫ Q.i) ≫ Q.H.j = χ := by
    rw [Category.assoc, Q.square, ← Category.assoc, hb, torusCentralizerFactor_comp]
  refine ⟨b ≫ Q.i, Q.levi.closed.mono_overHom, ?_⟩
  rw [Dynamic.centralizer_eq_comap_of_isClosedSubgroup _ Q.H.j Q.H.restricts.closed,
    he, ← hχ, Q.intersection]

/-- The parabolic model with the given Levi inclusion, in the ambient centralizer. -/
def parabolicModel : FixedLeviParabolicModel Q.i Q.exists_direction.choose :=
  fixedLeviParabolicModel Q.H.E.redG _ Q.exists_direction.choose_spec

theorem rationalLevi : ∃ (Q₀ : GroupScheme (Spec (CommRingCat.of F))) (p : Q₀ ⟶ Q.H.E.G)
    (l : Q.L.E.G ⟶ Q₀), IsParabolicSubgroup p ∧ IsRationalLeviSubgroup l ∧ l ≫ p = Q.i :=
  let m := Q.parabolicModel
  ⟨m.P, m.p, m.l, m.parabolic, m.levi, m.comp⟩

end Inherited.OrbitCharts
end Langlands.Endoscopy.Weighted.Facet
