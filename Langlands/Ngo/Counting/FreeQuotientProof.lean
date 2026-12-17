import Langlands.Ngo.Counting.FreeQuotient
import Langlands.CategoryTheory.GroupoidCardinality.Basic

/-! # Equivalence of twisted groupoids under a free quotient -/

open CategoryTheory Langlands.GroupoidCardinality

namespace Langlands.Ngo.Counting

universe u v u' v' w

/-- The projections on points and labels give an equivalence preserving the weighted
cardinality for every invariant character of the quotient. -/
theorem freeQuotient : FreeQuotientStatement.{u, v, u', v', w} := by
  intro P _ M _ σ τ he Q _ N _ σ' τ' he' q π hq hπ hσ hτ hact hfibre

  -- Lift a label with prescribed source and target in the point set.
  have liftLabel (m n : M) (a : Q) (ha : a • π m = π n) :
      ∃ g : P, q g = a ∧ g • m = n := by
    obtain ⟨g, hg⟩ := hq a
    obtain ⟨k, ⟨hk, hkm⟩, _⟩ := hfibre (g • m) n (by rw [hact, hg, ha])
    exact ⟨k * g, by rw [map_mul, hk, one_mul, hg], by rw [mul_smul, hkm]⟩
  have uniqueLabel (m : M) (g h : P) (hqgh : q g = q h) (hm : g • m = h • m) : g = h := by
    apply eq_of_inv_mul_eq_one
    exact (hfibre m m rfl).unique
      ⟨by rw [map_mul, map_inv, hqgh, inv_mul_cancel], by rw [mul_smul, ← hm, inv_smul_smul]⟩
      ⟨map_one q, one_smul P m⟩

  let project (x : TwistedPoint σ τ he) : TwistedPoint σ' τ' he' :=
    ⟨π x.point, q x.twist, by rw [← hτ, ← hact, x.fixed]⟩
  have project_smul (g : P) (x : TwistedPoint σ τ he) : project (g • x) = q g • project x := by
    refine TwistedPoint.ext (hact g x.point) ?_
    change q (g * x.twist * (σ g)⁻¹) = q g * q x.twist * (σ' (q g))⁻¹
    rw [map_mul, map_mul, map_inv, hσ]
  let F : TwistedGroupoid σ τ he ⥤ TwistedGroupoid σ' τ' he' :=
    { obj := fun x => ActionCategory.objEquiv Q _ (project x.back)
      map := fun {x y} f => ⟨q f.hom, by
        change q f.hom • project x.back = project y.back
        rw [← project_smul, show (f.hom : P) • x.back = y.back from f.map_val]⟩
      map_id := fun _ => Functor.Elements.hom_ext (map_one q)
      map_comp := fun f g => Functor.Elements.hom_ext (map_mul q g.hom f.hom) }

  have faithful : F.Faithful := by
    constructor
    intro x y f g hfg
    apply Functor.Elements.hom_ext
    apply uniqueLabel x.back.point
    · exact congrArg (fun k => k.hom) hfg
    · have hf : (f.hom : P) • x.back = y.back := f.map_val
      have hg : (g.hom : P) • x.back = y.back := g.map_val
      exact congrArg TwistedPoint.point (hf.trans hg.symm)

  have full : F.Full := by
    constructor
    intro x y f
    have hf : (f.hom : Q) • project x.back = project y.back := f.map_val
    obtain ⟨g, hg, hm⟩ := liftLabel x.back.point y.back.point f.hom
      (congrArg TwistedPoint.point hf)
    have hproj : project (g • x.back) = project y.back := by rw [project_smul, hg, hf]
    -- The two twists send the same Frobenius translate to the same point.
    have hxy : g • x.back = y.back := by
      have hp : (g • x.back).point = y.back.point := hm
      refine TwistedPoint.ext hp (uniqueLabel (τ y.back.point) _ _
        (congrArg TwistedPoint.twist hproj) ?_)
      rw [y.back.fixed, ← hp, (g • x.back).fixed]
    exact ⟨⟨g, hxy⟩, Functor.Elements.hom_ext hg⟩

  have ess : F.EssSurj := by
    constructor
    intro y
    obtain ⟨m, hm⟩ := hπ y.back.point
    obtain ⟨p, hp, hfix⟩ := liftLabel (τ m) m y.back.twist (by rw [hτ, hm, y.back.fixed])
    let x : TwistedPoint σ τ he := ⟨m, p, hfix⟩
    refine ⟨ActionCategory.objEquiv P _ x, ⟨eqToIso ?_⟩⟩
    apply (ActionCategory.objEquiv Q _).symm.injective
    exact TwistedPoint.ext hm hp

  have : F.IsEquivalence := ⟨faithful, full, ess⟩
  refine ⟨F.asEquivalence, fun _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, fun H' =>
    ⟨H'.of_equivalence F.asEquivalence, ?_⟩⟩
  intro K _ _ χ hχ
  refine ⟨fun p => by simp only [MonoidHom.comp_apply, hσ, hχ], ?_⟩
  exact weightedCard_pullback F.asEquivalence H' (twistWeight σ' τ' he' χ hχ)

end Langlands.Ngo.Counting
