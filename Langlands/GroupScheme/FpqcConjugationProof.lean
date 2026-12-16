import Langlands.GroupScheme.FpqcConjugation
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Descent.FpqcReverseRefinement

/-! # Gluing the local isomorphisms given by conjugation -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

open Descent HomScheme SubgroupFunctor

variable {S : Scheme.{u}} {G H K : GroupScheme S} {U : Over S}

namespace FpqcConjugation

/-- An equality on all pairs of restrictions gives the usual overlap equation. -/
theorem compatible_of_evaluate (f : RelativeHom H K U)
    (h : ∀ (V : Over S) (a b : V ⟶ U), evaluate a f = evaluate b f) :
    Compatible (canonicalDatum U.hom H) (canonicalDatum U.hom K) f := by
  let V := Over.mk (Descent.fst U.hom ≫ U.hom)
  let a : V ⟶ U := Over.homMk (Descent.fst U.hom) rfl
  let b : V ⟶ U := Over.homMk (Descent.snd U.hom) pullback.condition.symm
  have hab := h V a b
  let i := pullbackComparison U.hom a.left V.hom (Over.w a) H
  let j := pullbackComparison U.hom b.left V.hom (Over.w b) K
  have he := congrArg (fun k => i.hom ≫ k ≫ j.inv) hab
  simp only [evaluate, pullHom, i, j, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id, Category.comp_id] at he
  simp only [Compatible, canonicalDatum, canonicalOverlap, Iso.trans_hom,
    Iso.symm_hom, Category.assoc]
  exact he

/-- Conjugations by two points that differ in the commutative source
subgroup induce the same relative morphism. -/
theorem conjugation_eq [IsCommMonObj H.X] (i : H ⟶ G) (g g' : U ⟶ G.X)
    (h : g⁻¹ * g' ∈ (range i).carrier U) :
    conjugationFamily i g = conjugationFamily i g' := by
  let A : CommGroupScheme S := { toGrp := H, comm := inferInstance }
  apply (conjugationFamily_eq_iff (A := A) i g g').mpr
  obtain ⟨y, hy⟩ := h
  intro V a t
  change U ⟶ H.X at y
  change V ⟶ H.X at t
  change y ≫ i.hom.hom = g⁻¹ * g' at hy
  change Commute (a ≫ (g⁻¹ * g')) (t ≫ i.hom.hom)
  rw [← hy, ← Category.assoc]
  show ((a ≫ y) ≫ i.hom.hom) * (t ≫ i.hom.hom) = (t ≫ i.hom.hom) * ((a ≫ y) ≫ i.hom.hom)
  rw [← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]

theorem evaluate_comp_map (j : K ⟶ G) (f : RelativeHom H K U)
    {V : Over S} (a : V ⟶ U) :
    evaluate a (f ≫ (baseChange U.hom).map j) = evaluate a f ≫ (baseChange V.hom).map j := by
  rw [← evaluate_baseChange a j]
  exact pullHom_comp a.left (Over.w a) (Over.w a) (Over.w a) f _

theorem cancel_closed {j : K ⟶ G} (hj : IsClosedSubgroup j) {f f' : H ⟶ K}
    (h : f ≫ j = f' ≫ j) : f = f' := by
  have := hj.mono_overHom
  apply Grp.hom_ext
  apply (cancel_mono j.hom.hom).mp
  exact congrArg (fun k => k.hom.hom) h

theorem conjugationCompatible [IsCommMonObj H.X] (i : H ⟶ G) {j : K ⟶ G}
    (hj : IsClosedSubgroup j) (g : U ⟶ G.X)
    (hd : ∀ (V : Over S) (a b : V ⟶ U),
      (a ≫ g)⁻¹ * (b ≫ g) ∈ (range i).carrier V)
    (f : RelativeHom H K U) (hf : f ≫ (baseChange U.hom).map j = conjugationFamily i g) :
    Compatible (canonicalDatum U.hom H) (canonicalDatum U.hom K) f := by
  apply compatible_of_evaluate
  intro V a b
  apply cancel_closed (hj.baseChange V.hom)
  rw [← evaluate_comp_map, ← evaluate_comp_map, hf, evaluate_conjugationFamily,
    evaluate_conjugationFamily]
  exact conjugation_eq i _ _ (hd V a b)

theorem localIso {i : H ⟶ G} {j : K ⟶ G} (hi : IsClosedSubgroup i) (hj : IsClosedSubgroup j)
    (g : U ⟶ G.X) (hg : IsConjugatingPoint (range i) (range j) g) :
    ∃ e : (baseChange U.hom).obj H ≅ (baseChange U.hom).obj K,
      e.hom ≫ (baseChange U.hom).map j = conjugationFamily i g := by
  have hr := (isConjugatingPoint_iff_baseChange_range i j g).mp hg
  have he : (baseChangeBasePointsEquiv U.hom G).symm g = RelativeLevi.pulledBackPoint G U g :=
    (baseChangeBasePointsEquiv U.hom G).symm_apply_eq.mpr
      (RelativeLevi.baseChangeBasePointsEquiv_pulledBackPoint G U g).symm
  rw [he] at hr
  have h₁ := (hi.baseChange U.hom).comp_iso
    (((baseChange U.hom).obj G).innerIso (RelativeLevi.pulledBackPoint G U g))
  have h₂ := hj.baseChange U.hom
  exact ⟨h₁.sourceIsoOfRangeEq h₂ hr, h₁.sourceIsoOfRangeEq_hom_comp h₂ hr⟩

end FpqcConjugation

theorem fpqcConjugation : FpqcConjugationStatement.{u} := by
  intro S G H K _ i j hi hj U _ _ _ g hg hd
  obtain ⟨e, he⟩ := FpqcConjugation.localIso hi hj g hg
  have hc := FpqcConjugation.conjugationCompatible i hj g hd e.hom he
  let s := canonicalSolution U.hom H
  let t := canonicalSolution U.hom K
  let d : H ≅ K := s.descendIsoOfFpqc t e hc
  have hd' : (baseChange U.hom).map d.hom = e.hom := by
    have h := s.baseChange_descendIsoOfFpqc t e hc
    change (baseChange U.hom).map d.hom ≫ 𝟙 _ = 𝟙 _ ≫ e.hom at h
    simpa only [Category.id_comp, Category.comp_id] using h
  have hdesc : (baseChange U.hom).map (d.hom ≫ j) = conjugationFamily i g := by
    rw [Functor.map_comp, hd', he]
  refine ⟨d, hdesc, ?_⟩
  intro d' hd''
  apply Iso.ext
  apply FpqcConjugation.cancel_closed hj
  apply Grp.hom_ext
  apply (Over.pullback U.hom).map_injective
  exact congrArg (fun k => k.hom.hom) (hd''.trans hdesc.symm)

end Langlands.GroupScheme
