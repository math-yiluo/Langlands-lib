import Langlands.Ngo.Counting.ComponentH1
import Langlands.GroupScheme.FiniteFieldTorsorPoint.NeutralPointsProof
import Langlands.GroupScheme.FiniteFieldTorsorPoint.PointComponentsProof
import Langlands.GaloisCohomology.FiniteField.TwistEvaluationProof
import Langlands.Cohomology.Profinite.Cup.Basic

/-! # Projection to components on continuous first cohomology -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.ProfiniteCohomology Langlands.GroupTheory

universe u

/-- Lang surjectivity on the kernel suffices to identify the full coinvariants. -/
private theorem projectCoinvariants {P B : Type*} [CommGroup P] [CommGroup B]
    (s : P ≃* P) (t : B ≃* B) (c : P →* B) (hc : Function.Surjective c)
    (heq : ∀ p, c (s p) = t (c p))
    (hLang : ∀ x, c x = 1 → ∃ y, c y = 1 ∧ y * (s y)⁻¹ = x) :
    ∃ a : TwistCoinvariants s ≃* TwistCoinvariants t,
      ∀ p, a (twistClass s p) = twistClass t (c p) := by
  have hd : c.comp (twistChange s) = (twistChange t).comp c := by
    apply MonoidHom.ext
    intro p
    change c (p * (s p)⁻¹) = c p * (t (c p))⁻¹
    rw [map_mul, map_inv, heq]
  have him : (twistChange s).range.map c = (twistChange t).range := by
    rw [← MonoidHom.range_comp, hd, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr hc,
      Subgroup.map_top]
  have hle : c.ker ≤ (twistChange s).range := by
    intro x hx
    obtain ⟨y, _, hy⟩ := hLang x hx
    exact ⟨y, hy⟩
  have hk : (twistChange s).range = ((twistClass t).comp c).ker := by
    unfold twistClass
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk', ← him, Subgroup.comap_map_eq_self hle]
  have hsur : Function.Surjective ((twistClass t).comp c) :=
    (QuotientGroup.mk'_surjective (twistChange t).range).comp hc
  exact ⟨QuotientGroup.liftEquiv _ hsur hk, fun _ => rfl⟩

/-- Changing coefficients applies the representation morphism pointwise to a cocycle. -/
private theorem cocycleFun_coeff {R Γ : Type u} [CommRing R] [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] {A B : Rep.{u} R Γ} [IsSmoothRep A] [IsSmoothRep B]
    (f : A ⟶ B) (z : cocycles A 1) (g : Fin 1 → Γ) :
    cocycleFun B ((HomologicalComplex.cyclesMap (coeffCochainsMap f) 1).hom z) g =
      f.hom (cocycleFun A z g) := by
  unfold cocycleFun
  rw [iCycles_cyclesMap_apply]
  rfl

/-- Projection from geometric points to components induces an isomorphism
on continuous first cohomology, compatible with geometric Frobenius evaluation. -/
theorem componentH1 : ComponentH1Statement.{u} := by
  intro k _ _ G _
  let c := componentProjection k G
  let frob := FiniteField.geometricFrobenius k (AlgebraicClosure k)
  obtain ⟨hc, _, _, ρ, _, hρ, _⟩ := pointComponents k G
  let act := MulDistribMulAction.compHom (componentGroup k G) ρ
  let s := MulDistribMulAction.toMulEquiv (geometricPoints k G) frob
  let t := MulDistribMulAction.toMulEquiv (componentGroup k G) frob
  let B := twistModule k (componentGroup k G)
  let f : pointModule k G ⟶ B := Rep.ofHom
    ⟨GaloisCohomology.uliftIntLinearMap (MonoidHom.toAdditive c), fun g =>
      LinearMap.ext fun x => congrArg Additive.ofMul (hρ g x.toMul)⟩
  obtain ⟨_, hs, _, hLang, _⟩ := neutralPoint k G
  let : IsSmoothRep (pointModule k G) := hs
  have hf : Function.Surjective f.hom := by
    intro b
    obtain ⟨p, hp⟩ := hc (Additive.toMul b)
    exact ⟨Additive.ofMul p, congrArg Additive.ofMul hp⟩
  let hb : IsSmoothRep B := IsSmoothRep.of_surjective f hf
  obtain ⟨eB, heB, _⟩ := twistEvaluation.{u,u,u} k (componentGroup k G)
  let H : pointH1 k G → Multiplicative (cohomology B 1) :=
    fun x => Multiplicative.ofAdd ((coeffMap f 1).hom x.toAdd)
  have eval (z : pointCocycles k G) : (eB (H (pointClass k G z))).val =
      twistClass t (c (cocycleValue k G z frob)) := by
    have hπ : (coeffMap f 1).hom ((cohomologyπ (pointModule k G) 1).hom z) =
        (cohomologyπ B 1).hom ((HomologicalComplex.cyclesMap (coeffCochainsMap f) 1).hom z) :=
      cohomologyπ_coeffMap_apply f 1 z
    change (eB (Multiplicative.ofAdd ((coeffMap f 1).hom
      ((cohomologyπ (pointModule k G) 1).hom z)))).val = _
    rw [hπ, heB, cocycleFun_coeff]
    rfl
  refine ⟨act, hρ, hs, hb, f, fun _ => rfl, ?_, eB, eval⟩
  obtain ⟨a, ha⟩ := projectCoinvariants s t c hc (hρ frob) hLang
  let aT := (a.subgroupMap (CommGroup.torsion _)).trans (MulEquiv.subgroupCongr a.map_torsion)
  obtain ⟨eP, heP, _⟩ := twistEvaluation.{u,u,u} k (geometricPoints k G)
  change ∀ z : pointCocycles k G, (eP (pointClass k G z)).val =
    twistClass s (cocycleValue k G z frob) at heP
  have square : eB ∘ H = aT ∘ eP := by
    funext x
    obtain ⟨z, hz⟩ := cohomologyπ_surjective (pointModule k G) 1 x.toAdd
    have hx : pointClass k G z = x := congrArg Multiplicative.ofAdd hz
    rw [← hx]
    apply Subtype.ext
    change (eB (H (pointClass k G z))).val = a (eP (pointClass k G z)).val
    rw [eval, heP, ha]
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective H
  rw [← eB.bijective.of_comp_iff' H, square]
  exact aT.bijective.comp eP.bijective

end Langlands.Ngo.Counting
