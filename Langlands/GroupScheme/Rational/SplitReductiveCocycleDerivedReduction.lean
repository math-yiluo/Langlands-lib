import Langlands.GroupScheme.CocycleKernelTwist
import Langlands.GroupScheme.Derived.CocenterQuotientProof
import Langlands.GroupScheme.GaloisCocycle
import Langlands.GroupScheme.SplitUnipotentTorsor.VectorRetract
import Langlands.GroupScheme.Torus.FieldCocycleDescent
import Langlands.GroupScheme.Torus.FiniteGaloisSplitMaximal
import Langlands.GroupScheme.Torus.SplitCocharacterGeneration
import Langlands.GroupScheme.Torus.SplitDescent

/-! # Cocycle reduction to the derived subgroup of a split reductive group -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false

private theorem rationalPoints_surjective_of_cocharacter_surjective
    {K : Type u} [Field K] {T Q : CommGroupScheme (Spec (CommRingCat.of K))}
    (f : T ⟶ Q) (hQ : IsSplitTorus Q.toGrp)
    (hf : Function.Surjective (fun ν : cocharacterLattice T => ν ≫ f)) :
    Function.Surjective (rationalPoints.map (CommGroupScheme.groupHom f)) := by
  intro y
  obtain ⟨J, _, ν, hν⟩ := hQ.exists_cocharacterPoints_prod
  obtain ⟨x, hx⟩ := hν y
  choose lifts hlifts using fun j => hf (ν j)
  refine ⟨∏ j, CocharacterUniformizer.cocharacterPoints K T (lifts j) (x j), ?_⟩
  rw [map_prod, hx]
  refine Finset.prod_congr rfl fun j _ => ?_
  conv_rhs => rw [← hlifts j]
  simp only [CocharacterUniformizer.cocharacterPoints, MonoidHom.comp_apply,
    rationalPoints.map_apply, Category.assoc]
  rfl

/-- If the derived subgroup of a connected reductive group with a split
maximal torus has trivial cocycles on a field-extension cover, the group
also has trivial cocycles on that cover. -/
def SplitReductiveCocycleDerivedReductionStatement : Prop :=
  ∀ (k L : Type u) [Field k] [Field L] [Algebra k L]
    (C D : GroupScheme (Spec (CommRingCat.of k))) (i : D ⟶ C),
    IsConnectedReductive C → HasSplitMaximalTorus C → IsDerivedSubgroup i →
    (∀ τ : Cocycle D (GaloisCocycle.cover k L), τ.IsTrivial) →
    ∀ ξ : Cocycle C (GaloisCocycle.cover k L), ξ.IsTrivial

theorem splitReductiveCocycleDerivedReduction :
    SplitReductiveCocycleDerivedReductionStatement.{u} := by
  intro k L _ _ _ C D i hC ⟨T, t, hT, ht⟩ hi hvanish ξ
  let b := algebraBaseMap k L
  let B := GroupScheme.baseChange b
  let A := CommGroupScheme.baseChange b
  obtain ⟨Q, q, -, hq, -, hmax⟩ := cocenterQuotientExistence k C D i hC hi
  have hself : GaloisPointComparison.baseMap k k = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 _
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  have hQ := (hmax T t ht k (hT.baseChange _)).1
  change IsSplitTorus ((GroupScheme.baseChange (GaloisPointComparison.baseMap k k)).obj Q.toGrp) at hQ
  rw [hself] at hQ
  have hQ₀ : IsSplitTorus Q.toGrp := hQ.of_baseChange_of_isIso (𝟙 _)
  have hcov := fieldExtension_fpqc k L
  let : IsAffineHom (GaloisCocycle.cover k L).hom := inferInstanceAs (IsAffineHom b)
  let : Flat (GaloisCocycle.cover k L).hom := hcov.2.1
  let : Surjective (GaloisCocycle.cover k L).hom := hcov.1
  obtain ⟨f, hf⟩ := Cocycle.isTrivial_of_isSplitTorus_overField hQ₀ (ξ.map q)
  obtain ⟨hQL, hs⟩ := hmax T t ht L (hT.baseChange b)
  have hpoints := rationalPoints_surjective_of_cocharacter_surjective
    (A.map (Additive.ofMul (t ≫ q) : T ⟶ Q)) hQL hs
  obtain ⟨x, hx⟩ := hpoints ((baseChangeBasePointsEquiv b Q.toGrp).symm f)
  have hx' : (x ≫ (B.map t).hom.hom) ≫ (B.map q).hom.hom =
      (baseChangeBasePointsEquiv b Q.toGrp).symm f := by
    rw [Category.assoc, ← Grp.comp_hom_hom, ← Functor.map_comp]
    exact hx
  let g := baseChangeBasePointsEquiv b C (x ≫ (B.map t).hom.hom)
  have hg : g ≫ q.hom.hom = f := by
    rw [← baseChangeBasePointsEquiv_comp, hx', MulEquiv.apply_symm_apply]
  have hgf {Z : Over (Spec (CommRingCat.of k))} (a a' : Z ⟶ GaloisCocycle.cover k L) :
      (ξ.map q).toFun a a' = (Cocycle.coboundary (g ≫ q.hom.hom)).toFun a a' := by
    rw [hg]
    exact hf a a'
  let : Mono i.hom.hom.left := hi.1.mono
  let e := hq.kernelIso (⟨Over.mono_of_mono_left _, rfl⟩ :
    (SubgroupFunctor.range i).IsRepresentedBy i)
  let τ := Cocycle.kernelTwist ξ q g hgf
  have hτ : τ.IsTrivial :=
    Cocycle.IsTrivial.of_map_retract e.inv e.hom e.inv_hom_id (hvanish (τ.map e.inv))
  exact Cocycle.isTrivial_of_kernelTwist ξ q g hgf hτ

end Langlands.GroupScheme
