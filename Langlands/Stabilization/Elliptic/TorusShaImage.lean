import Langlands.Cohomology.Tate.TateClassRestriction
import Langlands.Stabilization.Elliptic.TorusShaLift
import Langlands.Stabilization.Elliptic.IdeleTensorSupport
import Langlands.ClassFieldTheory.Global.IdeleClassFundamentalTateInput
import Langlands.Cohomology.Tate.FreeTensorCupProof
import Langlands.Cohomology.Tate.NegativeHomologyComparison
import Langlands.Cohomology.GroupHomologyCharacterDuality
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # The image of the idèles in degree-zero Tate cohomology of idèle classes tensored with a
lattice -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.TorusShaImage

open _root_.CategoryTheory NumberField IsDedekindDomain
open Langlands.ClassFieldTheory.Global Langlands.ClassFieldTheory.Local
open Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic FundamentalClass
open Langlands.GaloisCohomology Langlands.Tate IdeleTensorSupport
open scoped _root_.CategoryTheory.MonoidalCategory

set_option autoImplicit false

theorem arithmetic_spec :
    FundamentalClass.Generates arithmeticClasses ∧ FundamentalClass.Restriction arithmeticClasses ∧
    FundamentalClass.Inflation arithmeticClasses ∧
    FundamentalClass.LocalCompatibility (fun p _ => (localRelativeClassFormation.{0} p).choose)
      arithmeticClasses :=
  (fundamentalClass_exists (fun p _ => (localRelativeClassFormation.{0} p).choose)
    fun p _ => ⟨(localRelativeClassFormation.{0} p).choose_spec.2.1,
      (localRelativeClassFormation.{0} p).choose_spec.1⟩).choose_spec

section Image

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [IsGalois F E]

/-- The arithmetic global fundamental class is a Tate class. -/
theorem isTateClass_arithmeticClasses :
    IsTateClass (relativeIdeleClassRepresentation F E) (arithmeticClasses F E) := by
  intro S
  obtain ⟨h1, h2, h3⟩ := fundamentalClass_subgroupConditions (F := F) (E := E) arithmeticClasses
    arithmetic_spec.1 arithmetic_spec.2.1 S
  refine ⟨ModuleCat.isZero_of_subsingleton _, ?_, fun y => ?_⟩
  · rw [← Nat.card_zmultiples, h3, AddSubgroup.card_top, h2]
  · have hy : y ∈ AddSubgroup.zmultiples ((groupCohomology.map S.subtype
        (𝟙 (Rep.res S.subtype (relativeIdeleClassRepresentation F E))) 2).hom
          (arithmeticClasses F E)) := by
      rw [h3]
      exact AddSubgroup.mem_top y
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    exact ⟨m, hm.symm⟩

/-- On a subgroup of order one, the restriction of the fundamental class lifts to the idèles
(both are zero). -/
theorem exists_lift_of_card_eq_one (S : Subgroup (E ≃ₐ[F] E)) (hS : Nat.card S = 1) :
    ∃ w : groupCohomology (Rep.res S.subtype (relativeIdeleRepresentation F E)) 2,
      (groupCohomology.map (MonoidHom.id S)
          ((Rep.resFunctor S.subtype).map (ideleQuotientCoefficients F E)) 2).hom w =
        (groupCohomology.map S.subtype (𝟙 _) 2).hom (arithmeticClasses F E) := by
  refine ⟨0, ?_⟩
  rw [map_zero]
  have h := (isTateClass_arithmeticClasses (F := F) (E := E) S).2.1
  rw [hS, AddMonoid.addOrderOf_eq_one_iff] at h
  exact h.symm

variable (wf : HeightOneSpectrum (𝓞 F) → HeightOneSpectrum (𝓞 E))
  [hwf : ∀ v, (wf v).asIdeal.LiesOver v.asIdeal] (wi : InfinitePlace F → InfinitePlace E)
  (hwi : ∀ v, (wi v).comap (algebraMap F E) = v)

include hwi in
/-- **The image of the idèles.** If the restriction of the fundamental class to the decomposition
group of every chosen infinite place lifts to the idèles, the image of
`Ĥ^{2+(-2)}(G, J_E ⊗ X)` in `Ĥ^{2+(-2)}(G, C_E ⊗ X)` is the cup product of the fundamental
class with the sum of the corestrictions `Ĥ^{-2}(D_i, X) → Ĥ^{-2}(G, X)`. -/
theorem range_map_eq
    (X : Rep.{0} NormalizedTwoCocycle.CoefficientScalars.{0} (E ≃ₐ[F] E))
    [Module.Free NormalizedTwoCocycle.CoefficientScalars.{0} X]
    [Module.Finite NormalizedTwoCocycle.CoefficientScalars.{0} X]
    [hq : ∀ i, Fintype ((E ≃ₐ[F] E) ⧸ blockSubgroup wf wi i)]
    [∀ i, Fintype (blockSubgroup wf wi i)]
    (hinf : ∀ v, ∃ w : groupCohomology (Rep.res (blockSubgroup wf wi (.inr v)).subtype
        (relativeIdeleRepresentation F E)) 2,
      (groupCohomology.map (MonoidHom.id (blockSubgroup wf wi (.inr v)))
          ((Rep.resFunctor (blockSubgroup wf wi (.inr v)).subtype).map
            (ideleQuotientCoefficients F E)) 2).hom w =
        (groupCohomology.map (blockSubgroup wf wi (.inr v)).subtype (𝟙 _) 2).hom
          (arithmeticClasses F E)) :
    LinearMap.range ((tateCohomologyFunctor (2 + -2)).map
        (ideleQuotientCoefficients F E ⊗ₘ 𝟙 X)).hom =
      Submodule.map (tensorH2Cup (relativeIdeleClassRepresentation F E) X (-2)
        (arithmeticClasses F E))
        (⨆ i, LinearMap.range (corestriction (blockSubgroup wf wi i) X (-2))) := by
  refine range_tensor_map_eq (relativeIdeleClassRepresentation F E) X (arithmeticClasses F E)
    (relativeIdeleRepresentation F E) (ideleQuotientCoefficients F E)
    isTateClass_arithmeticClasses (blockSubgroup wf wi) (-2)
    (range_map_le_iSup_range_corestriction wf wi hwi X (ideleQuotientCoefficients F E)) ?_
  rintro (v | v)
  · exact TorusShaLift.exists_lift_finite v (wf v)
  · exact hinf v

end Image

section Generic

universe u

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

/-- For a morphism with surjective underlying map, the classes of invariants modulo the image of
invariants are degree-zero Tate cohomology modulo the image. -/
theorem ker_zeroClass_mkQ {A B : Rep.{u} R G} (f : A ⟶ B) (hf : Function.Surjective f.hom) :
    LinearMap.ker ((LinearMap.range ((tateCohomologyFunctor 0).map f).hom).mkQ ∘ₗ zeroClass B) =
      LinearMap.range ((Rep.invariantsFunctor R G).map f).hom := by
  ext b
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := zeroClass_surjective A y
    rw [zeroClass_naturality, ← sub_eq_zero, ← map_sub, zeroClass_eq_zero_iff] at hy
    obtain ⟨c, hc⟩ := hy
    obtain ⟨c', rfl⟩ := hf c
    refine ⟨a - normToInvariants A c', ?_⟩
    apply Subtype.ext
    have hc' := congrArg Subtype.val hc
    rw [map_sub, Submodule.coe_sub]
    change (f.hom a.1 - f.hom (A.ρ.norm c')) = b.1
    have hn : f.hom (A.ρ.norm c') = B.ρ.norm (f.hom c') := by
      simp only [Representation.norm, LinearMap.sum_apply, map_sum, Rep.hom_comm_apply]
    rw [hn]
    change f.hom a.1 - (normToInvariants B (f.hom c')).1 = b.1
    rw [hc', Submodule.coe_sub]
    change f.hom a.1 - (f.hom a.1 - b.1) = b.1
    abel
  · rintro ⟨a, rfl⟩
    exact ⟨zeroClass A a, zeroClass_naturality f a⟩

/-- The isomorphism `B^G / f(A^G) ≅ Ĥ⁰(G, B) / f(Ĥ⁰(G, A))` for `f` with surjective underlying
map. -/
def zeroCokernelEquiv {A B : Rep.{u} R G} (f : A ⟶ B) (hf : Function.Surjective f.hom) :
    (B.ρ.invariants ⧸ LinearMap.range ((Rep.invariantsFunctor R G).map f).hom) ≃ₗ[R]
      (tateCohomology B 0 ⧸ LinearMap.range ((tateCohomologyFunctor 0).map f).hom) :=
  (Submodule.quotEquivOfEq _ _ (ker_zeroClass_mkQ f hf).symm).trans
    (LinearMap.quotKerEquivOfSurjective _
      ((Submodule.mkQ_surjective _).comp (zeroClass_surjective B)))

theorem zeroCokernelEquiv_mk {A B : Rep.{u} R G} (f : A ⟶ B) (hf : Function.Surjective f.hom)
    (b : B.ρ.invariants) :
    zeroCokernelEquiv f hf (Submodule.Quotient.mk b) = Submodule.Quotient.mk (zeroClass B b) :=
  rfl

/-- Additive equivalence of quotients induced by a linear equivalence. -/
def quotientAddEquiv {S M N : Type*} [Ring S] [AddCommGroup M] [Module S M] [AddCommGroup N]
    [Module S N] (e : M ≃ₗ[S] N) (P : Submodule S M) (Q : Submodule S N)
    (h : P.map (e : M →ₗ[S] N) = Q) : (M ⧸ P) ≃+ (N ⧸ Q) :=
  (Submodule.Quotient.equiv P Q e h).toAddEquiv

theorem quotientAddEquiv_mk {S M N : Type*} [Ring S] [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] (e : M ≃ₗ[S] N) (P : Submodule S M) (Q : Submodule S N)
    (h : P.map (e : M →ₗ[S] N) = Q) (x : M) :
    quotientAddEquiv e P Q h (Submodule.Quotient.mk x) = Submodule.Quotient.mk (e x) :=
  rfl

/-- The additive form of `zeroCokernelEquiv`. -/
def zeroCokernelAddEquiv {A B : Rep.{u} R G} (f : A ⟶ B) (hf : Function.Surjective f.hom) :
    (B.ρ.invariants ⧸ LinearMap.range ((Rep.invariantsFunctor R G).map f).hom) ≃+
      (tateCohomology B 0 ⧸ LinearMap.range ((tateCohomologyFunctor 0).map f).hom) :=
  (zeroCokernelEquiv f hf).toAddEquiv

/-- In degree `-2`, the corestriction from `H` corresponds to the pushforward in first group
homology. -/
theorem map_range_corestriction (X : Rep.{u} R G) (H : Subgroup G) [Fintype H] [Fintype (G ⧸ H)] :
    Submodule.map ((TateCohomology.isoGroupHomology (-((1 : ℕ) + 1 : ℤ)) 1 rfl).app X).hom.hom
        (LinearMap.range (corestriction H X (-((1 : ℕ) + 1 : ℤ)))) =
      LinearMap.range (groupHomology.map H.subtype (𝟙 (Rep.res H.subtype X)) 1).hom := by
  have h := corestriction_groupHomology H X 1
  let iX := (TateCohomology.isoGroupHomology (-((1 : ℕ) + 1 : ℤ)) 1 rfl).app X
  let iH := (TateCohomology.isoGroupHomology (-((1 : ℕ) + 1 : ℤ)) 1 rfl).app (Rep.res H.subtype X)
  have key : ∀ x, iX.hom (corestriction H X (-((1 : ℕ) + 1 : ℤ)) x) =
      groupHomology.map H.subtype (𝟙 (Rep.res H.subtype X)) 1 (iH.hom x) := by
    intro x
    have hx : corestriction H X (-((1 : ℕ) + 1 : ℤ)) x =
        iX.inv (groupHomology.map H.subtype (𝟙 (Rep.res H.subtype X)) 1 (iH.hom x)) :=
      ConcreteCategory.congr_hom h x
    rw [hx]
    exact Iso.inv_hom_id_apply iX _
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨iH.hom x, (key x).symm⟩
  · rintro ⟨z, rfl⟩
    let z' : (groupHomology.functor R H 1).obj (Rep.res H.subtype X) := z
    refine ⟨corestriction H X _ (iH.inv z'), ⟨iH.inv z', rfl⟩, ?_⟩
    change iX.hom (corestriction H X _ (iH.inv z')) = _
    rw [key]
    have hz : iH.hom (iH.inv z') = z' := Iso.inv_hom_id_apply iH z'
    rw [hz]

/-- `Ĥ^{-2}(G, X)` modulo corestrictions is first group homology modulo corestrictions. -/
def homologyQuotientEquiv (X : Rep.{u} R G) {ι : Type*} (D : ι → Subgroup G)
    [∀ i, Fintype (D i)] [∀ i, Fintype (G ⧸ D i)] :
    (tateCohomology X (-((1 : ℕ) + 1 : ℤ)) ⧸
        ⨆ i, LinearMap.range (corestriction (D i) X (-((1 : ℕ) + 1 : ℤ)))) ≃+
      (groupHomology X 1 ⧸ ⨆ i, LinearMap.range
        (groupHomology.map (D i).subtype (𝟙 (Rep.res (D i).subtype X)) 1).hom) :=
  quotientAddEquiv ((TateCohomology.isoGroupHomology (-((1 : ℕ) + 1 : ℤ)) 1 rfl).app X).toLinearEquiv
    _ _ (by rw [Submodule.map_iSup]; exact iSup_congr fun i => map_range_corestriction X (D i))

end Generic

section Theta

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [IsGalois F E]
  (wf : HeightOneSpectrum (𝓞 F) → HeightOneSpectrum (𝓞 E))
  [hwf : ∀ v, (wf v).asIdeal.LiesOver v.asIdeal] (wi : InfinitePlace F → InfinitePlace E)
  (hwi : ∀ v, (wi v).comap (algebraMap F E) = v)

include hwi in
/-- Cup product with the fundamental class identifies `Ĥ^{-2}(G, X)` modulo corestrictions with
`Ĥ^{2+(-2)}(G, C_E ⊗ X)` modulo the image of the idèles. -/
def thetaQuotientEquiv
    (X : Rep.{0} NormalizedTwoCocycle.CoefficientScalars.{0} (E ≃ₐ[F] E))
    [Module.Free NormalizedTwoCocycle.CoefficientScalars.{0} X]
    [Module.Finite NormalizedTwoCocycle.CoefficientScalars.{0} X]
    [hq : ∀ i, Fintype ((E ≃ₐ[F] E) ⧸ blockSubgroup wf wi i)]
    [∀ i, Fintype (blockSubgroup wf wi i)]
    (hinf : ∀ v, ∃ w : groupCohomology (Rep.res (blockSubgroup wf wi (.inr v)).subtype
        (relativeIdeleRepresentation F E)) 2,
      (groupCohomology.map (MonoidHom.id (blockSubgroup wf wi (.inr v)))
          ((Rep.resFunctor (blockSubgroup wf wi (.inr v)).subtype).map
            (ideleQuotientCoefficients F E)) 2).hom w =
        (groupCohomology.map (blockSubgroup wf wi (.inr v)).subtype (𝟙 _) 2).hom
          (arithmeticClasses F E)) :
    (tateCohomology X (-2) ⧸
        ⨆ i, LinearMap.range (corestriction (blockSubgroup wf wi i) X (-2))) ≃+
      (tateCohomology (relativeIdeleClassRepresentation F E ⊗ X) (2 + -2) ⧸
        LinearMap.range ((tateCohomologyFunctor (2 + -2)).map
          (ideleQuotientCoefficients F E ⊗ₘ 𝟙 X)).hom) :=
  quotientAddEquiv
    (LinearEquiv.ofBijective (tensorH2Cup (relativeIdeleClassRepresentation F E) X (-2)
      (arithmeticClasses F E))
      (freeTensorCup _ (relativeIdeleClassRepresentation F E) X (arithmeticClasses F E)
        isTateClass_arithmeticClasses (-2)))
    _ _ (range_map_eq wf wi hwi X hinf).symm

include hwi in
theorem thetaQuotientEquiv_mk
    (X : Rep.{0} NormalizedTwoCocycle.CoefficientScalars.{0} (E ≃ₐ[F] E))
    [Module.Free NormalizedTwoCocycle.CoefficientScalars.{0} X]
    [Module.Finite NormalizedTwoCocycle.CoefficientScalars.{0} X]
    [hq : ∀ i, Fintype ((E ≃ₐ[F] E) ⧸ blockSubgroup wf wi i)]
    [∀ i, Fintype (blockSubgroup wf wi i)]
    (hinf : ∀ v, ∃ w : groupCohomology (Rep.res (blockSubgroup wf wi (.inr v)).subtype
        (relativeIdeleRepresentation F E)) 2,
      (groupCohomology.map (MonoidHom.id (blockSubgroup wf wi (.inr v)))
          ((Rep.resFunctor (blockSubgroup wf wi (.inr v)).subtype).map
            (ideleQuotientCoefficients F E)) 2).hom w =
        (groupCohomology.map (blockSubgroup wf wi (.inr v)).subtype (𝟙 _) 2).hom
          (arithmeticClasses F E))
    (w : tateCohomology X (-2)) :
    thetaQuotientEquiv wf wi hwi X hinf (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (tensorH2Cup (relativeIdeleClassRepresentation F E) X (-2)
        (arithmeticClasses F E) w) :=
  quotientAddEquiv_mk _ _ _ _ w

omit [NumberField F] [IsGalois F E] in
/-- The quotient map `J_E ⊗ X → C_E ⊗ X` is surjective. -/
theorem quot_tensor_surjective
    (X : Rep.{0} NormalizedTwoCocycle.CoefficientScalars.{0} (E ≃ₐ[F] E)) :
    Function.Surjective (ideleQuotientCoefficients F E ⊗ₘ 𝟙 X).hom := by
  change Function.Surjective (TensorProduct.map (ideleQuotientCoefficients F E).hom.toLinearMap
    (LinearMap.id : X →ₗ[NormalizedTwoCocycle.CoefficientScalars.{0}] X))
  exact TensorProduct.map_surjective (ideleQuotientCoefficients_surjective F E)
    Function.surjective_id

include hwi in
/-- **Finite-level image computation.** The invariants of `C_E ⊗ X` modulo the image of the
invariants of `J_E ⊗ X` are first group homology of `X` modulo the corestrictions from the
decomposition groups of the chosen places. -/
def cokernelEquiv
    (X : Rep.{0} NormalizedTwoCocycle.CoefficientScalars.{0} (E ≃ₐ[F] E))
    [Module.Free NormalizedTwoCocycle.CoefficientScalars.{0} X]
    [Module.Finite NormalizedTwoCocycle.CoefficientScalars.{0} X]
    [hq : ∀ i, Fintype ((E ≃ₐ[F] E) ⧸ blockSubgroup wf wi i)]
    [∀ i, Fintype (blockSubgroup wf wi i)]
    (hinf : ∀ v, ∃ w : groupCohomology (Rep.res (blockSubgroup wf wi (.inr v)).subtype
        (relativeIdeleRepresentation F E)) 2,
      (groupCohomology.map (MonoidHom.id (blockSubgroup wf wi (.inr v)))
          ((Rep.resFunctor (blockSubgroup wf wi (.inr v)).subtype).map
            (ideleQuotientCoefficients F E)) 2).hom w =
        (groupCohomology.map (blockSubgroup wf wi (.inr v)).subtype (𝟙 _) 2).hom
          (arithmeticClasses F E)) :
    ((relativeIdeleClassRepresentation F E ⊗ X : Rep _ _).ρ.invariants ⧸
        LinearMap.range ((Rep.invariantsFunctor _ _).map
          (ideleQuotientCoefficients F E ⊗ₘ 𝟙 X)).hom) ≃+
      (groupHomology X 1 ⧸ ⨆ i, LinearMap.range
        (groupHomology.map (blockSubgroup wf wi i).subtype
          (𝟙 (Rep.res (blockSubgroup wf wi i).subtype X)) 1).hom) :=
  (zeroCokernelAddEquiv _ (quot_tensor_surjective X)).trans
    ((thetaQuotientEquiv wf wi hwi X hinf).symm.trans
      (homologyQuotientEquiv X (blockSubgroup wf wi)))

include hwi in
theorem cokernelEquiv_symm_apply
    (X : Rep.{0} NormalizedTwoCocycle.CoefficientScalars.{0} (E ≃ₐ[F] E))
    [Module.Free NormalizedTwoCocycle.CoefficientScalars.{0} X]
    [Module.Finite NormalizedTwoCocycle.CoefficientScalars.{0} X]
    [hq : ∀ i, Fintype ((E ≃ₐ[F] E) ⧸ blockSubgroup wf wi i)]
    [∀ i, Fintype (blockSubgroup wf wi i)]
    (hinf : ∀ v, ∃ w : groupCohomology (Rep.res (blockSubgroup wf wi (.inr v)).subtype
        (relativeIdeleRepresentation F E)) 2,
      (groupCohomology.map (MonoidHom.id (blockSubgroup wf wi (.inr v)))
          ((Rep.resFunctor (blockSubgroup wf wi (.inr v)).subtype).map
            (ideleQuotientCoefficients F E)) 2).hom w =
        (groupCohomology.map (blockSubgroup wf wi (.inr v)).subtype (𝟙 _) 2).hom
          (arithmeticClasses F E))
    (r : groupHomology X 1 ⧸ ⨆ i, LinearMap.range
      (groupHomology.map (blockSubgroup wf wi i).subtype
        (𝟙 (Rep.res (blockSubgroup wf wi i).subtype X)) 1).hom) :
    zeroCokernelAddEquiv _ (quot_tensor_surjective X) ((cokernelEquiv wf wi hwi X hinf).symm r) =
      thetaQuotientEquiv wf wi hwi X hinf ((homologyQuotientEquiv X (blockSubgroup wf wi)).symm r) :=
  AddEquiv.apply_symm_apply _ _

end Theta

end Langlands.Stabilization.Elliptic.TorusShaImage
