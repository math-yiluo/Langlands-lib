import Langlands.Analysis.CechGroupCohomologyDirectSum
import Langlands.Representation.Homological.GroupCohomologyScalarComparison
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.ShortComplex.Linear

/-! # Group cohomology base change from an equivariant convex Čech cover -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.Analysis

open CategoryTheory groupCohomology Langlands.Cohomology
open scoped TensorProduct

variable {K L G : Type} [Field K] [Field L] [Algebra K L] [Group G]

local notation "R" => repRestrictScalars K L G
local notation "M" => ModuleCat.restrictScalars (algebraMap K L)

private def basisTensorEquiv {I : Type} (b : Module.Basis I K L)
    (V : Type) [AddCommGroup V] [Module K V] : (I →₀ V) ≃ₗ[K] L ⊗[K] V := by
  classical
  exact (TensorProduct.finsuppScalarLeft K V I).symm ≪≫ₗ b.repr.symm.rTensor V

private theorem basisTensorEquiv_single {I : Type} (b : Module.Basis I K L)
    {V : Type} [AddCommGroup V] [Module K V] (i : I) (v : V) :
    basisTensorEquiv b V (Finsupp.single i v) = b i ⊗ₜ[K] v := by
  classical
  simp [basisTensorEquiv, TensorProduct.finsuppScalarLeft_symm_apply_single]

private def basisRepEquiv {I : Type} (b : Module.Basis I K L) (A : Rep K G) :
    (I →₀ A) ≃ₗ[K] (R).obj ((repExtendScalars K L G).obj A) where
  toAddEquiv := (basisTensorEquiv b A).toAddEquiv.trans
    (RestrictScalars.addEquiv K L (L ⊗[K] A)).symm
  map_smul' r x := by
    change (RestrictScalars.addEquiv K L (L ⊗[K] A)).symm (basisTensorEquiv b A (r • x)) =
      r • (RestrictScalars.addEquiv K L (L ⊗[K] A)).symm (basisTensorEquiv b A x)
    rw [map_smul, ← algebraMap_smul L r, RestrictScalars.addEquiv_symm_map_algebraMap_smul]

private def basisRepIso {I : Type} (b : Module.Basis I K L) (A : Rep K G) :
    Rep.of (A.ρ.finsupp I) ≅ (R).obj ((repExtendScalars K L G).obj A) :=
  Rep.mkIso (Representation.Equiv.mk (basisRepEquiv b A) fun g => by
    apply Finsupp.lhom_ext
    intro i v
    apply (RestrictScalars.addEquiv K L (L ⊗[K] A)).injective
    change basisTensorEquiv b A (A.ρ.finsupp I g (Finsupp.single i v)) =
      baseChangeRepresentation L A.ρ g (basisTensorEquiv b A (Finsupp.single i v))
    rw [A.ρ.finsupp_single, basisTensorEquiv_single, basisTensorEquiv_single,
      baseChangeRepresentation_apply_tmul])

private theorem basisRepIso_single {I : Type} (b : Module.Basis I K L) (A : Rep K G) (i : I) :
    finsuppRepSingle A i ≫ (basisRepIso b A).hom =
      (repExtendScalarsUnit K L G).app A ≫
        (R).map (b i • 𝟙 ((repExtendScalars K L G).obj A)) := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  apply (RestrictScalars.addEquiv K L (L ⊗[K] A)).injective
  change basisTensorEquiv b A (Finsupp.single i v) = b i • ((1 : L) ⊗ₜ[K] v)
  rw [basisTensorEquiv_single, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private theorem groupCohomology_map_smul_id (B : Rep L G) (l : L) (q : ℕ) :
    (groupCohomology.functor L G q).map (l • 𝟙 B) = l • 𝟙 (groupCohomology B q) := by
  have h : (cochainsFunctor L G).map (l • 𝟙 B) = l • 𝟙 (inhomogeneousCochains B) := by
    ext n f
    rfl
  change HomologicalComplex.homologyMap ((cochainsFunctor L G).map (l • 𝟙 B)) q = _
  rw [h]
  change ShortComplex.homologyMap (l • 𝟙 ((inhomogeneousCochains B).sc q)) = _
  rw [ShortComplex.homologyMap_smul, ShortComplex.homologyMap_id]
  rfl

private theorem groupCohomologyRestrictScalarsIso_smul (B : Rep L G) (l : L) (q : ℕ)
    (x : groupCohomology ((R).obj B) q) :
    (show groupCohomology B q from (groupCohomologyRestrictScalarsIso K L q).hom.app B
      ((groupCohomology.functor K G q).map ((R).map (l • 𝟙 B)) x)) =
    l • (show groupCohomology B q from (groupCohomologyRestrictScalarsIso K L q).hom.app B x) := by
  let e := groupCohomologyRestrictScalarsIso K L (G := G) q
  have h := e.hom.naturality (l • 𝟙 B)
  change (groupCohomology.functor K G q).map ((R).map (l • 𝟙 B)) ≫ e.hom.app B =
    e.hom.app B ≫ (M).map ((groupCohomology.functor L G q).map (l • 𝟙 B)) at h
  rw [groupCohomology_map_smul_id] at h
  exact congrArg (fun f : groupCohomology ((R).obj B) q ⟶ (M).obj (groupCohomology B q) =>
    (show groupCohomology B q from f x)) h

private theorem baseChange_bijective_of_basis {I : Type} {X : Type*} {U : G → Set X}
    (b : Module.Basis I K L) (A : Rep K G) (hU : IsCechTranslationInvariant U)
    (hne : (U 1).Nonempty) (hfin : {g : G | (U 1 ∩ U g).Nonempty}.Finite)
    (hA : CechCoefficientsExact U A) (hD : CechCoefficientsExact U (I →₀ A)) (q : ℕ) :
    Function.Bijective (groupCohomologyScalarComparison ((repExtendScalarsUnit K L G).app A) q) := by
  let B := (repExtendScalars K L G).obj A
  let D := Rep.of (A.ρ.finsupp I)
  let H := groupCohomology.functor K G q
  let e := basisRepIso b A
  let η := (repExtendScalarsUnit K L G).app A
  let E := (groupCohomologyRestrictScalarsIso K L (G := G) q).hom.app B
  let β := basisTensorEquiv b (groupCohomology A q)
  let ψ := finsuppGroupCohomologyComparison (I := I) A q
  let t : groupCohomology D q →ₗ[K] (M).obj (groupCohomology B q) := (H.map e.hom ≫ E).hom
  let : IsScalarTower K L ((M).obj (groupCohomology B q)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let f : L ⊗[K] groupCohomology A q →ₗ[L] (M).obj (groupCohomology B q) :=
    groupCohomologyScalarComparison η q
  have hcomp : t ∘ₗ ψ = f.restrictScalars K ∘ₗ β.toLinearMap := by
    apply Finsupp.lhom_ext
    intro i x
    change t (ψ (Finsupp.single i x)) = f (β (Finsupp.single i x))
    have hβ : β (Finsupp.single i x) = b i ⊗ₜ[K] x := basisTensorEquiv_single b i x
    have he (f₁ : A ⟶ D) (f₂ : D ⟶ (R).obj B) :
        E (H.map (f₁ ≫ f₂) x) = E (H.map f₂ (H.map f₁ x)) :=
      congrArg (fun g => E (g x)) (H.map_comp f₁ f₂)
    calc
      _ = E (H.map e.hom (H.map (finsuppRepSingle A i) x)) :=
        congrArg t (finsuppGroupCohomologyComparison_single A q i x)
      _ = E (H.map (finsuppRepSingle A i ≫ e.hom) x) := (he _ _).symm
      _ = E (H.map (η ≫ (R).map (b i • 𝟙 B)) x) :=
        congrArg (fun g => E (H.map g x)) (basisRepIso_single b A i)
      _ = E (H.map ((R).map (b i • 𝟙 B)) (H.map η x)) :=
        congrArg (fun g => E (g x)) (H.map_comp η ((R).map (b i • 𝟙 B)))
      _ = f (b i ⊗ₜ[K] x) :=
        (groupCohomologyRestrictScalarsIso_smul B (b i) q (H.map η x)).trans
          (groupCohomologyScalarComparison_tmul η q (b i) x).symm
      _ = f (β (Finsupp.single i x)) := (congrArg f hβ).symm
  have ht : Function.Bijective t := ConcreteCategory.bijective_of_isIso (H.map e.hom ≫ E)
  have hψ : Function.Bijective ψ :=
    finsuppGroupCohomologyComparison_bijective A hU hne hfin hA hD q
  have hf : Function.Bijective (f.restrictScalars K ∘ₗ β.toLinearMap) :=
    hcomp ▸ ht.comp hψ
  exact (Function.Bijective.of_comp_iff f β.bijective).mp hf

/-- For a convex equivariant Čech cover with finitely many identity neighbors,
group cohomology commutes with scalar extension from a characteristic-zero field. -/
def CechGroupCohomologyBaseChangeStatement : Prop :=
  ∀ (K L G : Type) [Field K] [Field L] [Algebra K L] [CharZero K] [Group G]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {U : G → Set X}, IsCechTranslationInvariant U → (U 1).Nonempty →
    {g : G | (U 1 ∩ U g).Nonempty}.Finite →
    (∀ g, IsOpen (U g)) → (∀ g, Convex ℝ (U g)) → Convex ℝ (⋃ g, U g) →
    ∀ (A : Rep K G) (q : ℕ), Function.Bijective
      (groupCohomologyScalarComparison ((repExtendScalarsUnit K L G).app A) q)

theorem cechGroupCohomologyBaseChange : CechGroupCohomologyBaseChangeStatement := by
  intro K L G _ _ _ _ _ X _ _ _ U hU hne hfin hopen hconv hunion A q
  let : Module ℚ A := Module.compHom A (algebraMap ℚ K)
  let I := Module.Basis.ofVectorSpaceIndex K L
  let b : Module.Basis I K L := Module.Basis.ofVectorSpace K L
  exact baseChange_bijective_of_basis b A hU hne hfin
    (convexCoverCechExact_rat hopen hconv hunion A)
    (convexCoverCechExact_rat hopen hconv hunion (I →₀ A)) q

end Langlands.Analysis
