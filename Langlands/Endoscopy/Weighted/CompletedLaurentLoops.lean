import Langlands.Endoscopy.Weighted.CyclicDiscLoops
import Langlands.Ngo.Counting.LaurentPicardProof
import Langlands.GroupScheme.Lie.BaseChange
import Langlands.GroupScheme.Torus.Split
import Langlands.Galois.FiniteField.ComparisonProof

/-! # Laurent expansion of completed points at a geometric branch -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Counting
open Langlands.LocalGalois.Separable Langlands.LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Endoscopy.Weighted.CompletedLoops
section
variable {R F : Type u} [CommRing R] [Field F] [Algebra R F]
  {G : GroupScheme (Spec (CommRingCat.of R))}
  {J : GroupScheme (Spec (CommRingCat.of F))}
  (i : J ≅ (baseChange (algebraBaseMap R F)).obj G)
  (E : Type u) [Field E] [Algebra R E] [Algebra F E] [IsScalarTower R F E]

/-- Read the points of the generic group in the coordinates of a model. -/
def genericPoints : rationalPoints (baseChanged F E J) ≃* Lie.AffinePoints G E :=
  (baseChangeCoeffEquiv F E J).trans
    ((isoPointsEquiv i _).trans (Lie.affineBaseChangeEquiv R F G E))

theorem genericPoints_left (x : rationalPoints (baseChanged F E J)) :
    (genericPoints i E x).left = (baseChangeCoeffEquiv F E J x).left ≫
      i.hom.hom.hom.left ≫ pullback.fst G.X.hom (Spec.algebraMap R F) := by
  unfold genericPoints
  rfl

theorem genericPoints_extend (x : rationalPoints J) :
    (genericPoints i E (rationalExtend F E J x)).left =
      Spec.algebraMap F E ≫ x.left ≫ i.hom.hom.hom.left ≫
        pullback.fst G.X.hom (Spec.algebraMap R F) := by
  rw [genericPoints_left, baseChangeCoeffEquiv_rationalExtend]
  change (Lie.affineMap J (Algebra.ofId F E) (rationalCoeffEquiv F J x)).left ≫ _ = _
  rw [Lie.affineMap_apply, Over.comp_left, rationalCoeffEquiv_left, Category.assoc]
  rfl

theorem genericPoints_conjugate (τ : E ≃ₐ[F] E) (x : rationalPoints (baseChanged F E J)) :
    genericPoints i E (rationalConjugate F E J τ x) =
      Lie.affineMap G (τ.toAlgHom.restrictScalars R) (genericPoints i E x) := by
  unfold genericPoints
  simp only [MulEquiv.trans_apply, baseChangeCoeffEquiv_rationalConjugate]
  rw [← Lie.affineBaseChangeEquiv_naturality]
  apply congrArg (Lie.affineBaseChangeEquiv R F G E)
  change Lie.affineMap J τ.toAlgHom (baseChangeCoeffEquiv F E J x) ≫ i.hom.hom.hom = _
  rw [Lie.affineMap_apply, Category.assoc]
  rfl
end

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel
attribute [local instance] Langlands.Henniart.Laumon.laurentSeriesAlgebra
attribute [local instance] Langlands.Henniart.Laumon.laurentSeries_valuativeExtension

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω]
local notation "R" => PowerSeries K
local notation "F" => LaurentSeries K
variable {L : Type u} [Field L] [Algebra (LaurentSeries K) L]
local notation "E" => LaurentSeries Ω

local instance seriesTower : IsScalarTower R F E := by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  let f : CommAlgCat.of K K ⟶ CommAlgCat.of K Ω := CommAlgCat.ofHom (Algebra.ofId K Ω)
  exact (Loop.laurentMap_coe (k := CommRingCat.of K) f x).symm

variable {G : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K))))}
  {J : GroupScheme (Spec (CommRingCat.of (LaurentSeries K)))}
  (i : J ≅ (baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).obj G)

/-- The comparison at a single embedding of the residue field. -/
def branchPoints (e : L ≃ₐ[F] E) : rationalPoints (baseChanged F L J) ≃*
    (Loop.loop G).obj (CommAlgCat.of K Ω) :=
  (rationalTransport J e).trans (genericPoints i E)

theorem branchPoints_extend (e : L ≃ₐ[F] E) (x : rationalPoints J) :
    (branchPoints K Ω i e (rationalExtend F L J x)).left =
      Spec.algebraMap F E ≫ x.left ≫ i.hom.hom.hom.left ≫
        pullback.fst G.X.hom (Spec.algebraMap R F) := by
  change (genericPoints i E (rationalTransport J e (rationalExtend F L J x))).left = _
  rw [rationalTransport_extend J e x]
  exact genericPoints_extend i E x

section
variable [Finite K] [Algebra.IsAlgebraic K Ω]

theorem restrict_frob (τ : E ≃ₐ[F] E)
    (hτ : ∀ z n, (τ z).coeff n = Galois.FiniteField.geometric K Ω (z.coeff n)) :
    τ.toAlgHom.restrictScalars R =
      Loop.puncturedMap (k := CommRingCat.of K) (CyclicDisc.residueFrob K Ω) := by
  ext z n
  change (τ z).coeff n = FiniteField.geometricFrobenius K Ω (z.coeff n)
  rw [hτ, eq_comm, FiniteField.geometricFrobenius_eq_iff, ← Galois.FiniteField.arithmetic_apply]
  exact (Galois.FiniteField.arithmetic K Ω).apply_symm_apply _

theorem branchPoints_frob (e : L ≃ₐ[F] E) (σ : L ≃ₐ[F] L) (τ : E ≃ₐ[F] E)
    (h : ∀ z, e (σ z) = τ (e z))
    (hτ : ∀ z n, (τ z).coeff n = Galois.FiniteField.geometric K Ω (z.coeff n))
    (x : rationalPoints (baseChanged F L J)) :
    branchPoints K Ω i e (rationalConjugate F L J σ x) =
      (Loop.loop G).map (CyclicDisc.residueFrob K Ω) (branchPoints K Ω i e x) := by
  unfold branchPoints
  simp only [MulEquiv.trans_apply]
  erw [rationalTransport_conjugate J e σ τ h, genericPoints_conjugate i E, restrict_frob K Ω τ hτ]
  rfl
end

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 4000000 in
/-- A single Laurent expansion, valid for every lift of geometric Frobenius. -/
theorem exists_expansion [Finite K] [IsAlgClosure K Ω] :
    let F₀ := LaurentSeries K
    let L₀ := CompletedField F₀
    let E₀ := LaurentSeries Ω
    ∃ e : L₀ ≃ₐ[F₀] E₀,
      (∀ z, e z ∈ Set.range (algebraMap ↥𝒪[E₀] E₀) ↔ z ∈ Set.range (algebraMap ↥𝒪[L₀] L₀)) ∧
      ∀ (Fr : Gal(SeparableClosure F₀/F₀)),
        LocalGalois.SepClosed.absoluteResidueHom F₀ (SeparableClosure F₀) Fr =
          Galois.FiniteField.geometricFrobenius 𝓀[F₀] →
        let σ := completedFieldAut F₀ (Fr.restrictNormal (inertiaFixedField F₀))
        ∀ x, branchPoints K Ω i e (rationalConjugate F₀ L₀ J σ x) =
          (Loop.loop G).map (CyclicDisc.residueFrob K Ω) (branchPoints K Ω i e x) := by
  intro F₀ L₀ E₀
  obtain ⟨_, e, he, h⟩ := laurentPicard K Ω
  refine ⟨e, he, ?_⟩
  intro Fr hFr σ x
  obtain ⟨τ, _, _, hσ, hτ, _⟩ := h Fr hFr
  exact branchPoints_frob K Ω i e σ τ hσ hτ x

end Langlands.Endoscopy.Weighted.CompletedLoops
