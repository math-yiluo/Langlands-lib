import Langlands.Endoscopy.Weighted.TameCocycle
import Langlands.Endoscopy.Weighted.UnramifiedCubic
import Langlands.GroupScheme.Torus.FixedFieldSplitting

/-! # Uniformizer cocycles for unramified tori -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.TorusPointsTensorGalois Langlands.Ngo.Nonstandard Langlands.Ngo.Counting
open ValuativeRel LocalGalois.Separable Geometry.Building Geometry.Building.Kottwitz
open ClassFieldTheory.Local LocalDuality Representation StableOrbit TwistedConjugacy
open scoped CategoryTheory.MonObj TensorProduct Classical
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 14000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
local notation "Ω" => SeparableClosure F
local notation "I" => separableInertia F
local notation "X" => cocharacterLattice (baseChanged F Ω T)
local notation "A" => affinePoints T.toGrp (CommAlgCat.of F Ω)

/-- Inertia fixes all characters of this torus. -/
def InertiaFixesCharacters : Prop :=
  I ≤ (characterLattice.galoisRepresentation F Ω T).ker

namespace InertiaFixesCharacters
variable {T} (hu : InertiaFixesCharacters T) (hT : IsTorus T.toGrp)
include hu hT

theorem splitting : ∃ E : IntermediateField F Ω, FiniteDimensional F E ∧ IsGalois F E ∧
    E ≤ inertiaFixedField F ∧ IsSplitTorus (baseChanged F E T).toGrp := by
  let H := (characterLattice.galoisRepresentation F Ω T).ker
  obtain ⟨E₀, hfin, hgal, hs⟩ := exists_finiteGaloisSplittingField_inside Ω T.toGrp hT
  have hopen : IsOpen (H : Set Gal(Ω/F)) := by
    refine Subgroup.isOpen_mono (show E₀.fixingSubgroup ≤ H from ?_) E₀.fixingSubgroup_isOpen
    intro g hg
    exact MonoidHom.mem_ker.mpr (LinearMap.ext fun χ =>
      WeilProductRestriction.galoisRepresentation_eq_self_of_mem_fixingSubgroup T E₀ hs hg χ)
  let E := IntermediateField.fixedField H
  have he : E.fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hopen⟩
  have : FiniteDimensional F E := (InfiniteGalois.isOpen_iff_finite E).mp (he ▸ hopen)
  have : IsGalois F E := IsGalois.of_fixedField_normal_subgroup H
  refine ⟨E, inferInstance, inferInstance, ?_, isSplitTorus_of_fixingSubgroup T hT E ?_⟩
  · intro x hx
    exact (mem_inertiaFixedField_iff F _).mpr fun σ hσ =>
      (IntermediateField.mem_fixedField_iff _ _).mp hx σ (hu hσ)
  · rw [he]
    exact fun g hg χ => LinearMap.congr_fun (MonoidHom.mem_ker.mp hg) χ

theorem value (x : X) : ∃ t : torusKPoints F F T,
    affinePointMap T.toGrp (CommAlgCat.ofHom (inertiaFixedField F).val) t = atUniformizer F T x ∧
    ∃ y, (torusKottwitz F F T hT t).toAdd = inertiaProjection F (UnramifiedClosure F) Ω
      (torusAction F Ω T) y ∧
    Coinvariants.mk (torusAction F Ω T) y = Coinvariants.mk (torusAction F Ω T) x := by
  obtain ⟨E, hfin, hgal, he, hs⟩ := hu.splitting hT
  let : Fintype Gal(E/F) := Fintype.ofFinite _
  obtain ⟨v, rfl⟩ := (cocharacterLattice.towerExtension_bijective F E Ω T hs).surjective x
  let a := Units.map (algebraMap F E).toMonoidHom (localUniformizer F)
  let Q : Gal(E/F) → Additive Eˣ := fun g => if g = 1 then .ofMul a else 0
  have hi (i : I) : i.val.restrictNormal E = 1 := by
    ext y : 1
    apply (algebraMap E Ω).injective
    rw [AlgEquiv.restrictNormal_commutes]
    exact (mem_inertiaFixedField_iff F _).mp (he y.property) i.val i.property
  have hQ (i : I) (r : Gal(E/F)) : Q (i.val.restrictNormal E * r) =
      Additive.ofMul (Units.map (i.val.restrictNormal E).toMonoidHom (Q r).toMul) := by
    rw [hi, one_mul]
    rfl
  have hprod : ∏ r, (Q r).toMul = a := by
    rw [Finset.prod_eq_single_of_mem 1 (Finset.mem_univ _)]
    · simp [Q]
    · intro r _ hr
      simp [Q, hr]
  obtain ⟨t, ht, hh⟩ := ArithmeticComparison.frobenius_value F E E le_rfl le_sup_right T hT
    hs v Q hQ (localUniformizer F) (normalizedUnitOrder_localUniformizer F) (by
      rw [hprod, Units.coe_map]; rfl)
  refine ⟨t, ?_, hh⟩
  let : Algebra E E := (IntermediateField.inclusion (le_refl E)).toAlgebra
  have : IsScalarTower F E E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower E E Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply eq_of_geometricValue (hs.baseChange_fieldTower F E Ω T.toGrp)
  intro χ
  rw [ht, geometricValue_permutationPoint' F E E T hT hs v, atUniformizer,
    geometricValue_coefficientEvaluation_tmul, Finset.prod_eq_single_of_mem 1 (Finset.mem_univ _)]
  · rw [map_one, Module.End.one_apply]
    simp only [Q, ite_eq_left rfl, toMul_ofMul]
    rfl
  · intro r _ hr
    simp [Q, hr]

omit hu hT in
theorem smul_atUniformizer (σ : Gal(Ω/F)) (x : X) :
    σ • atUniformizer F T x = atUniformizer F T (torusAction F Ω T σ x) := by
  let a := Units.map (algebraMap F Ω).toMonoidHom (localUniformizer F)
  have he := coefficientEvaluation_galois_tmul F Ω T σ (.ofMul a) x
  have hfix : Units.map σ.toMonoidHom a = a := Units.ext (σ.commutes _)
  exact (congrArg Additive.toMul he.symm).trans (congrArg (fun b : Ωˣ =>
    (coefficientEvaluation F Ω T (.ofMul b ⊗ₜ[ULift.{u} ℤ] torusAction F Ω T σ x)).toMul) hfix)

omit hu hT in
theorem atUniformizer_neg (x : X) : atUniformizer F T (-x) = (atUniformizer F T x)⁻¹ := by
  unfold atUniformizer
  rw [TensorProduct.tmul_neg]
  exact congrArg Additive.toMul (map_neg (coefficientEvaluation F Ω T) _)

theorem cocycle (x : X) (hi : ∀ σ ∈ I, torusAction F Ω T σ x = x)
    {Fr : Gal(Ω/F)}
    (hFr : LocalGalois.SepClosed.absoluteResidueHom F Ω Fr =
      Galois.FiniteField.arithmeticFrobenius 𝓀[F])
    (hf : torusAction F Ω T Fr x = -x) :
    ∃ (z : Cocycle Gal(Ω/F) (A)) (hz : IsLocallyConstant z.val),
      (∀ i : I, z.val i.val = 1) ∧ z.val Fr = atUniformizer F T x ∧
      ∀ d, IsTorusClassMap F Ω T d →
        (d (lcClass z hz)).toAdd.val = Coinvariants.mk (torusAction F Ω T) x := by
  let a := atUniformizer F T x
  have hfix : a ∈ fixedGroup (I) (A) := by
    change ∀ i : I, i.val • atUniformizer F T x = _
    intro i
    rw [smul_atUniformizer, hi i.val i.property]
  have hn : frobeniusNorm (MulDistribMulAction.toMulEquiv _ Fr) a 2 = 1 := by
    rw [frobeniusNorm, frobeniusNorm, frobeniusNorm, map_one, mul_one]
    change a * (Fr • atUniformizer F T x) = 1
    rw [smul_atUniformizer, hf, atUniformizer_neg, mul_inv_cancel]
  have hlc : ∀ b : A, IsLocallyConstant (fun g : Gal(Ω/F) => g • b) := by
    have hG := hT.isConnectedReductive_of_fieldSplitting
    have : IsAffineHom T.toGrp.X.hom := hG.isAffineHom
    have : Smooth T.toGrp.X.hom := hG.smooth
    exact pointOrbit_locallyConstant F Ω T.toGrp
  obtain ⟨z, ⟨hz, hzi, hzF⟩, -⟩ := (cyclicCocycle Gal(Ω/F) (I) Fr
    (isFrobeniusLift_of_arithmetic F Fr hFr) _ hlc).2 a hfix 2 (by decide) hn
  obtain ⟨-, hcls⟩ := ArithmeticComparison.arithmeticTorusClass F T hT Fr hFr
  obtain ⟨t, ht, y, hk, hy⟩ := hu.value hT x
  refine ⟨z, hz, hzi, hzF, fun d hd => ?_⟩
  have h1 : ∀ i : I, z.val i.val = 1 * (i.val • (1 : A))⁻¹ := fun i => by
    rw [hzi i, smul_one, inv_one, one_mul]
  have h2 : HasUnramifiedValue F T hT Fr z 1 t y :=
    ⟨by rw [ht, hzF, inv_one, one_mul, smul_one, mul_one], hk⟩
  exact ((hcls z hz 1 h1).2 t y h2 d hd).symm.trans hy

end InertiaFixesCharacters
end Langlands.Endoscopy.Weighted
