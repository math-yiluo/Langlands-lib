import Langlands.Stabilization.Elliptic.TorusLocalizationReal
import Langlands.Endoscopy.Rigid.TorusTateNakayama.Nonarchimedean
import Langlands.Endoscopy.Rigid.TorusTateNakayama.FundamentalCocycle
import Langlands.Endoscopy.TransferFactor.ADataChangeEvaluation

/-! # A single finite place in the torus localization formula -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative IsDedekindDomain
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Elliptic.TorusTransfer

open Global GroupScheme Galois GaloisCohomology Endoscopy Endoscopy.LocalDuality TwistedConjugacy
open TransferFactor.Global LocalTorusComparison ClassFieldTheory.Global ClassFieldTheory.Local
open Global.AdelicFunctoriality Global.CompletionPadic
open scoped Global.AdelicFunctoriality.FiniteExtension
open ProfiniteCohomology BrauerComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

attribute [local instance] isGalois_adicCompletion FiniteExtension.local_finite

variable {F : Type} [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))

section LocalCocycle

variable (L : Type) [Field L] [Algebra F L] (p : Adeles F →ₐ[F] L)
  (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L)

/-- The local cocycle of an adelic cocycle at an embedding. -/
def localCocycle {b : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp}
    (hb : IsAdelicCocycle F T b) : Cocycle Gal(AlgebraicClosure L/L) (LocalPoints F L T) :=
  ⟨fun σ => localPoint F L T p j (b (decompositionMonoidHom L j σ)), fun σ τ => by
    simp only
    rw [map_mul, hb.2, map_mul, localPoint_decomposition]⟩

theorem localCocycle_isLocallyConstant {b : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp}
    (hb : IsAdelicCocycle F T b) : IsLocallyConstant (localCocycle T L p j hb).val :=
  (hb.1.comp_continuous (continuous_decompositionMonoidHom (Kv := L) j)).comp
    (localPoint F L T p j)

theorem isLocalComponent_localCocycle {b : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp}
    (hb : IsAdelicCocycle F T b) :
    IsLocalComponent F L T p j b
      (lcClass (localCocycle T L p j hb) (localCocycle_isLocallyConstant T L p j hb)) :=
  ⟨_, _, rfl, fun _ => rfl⟩

end LocalCocycle

section Factor

variable (L : Type) [Field L] [Algebra F L] (hT : IsTorus T.toGrp)
  (E : IntermediateField F (AlgebraicClosure F)) (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L)

/-- One factor of the norm product, in the coordinates of the Tate–Nakayama cochain. -/
theorem atEmbedding_cocharacterEval
    (y : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T))
    (mu : Endoscopy.Rigid.Ylat L (AlgebraicClosure L) (atField F L T))
    (hmu : chart F L T j hT (cocharacterLattice.towerExtension F E (AlgebraicClosure F) T y) = mu)
    (u : (AlgebraicClosure L)ˣ) :
    pointEquiv F L T (atEmbedding F T E L j y u) = Endoscopy.Rigid.cocharacterEval mu u :=
  (atEmbedding_point T L hT E j y mu hmu u).trans (TransferFactor.ADataChange.eval_eq mu u)

/-- `map_prod` with the two monoid structures read off the goal. -/
theorem prod_map_of {α β J : Type*} {_ : CommMonoid α} {_ : CommMonoid β} (f : α → β)
    (h1 : f 1 = 1) (hmul : ∀ a b, f (a * b) = f a * f b) (s : Finset J) (g : J → α) :
    f (∏ i ∈ s, g i) = ∏ i ∈ s, f (g i) :=
  map_prod (MonoidHom.mk ⟨f, h1⟩ hmul) g s

theorem pointEquiv_rowProduct {H : Type} [Group H] [Fintype H]
    {X U : Type} (ev : X → U → LocalPoints F L T) (f : H → X) (u : H × H → U) (k : H) :
    pointEquiv F L T (rowProduct ev f u k) = ∏ l, pointEquiv F L T (ev (f (k * l)) (u (k, l))) :=
  prod_map_of (pointEquiv F L T) (map_one _) (fun a b => map_mul _ a b) _ _

/-- A row product of evaluations at an embedding, reindexed and compared factor by factor
with cocharacter evaluations in the local coordinates. -/
theorem rowProduct_cocharacterEval {H Q : Type} [Group H] [Fintype H] {_ : Fintype Q}
    (f : H → cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T))
    (u : H × H → (AlgebraicClosure L)ˣ) (k : H) (e : Q ≃ H)
    (mus : Q → Endoscopy.Rigid.Ylat L (AlgebraicClosure L) (atField F L T))
    (us : Q → (AlgebraicClosure L)ˣ)
    (hmu : ∀ a, chart F L T j hT
      (cocharacterLattice.towerExtension F E (AlgebraicClosure F) T (f (k * e a))) = mus a)
    (hu : ∀ a, u (k, e a) = us a) :
    pointEquiv F L T (rowProduct (fun t a => atEmbedding F T E L j t a) f u k) =
      ∏ a, Endoscopy.Rigid.cocharacterEval (mus a) (us a) := by
  rw [pointEquiv_rowProduct]
  refine (Fintype.prod_equiv e.symm _ _ fun l => ?_).trans rfl
  obtain ⟨a, rfl⟩ := e.surjective l
  rw [Equiv.symm_apply_apply, ← hu a]
  exact atEmbedding_cocharacterEval T L hT E j (f (k * e a)) (mus a) (hmu a) (u (k, e a))

end Factor

section Level

variable (ιP : PlaceEmbeddings F (AlgebraicClosure F)) (E : IntermediateField F (AlgebraicClosure F))
  [NumberField E] [IsGalois F E] [FiniteDimensional F E] (v : HeightOneSpectrum (NumberField.RingOfIntegers F))

local instance completedAlgebra :
    Algebra ((localPlace ιP E v).adicCompletion E) (AlgebraicClosure (v.adicCompletion F)) :=
  GaloisCohomology.completionAlgebra ιP E v

local instance completedTower :
    IsScalarTower (v.adicCompletion F) ((localPlace ιP E v).adicCompletion E)
      (AlgebraicClosure (v.adicCompletion F)) :=
  GaloisCohomology.isScalarTower_completionAlgebra ιP E v

/-- The image of the completed splitting field in the local algebraic closure. -/
def completedRange :
    FiniteGaloisIntermediateField (v.adicCompletion F) (AlgebraicClosure (v.adicCompletion F)) :=
  let φ := IsScalarTower.toAlgHom (v.adicCompletion F) ((localPlace ιP E v).adicCompletion E)
    (AlgebraicClosure (v.adicCompletion F))
  haveI : FiniteDimensional (v.adicCompletion F) φ.fieldRange :=
    φ.equivFieldRange.toLinearEquiv.finiteDimensional
  haveI : IsGalois (v.adicCompletion F) φ.fieldRange := IsGalois.of_algEquiv φ.equivFieldRange
  .mk φ.fieldRange

/-- The level of the completed splitting field. -/
def completedLevel : Endoscopy.Rigid.Level (v.adicCompletion F) (AlgebraicClosure (v.adicCompletion F)) :=
  ⟨fixingOpenNormalSubgroup (completedRange ιP E v), 1⟩

/-- Restriction to the completed splitting field. -/
abbrev completedRes :
    Gal(AlgebraicClosure (v.adicCompletion F)/v.adicCompletion F) →* CompletionGalois v (localPlace ιP E v) :=
  AlgEquiv.restrictNormalHom ((localPlace ιP E v).adicCompletion E)

theorem mem_completedLevel_iff (σ : Gal(AlgebraicClosure (v.adicCompletion F)/v.adicCompletion F)) :
    σ ∈ ((completedLevel ιP E v).subgroup : Subgroup _) ↔ completedRes ιP E v σ = 1 := by
  change σ ∈ (completedRange ιP E v).fixingSubgroup ↔ _
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h
    apply AlgEquiv.ext
    intro y
    apply (algebraMap ((localPlace ιP E v).adicCompletion E)
      (AlgebraicClosure (v.adicCompletion F))).injective
    change algebraMap _ _ (σ.restrictNormal ((localPlace ιP E v).adicCompletion E) y) =
      algebraMap _ _ y
    rw [AlgEquiv.restrictNormal_commutes]
    exact h _ ⟨y, rfl⟩
  · rintro h x ⟨y, rfl⟩
    have h1 := AlgEquiv.restrictNormal_commutes σ ((localPlace ιP E v).adicCompletion E) y
    change completedRes ιP E v σ = 1 at h
    rw [show σ.restrictNormal ((localPlace ιP E v).adicCompletion E) = 1 from h] at h1
    exact h1.symm

/-- Restriction on the quotient of the level. -/
def quotRes : (completedLevel ιP E v).Quot →* CompletionGalois v (localPlace ιP E v) :=
  QuotientGroup.lift _ (completedRes ιP E v) fun σ h => (mem_completedLevel_iff ιP E v σ).mp h

theorem quotRes_mk (σ : Gal(AlgebraicClosure (v.adicCompletion F)/v.adicCompletion F)) :
    quotRes ιP E v (σ : (completedLevel ιP E v).Quot) = completedRes ιP E v σ := rfl

/-- A local unit cocycle read on the quotient of the level. -/
def kalethaCocycle (z : CompletionUnitCocycle v (localPlace ιP E v))
    (a b : (completedLevel ιP E v).Quot) : (AlgebraicClosure (v.adicCompletion F))ˣ :=
  Units.map (algebraMap ((localPlace ιP E v).adicCompletion E)
    (AlgebraicClosure (v.adicCompletion F))).toMonoidHom (z (quotRes ιP E v a, quotRes ιP E v b))

theorem kalethaCocycle_smul (z : CompletionUnitCocycle v (localPlace ιP E v))
    (σ τ ρ : Gal(AlgebraicClosure (v.adicCompletion F)/v.adicCompletion F)) :
    σ • kalethaCocycle ιP E v z τ ρ = Additive.toMul (unitInclusion ((localPlace ιP E v).adicCompletion E)
      (AlgebraicClosure (v.adicCompletion F))
      ((unitsRepresentation (v.adicCompletion F) ((localPlace ιP E v).adicCompletion E)).ρ
        (completedRes ιP E v σ)
        (z.toCocycle₂ (completedRes ιP E v τ, completedRes ιP E v ρ)))) := by
  apply Units.ext
  exact (AlgEquiv.restrictNormal_commutes σ ((localPlace ιP E v).adicCompletion E) _).symm

theorem kalethaCocycle_isTwoCocycle (z : CompletionUnitCocycle v (localPlace ιP E v)) :
    Endoscopy.Rigid.IsTwoCocycle
      (fun σ τ : Gal(AlgebraicClosure (v.adicCompletion F)/v.adicCompletion F) =>
        kalethaCocycle ιP E v z σ τ) := by
  refine ⟨(completedLevel ιP E v).isLocallyConstant_quot (kalethaCocycle ιP E v z),
    fun σ τ ρ => ?_⟩
  have key := (groupCohomology.mem_cocycles₂_iff (z.toCocycle₂ : _ → _)).mp z.toCocycle₂.2
    (completedRes ιP E v σ) (completedRes ιP E v τ) (completedRes ιP E v ρ)
  rw [← map_mul, ← map_mul] at key
  have h := congrArg (fun x => Additive.toMul (unitInclusion ((localPlace ιP E v).adicCompletion E)
    (AlgebraicClosure (v.adicCompletion F)) x)) key
  simp only [map_add, toMul_add] at h
  rw [kalethaCocycle_smul]
  exact h.symm.trans (mul_comm _ _)

theorem kalethaCocycle_fixed (z : CompletionUnitCocycle v (localPlace ιP E v))
    (σ : Gal(AlgebraicClosure (v.adicCompletion F)/v.adicCompletion F))
    (hσ : σ ∈ ((completedLevel ιP E v).subgroup : Subgroup _))
    (a b : (completedLevel ιP E v).Quot) :
    Units.map (σ : AlgebraicClosure (v.adicCompletion F) →* AlgebraicClosure (v.adicCompletion F))
      (kalethaCocycle ιP E v z a b) = kalethaCocycle ιP E v z a b := by
  apply Units.ext
  change σ (algebraMap _ _ _) = algebraMap _ _ _
  have h : σ ∈ (completedRange ιP E v).fixingSubgroup := hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at h
  exact h _ ⟨_, rfl⟩

theorem completedLevel_index :
    (((completedLevel ιP E v).subgroup : Subgroup
      Gal(AlgebraicClosure (v.adicCompletion F)/v.adicCompletion F)).index : ℚ) =
      (Module.finrank (v.adicCompletion F) ((localPlace ιP E v).adicCompletion E) : ℚ) := by
  have h := IntermediateField.finrank_eq_fixingSubgroup_index
    (AlgebraicClosure (v.adicCompletion F)) (completedRange ιP E v).toIntermediateField
  have h2 : Module.finrank (v.adicCompletion F) (completedRange ιP E v).toIntermediateField =
      Module.finrank (v.adicCompletion F) ((localPlace ιP E v).adicCompletion E) :=
    (IsScalarTower.toAlgHom (v.adicCompletion F) ((localPlace ιP E v).adicCompletion E)
      (AlgebraicClosure (v.adicCompletion F))).equivFieldRange.toLinearEquiv.finrank_eq.symm
  change ((completedRange ιP E v).fixingSubgroup.index : ℚ) = _
  rw [← h, h2]

theorem quotRes_bijective : Function.Bijective (quotRes ιP E v) := by
  constructor
  · intro a b h
    induction a using QuotientGroup.induction_on with | H σ => ?_
    induction b using QuotientGroup.induction_on with | H τ => ?_
    rw [quotRes_mk, quotRes_mk] at h
    apply QuotientGroup.eq.mpr
    rw [mem_completedLevel_iff, map_mul, map_inv, h, inv_mul_cancel]
  · intro g
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := v.adicCompletion F)
      (K₁ := (localPlace ιP E v).adicCompletion E) (E := AlgebraicClosure (v.adicCompletion F)) g
    exact ⟨σ, rfl⟩


section Fundamental

attribute [local instance] finiteVal finiteLocal finiteChar

/-- The class formation used for the arithmetic global fundamental classes. -/
abbrev arithmeticFamily : InvariantFamily.{0, 0} (residuePrime v) :=
  (localRelativeClassFormation.{0} (residuePrime v)).choose

theorem kalethaCocycle_hasInvariant (z : CompletionUnitCocycle v (localPlace ιP E v))
    (hz : IsFundamentalClass (padicField v).Carrier ((localPlace ιP E v).adicCompletion E)
      ((arithmeticFamily v).relative (padicField v) ((localPlace ιP E v).adicCompletion E))
      z.cohomologyClass) :
    Endoscopy.Rigid.HasInvariant
      (GaloisCohomology.Local.invariant (v.adicCompletion F) (AlgebraicClosure (v.adicCompletion F)))
      (fun σ τ => kalethaCocycle ιP E v z σ τ)
      (ClassFieldTheory.Local.rationalClass (1 / (((completedLevel ιP E v).subgroup : Subgroup
        Gal(AlgebraicClosure (v.adicCompletion F)/v.adicCompletion F)).index : ℚ))) := by
  obtain ⟨w, hw, hwv⟩ := exists_cocycle_relativeToContinuous_H2π (v.adicCompletion F)
    ((localPlace ιP E v).adicCompletion E) (AlgebraicClosure (v.adicCompletion F)) z.toCocycle₂
  refine ⟨w, funext fun x => hwv x, ?_⟩
  have hspec := (localRelativeClassFormation.{0} (residuePrime v)).choose_spec
  have h1 := finiteInvariant_unitsTowerMap v ((localPlace ιP E v).adicCompletion E)
    (arithmeticFamily v) hspec.1 hspec.2.1.2.2.1
    (groupCohomology.H2π _ z.toCocycle₂)
  rw [hw, unitsModuleContinuousEquiv_symm_relativeToContinuous, completedLevel_index]
  change GaloisCohomology.finiteInvariant v _ = _
  rw [h1]
  refine hz.trans ?_
  rw [reciprocalClass, one_div]

theorem kalethaCocycle_isFundamental (z : CompletionUnitCocycle v (localPlace ιP E v))
    (hz : IsFundamentalClass (padicField v).Carrier ((localPlace ιP E v).adicCompletion E)
      ((arithmeticFamily v).relative (padicField v) ((localPlace ιP E v).adicCompletion E))
      z.cohomologyClass) :
    Endoscopy.Rigid.IsFundamentalCocycle
      (GaloisCohomology.Local.invariant (v.adicCompletion F) (AlgebraicClosure (v.adicCompletion F)))
      (completedLevel ιP E v) (kalethaCocycle ιP E v z) :=
  ⟨fun σ hσ a b => kalethaCocycle_fixed ιP E v z σ hσ a b, kalethaCocycle_isTwoCocycle ιP E v z,
    kalethaCocycle_hasInvariant ιP E v z hz⟩

end Fundamental

end Level

end Langlands.Stabilization.Elliptic.TorusTransfer
