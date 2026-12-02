import Langlands.Correspondence.Laumon.IntegralPointResidueComparison
import Mathlib.Algebra.Module.Torsion.Free
import WeilConjectures.RingTheory.QuotientLevelTor

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [local instance 20000] ModuleCat.extendScalars_additive_succ

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing PadicAlgCl
open scoped CategoryTheory.Functor Pointwise

namespace Langlands.Henniart.Laumon

section PrincipalQuotient

variable {R A : Type (u + 1)} [CommRing R] [CommRing A] (q : R →+* A)
  (t : R) (hq : Function.Surjective q) (hk : RingHom.ker q = Ideal.span {t})

private abbrev principalQuotientAdj := ModuleCat.extendRestrictScalarsAdj.{u + 1, u + 1, u + 1} q

local notation "adj" => principalQuotientAdj

include hq hk in
private theorem principalQuotientUnit_exact_surjective (M : ModuleCat.{u + 1} R) :
    Function.Exact (fun x : M ↦ t • x) ((adj q).unit.app M) ∧
      Function.Surjective ((adj q).unit.app M) := by
  constructor
  · intro x
    constructor
    · intro hx
      have h := ModuleCat.mem_of_extendRestrictScalarsAdj_unit_app_eq_zero q hq x hx
      rw [hk, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at h
      obtain ⟨y, -, hy⟩ := h
      exact ⟨y, hy⟩
    · rintro ⟨y, rfl⟩
      have ht : q t = 0 := RingHom.mem_ker.mp (hk ▸ Ideal.mem_span_singleton_self t)
      change ((adj q).unit.app M).hom (t • y) = 0
      rw [LinearMap.map_smul]
      change q t • (show (ModuleCat.extendScalars.{u + 1, u + 1, u + 1} q).obj M from
        ((adj q).unit.app M) y) = 0
      rw [ht, zero_smul]
  · exact ModuleCat.exists_extendRestrictScalarsAdj_unit_app_eq q hq

private def principalQuotientSequence (P : CochainComplex (ModuleCat.{u + 1} R) ℤ) :
    ShortComplex (CochainComplex (ModuleCat.{u + 1} R) ℤ) := by
  let F : ModuleCat.{u + 1} R ⥤ ModuleCat.{u + 1} A :=
    ModuleCat.extendScalars.{u + 1, u + 1, u + 1} q
  let G : ModuleCat.{u + 1} A ⥤ ModuleCat.{u + 1} R := ModuleCat.restrictScalars.{u + 1} q
  letI : F.Additive := ModuleCat.extendScalars_additive_succ.{u} q
  letI : G.Additive := inferInstanceAs (ModuleCat.restrictScalars.{u + 1} q).Additive
  let P' : CochainComplex (ModuleCat.{u + 1} A) ℤ := (F.mapHomologicalComplex (.up ℤ)).obj P
  let unit : 𝟭 _ ⟶ F ⋙ G := (adj q).unit
  let v : P ⟶ (G.mapHomologicalComplex (.up ℤ)).obj P' :=
    { f := fun i ↦ unit.app (P.X i)
      comm' := fun i j _ ↦ unit.naturality (P.d i j) }
  refine ShortComplex.mk
    (((Linear.toCatCenter R (ModuleCat.{u + 1} R) t).mapHomologicalComplex (.up ℤ)).app P) v ?_
  ext i x
  change (adj q).unit.app (P.X i) (t • x) = 0
  exact ((principalQuotientUnit_exact_surjective q t hq hk (P.X i)).1 (t • x)).2 ⟨x, rfl⟩

private theorem principalQuotientSequence_shortExact
    (P : CochainComplex (ModuleCat.{u + 1} R) ℤ)
    (hP : ∀ i : ℤ, Function.Injective (fun x : P.X i ↦ t • x)) :
    (principalQuotientSequence q t hq hk P).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  exact ModuleCat.shortComplex_shortExact _
    (principalQuotientUnit_exact_surjective q t hq hk (P.X i)).1
    (hP i) (principalQuotientUnit_exact_surjective q t hq hk (P.X i)).2

end PrincipalQuotient

section Point

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : FiniteIntermediateField ℓ)

private theorem integralPointResidueHom_ker (π : integers ℓ E.1)
    (hπ : IsLocalRing.maximalIdeal (integers ℓ E.1) = Ideal.span {π}) :
    RingHom.ker (integralPointResidueHom.{u} ℓ E) =
      Ideal.span {shrinkRingEquiv.{0, u} ℓ E.1 π} := by
  let e := shrinkRingEquiv.{0, u} ℓ E.1
  have h : Ideal.span {e π} = Ideal.map e.toRingHom (Ideal.span {π}) := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  rw [h, ← hπ]
  ext a
  obtain ⟨a, rfl⟩ := e.surjective a
  rw [RingHom.mem_ker]
  change ULift.ringEquiv.symm (integersResidue ℓ E.1 (e.symm (e a))) = 0 ↔
    a ∈ ((IsLocalRing.maximalIdeal (integers ℓ E.1)).map e.toRingHom).comap e.toRingHom
  rw [Ideal.comap_map_of_bijective e.toRingHom (show Function.Bijective e.toRingHom from
    e.bijective), e.symm_apply_apply,
    map_eq_zero_iff _ ULift.ringEquiv.symm.injective]
  exact IsLocalRing.residue_eq_zero_iff _

variable (k : Type u) [Field k] [IsSepClosed k]

private abbrev pointIntegers (_k : Type u) := Shrink.{u + 1} (integers ℓ E.1)
private abbrev pointResidue (_k : Type u) := ResidueFieldCoeff.{u} ℓ E.1
private abbrev pointResidueHom (_k : Type u) := integralPointResidueHom.{u} ℓ E

local notation "R" => pointIntegers ℓ E k
local notation "κ" => pointResidue ℓ E k
local notation "q" => pointResidueHom ℓ E k

/-- The residue cohomology of an integral point complex is computed by termwise residue
extension of any termwise free model of its integral sections. -/
def IntegralPointResidueModelStatement : Prop :=
  ∀ (K : DerivedCategory (PointModIntegral ℓ k E))
    (P : CochainComplex (ModuleCat.{u + 1} R) ℤ), (∀ i : ℤ, Module.Free R (P.X i)) →
    (DerivedCategory.Q.obj P ≅ (pointSectionsIntegral ℓ k E).mapDerivedCategory.obj K) →
    ∀ i : ℤ,
      Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} κ) i).obj
        ((pointResidueCohomology ℓ E k).obj K) ≅
        (((ModuleCat.extendScalars.{u + 1, u + 1, u + 1} q).mapHomologicalComplex
          (.up ℤ)).obj P).homology i)

set_option maxHeartbeats 800000 in
theorem nonempty_pointResidueCohomologyModelIso : IntegralPointResidueModelStatement ℓ E k := by
  intro K P hP e i
  obtain ⟨π, hπ⟩ := isPrincipal_maximalIdeal_integers ℓ E.1
  rw [Ideal.submodule_span_eq] at hπ
  let t : R := shrinkRingEquiv ℓ E.1 π
  have ht : t ≠ 0 := by
    intro ht
    have hπ₀ : π = 0 := (map_eq_zero_iff _ (shrinkRingEquiv ℓ E.1).injective).mp ht
    apply maximalIdeal_integers_ne_bot ℓ E.1
    simpa [hπ₀] using hπ
  have hP' (j : ℤ) : Function.Injective (fun x : P.X j ↦ t • x) := by
    let eR : R ≃+* integers ℓ E.1 := (shrinkRingEquiv ℓ E.1).symm
    let : IsDomain R := Function.Injective.isDomain eR eR.injective
    let : Module.Free R (P.X j) := hP j
    exact smul_right_injective (P.X j) ht
  let hS := principalQuotientSequence_shortExact q t (integralPointResidueHom_surjective ℓ E)
    (integralPointResidueHom_ker ℓ E π hπ) P hP'
  rcases exists_distinguished_pointResidueCohomology ℓ E k K π hπ with ⟨g, δ, hT⟩
  let z := Linear.toCatCenter R (ModuleCat.{u + 1} R) t
  let θ := isoTriangleOfIso₁₂ (DerivedCategory.triangleOfSES hS)
    (Triangle.mk (z.derivedCategory.app _) g δ)
    (DerivedCategory.triangleOfSES_distinguished hS) hT e e (by
      change DerivedCategory.Q.map ((z.mapHomologicalComplex (.up ℤ)).app P) ≫ e.hom =
        e.hom ≫ z.derivedCategory.app _
      rw [← CatCenter.derivedCategory_app_Q_obj]
      exact (CatCenter.naturality z.derivedCategory e.hom).symm)
  let G := ModuleCat.restrictScalars.{u + 1} q
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u + 1} R) i
  let P' :=
    ((ModuleCat.extendScalars.{u + 1, u + 1, u + 1} q).mapHomologicalComplex (.up ℤ)).obj P
  let B := (pointResidueCohomology ℓ E k).obj K
  let eH : G.obj ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} κ) i).obj B) ≅
      G.obj (P'.homology i) :=
    (G.mapDerivedCategoryHomologyFunctorIso i).app B ≪≫
      H.mapIso (Triangle.π₃.mapIso θ).symm ≪≫
      H.mapIso ((G.mapDerivedCategoryFactors.app P').symm) ≪≫
      ((G.mapDerivedCategoryHomologyFunctorIso i).app (DerivedCategory.Q.obj P')).symm ≪≫
      G.mapIso ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u + 1} κ) i).app P')
  refine ⟨(eH.toLinearEquiv.toAddEquiv.toLinearEquiv ?_).toModuleIso⟩
  intro a x
  obtain ⟨a, rfl⟩ := integralPointResidueHom_surjective ℓ E a
  exact eH.hom.hom.map_smul a x

end Point

end Langlands.Henniart.Laumon
