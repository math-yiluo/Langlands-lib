import Langlands.Endoscopy.Rigid.TorusTateNakayama.FundamentalClass
import Langlands.Endoscopy.LocalDuality.TorusDualityProof
import Langlands.Endoscopy.Weighted.ArithmeticTorusHelpers
import Langlands.Geometry.Building.Kottwitz.InducedTorusNormValue

/-! # The local class map of a torus computed by the Tate–Nakayama cochain of a level -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IntermediateField
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Rigid

open Langlands.GroupScheme Langlands.GroupScheme.TorusPointsTensorGalois
open Langlands.ClassFieldTheory.Local Langlands.GaloisCohomology.Local Tate groupCohomology
open Representation Multiplicative LocalDuality

/-- A lattice equivalence compatible with a surjection of acting groups identifies the torsion
coinvariants, with the identification computed on representatives, and preserves evaluation of
fixed characters. -/
theorem exists_torsionTransport {G H M N : Type u} [Group G] [Group H]
    [AddCommGroup M] [AddCommGroup N] (ρ : Representation ℤ G M) (τ : Representation ℤ H N)
    (r : H → G) (hr : Function.Surjective r) (f : M ≃+ N)
    (hf : ∀ (h : H) (x : M), f (ρ (r h) x) = τ h (f x)) :
    ∃ q : TorsionCoinvariants ρ ≃+ TorsionCoinvariants τ,
      (∀ (ξ : TorsionCoinvariants ρ) (y : N), Coinvariants.mk τ y = (q ξ).val →
        ξ.val = Coinvariants.mk ρ (f.symm y)) ∧
      ∀ κ : fixedDual τ, ∃ χ : fixedDual ρ,
        (∀ x : M, χ.val (ofAdd x) = κ.val (ofAdd (f x))) ∧
        ∀ ξ : TorsionCoinvariants ρ, torsionRestriction ρ χ (ofAdd ξ) =
          torsionRestriction τ κ (ofAdd (q ξ)) := by
  let p : Coinvariants ρ →ₗ[ℤ] Coinvariants τ := Coinvariants.lift ρ
    (Coinvariants.mk τ ∘ₗ f.toAddMonoidHom.toIntLinearMap) (by
      intro g
      obtain ⟨h, rfl⟩ := hr g
      apply LinearMap.ext
      intro x
      change Coinvariants.mk τ (f (ρ (r h) x)) = Coinvariants.mk τ (f x)
      rw [hf, Coinvariants.mk_self_apply])
  let i : Coinvariants τ →ₗ[ℤ] Coinvariants ρ := Coinvariants.lift τ
    (Coinvariants.mk ρ ∘ₗ f.symm.toAddMonoidHom.toIntLinearMap) (by
      intro h
      apply LinearMap.ext
      intro y
      obtain ⟨x, rfl⟩ := f.surjective y
      change Coinvariants.mk ρ (f.symm (τ h (f x))) = Coinvariants.mk ρ (f.symm (f x))
      rw [← hf, f.symm_apply_apply, f.symm_apply_apply, Coinvariants.mk_self_apply])
  let e : Coinvariants ρ ≃ₗ[ℤ] Coinvariants τ := LinearEquiv.ofLinearMap p i (by
      apply LinearMap.ext
      intro y
      obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective τ y
      exact congrArg (Coinvariants.mk τ) (f.apply_symm_apply v)) (by
      apply LinearMap.ext
      intro x
      obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective ρ x
      exact congrArg (Coinvariants.mk ρ) (f.symm_apply_apply v))
  have ht : (Submodule.torsion ℤ (Coinvariants ρ)).map e.toLinearMap =
      Submodule.torsion ℤ (Coinvariants τ) := by
    ext y
    constructor
    · rintro ⟨x, ⟨n, hn⟩, rfl⟩
      refine ⟨n, ?_⟩
      change (n : ℤ) • e x = 0
      rw [← map_smul, show (n : ℤ) • x = 0 from hn, map_zero]
    · rintro ⟨n, hn⟩
      refine ⟨e.symm y, ⟨n, ?_⟩, e.apply_symm_apply y⟩
      change (n : ℤ) • e.symm y = 0
      rw [← map_smul, show (n : ℤ) • y = 0 from hn, map_zero]
  refine ⟨(e.ofSubmodules _ _ ht).toAddEquiv, fun ξ y hy => ?_, fun κ => ?_⟩
  · have hy' : e ξ.val = Coinvariants.mk τ y := hy.symm
    calc ξ.val = e.symm (e ξ.val) := (e.symm_apply_apply _).symm
      _ = e.symm (Coinvariants.mk τ y) := by rw [hy']
      _ = Coinvariants.mk ρ (f.symm y) := rfl
  let χ : fixedDual ρ := ⟨κ.val.comp f.toAddMonoidHom.toMultiplicative, by
    intro g x
    obtain ⟨h, rfl⟩ := hr g
    change κ.val (ofAdd (f (ρ (r h) x))) = κ.val (ofAdd (f x))
    rw [hf, κ.property]⟩
  refine ⟨χ, fun _ => rfl, fun ξ => ?_⟩
  change onCoinvariants ρ χ (ofAdd ξ.val) = onCoinvariants τ κ (ofAdd (p ξ.val))
  obtain ⟨x, hx⟩ := Coinvariants.mk_surjective ρ ξ.val
  rw [← hx]
  rfl

section Formula

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

/-- At a level whose field splits `T`, the inflation to `Γ` of the evaluated normalized tensor
cochain of the finite cocycle of `c` is the Tate–Nakayama cochain of `c`. -/
theorem Level.relativeExtend_normZeroCochain (i : Level F K) (c : i.Quot → i.Quot → Kˣ)
    (hc : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ a b, Units.map (σ : K →* K) (c a b) = c a b)
    (h2 : IsTwoCocycle (fun σ τ : K ≃ₐ[F] K => c σ τ))
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hE : IsSplitTorus (baseChanged F i.field T).toGrp)
    [Fintype (i.field ≃ₐ[F] i.field)] (x : cocharacterLattice (baseChanged F i.field T))
    (σ : K ≃ₐ[F] K) :
    GaloisPoint.relativeExtend F i.field K T.toGrp (coefficientEvaluation F i.field T
        (normZeroCochain (unitsRepresentation F i.field) (latticeRepresentation F i.field T)
          (i.finiteCocycle c hc h2) x (σ.restrictNormal i.field))).toMul =
      tateNakayamaCochain i c (cocharacterLattice.towerExtension F i.field K T x) σ := by
  rw [normZeroCochain, Geometry.Building.Kottwitz.InducedCocharacterBasis.relativeExtend_coefficientEvaluation_sum,
    map_sum, toMul_sum, tateNakayamaCochain]
  refine (Fintype.prod_equiv i.quotEquiv.toEquiv _ _ fun a => ?_).symm
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective a
  have hτ : i.quotEquiv.toEquiv (τ : i.Quot) = AlgEquiv.restrictNormalHom i.field τ :=
    Level.quotEquiv_mk i τ
  rw [hτ]
  have hval : Units.map (algebraMap i.field K).toMonoidHom
      ((i.finiteCocycle c hc h2) (σ.restrictNormal i.field,
        AlgEquiv.restrictNormalHom i.field τ)).toMul = c σ τ :=
    Level.finiteCochain_restrict i c hc σ τ
  have hext : Geometry.Building.Kottwitz.extendGeometricCocharacters F i.field K T
      ((latticeRepresentation F i.field T).ρ
        (σ.restrictNormal i.field * AlgEquiv.restrictNormalHom i.field τ) x) =
      LocalDuality.torusAction F K T (σ * Quotient.out (τ : i.Quot))
        (cocharacterLattice.towerExtension F i.field K T x) := by
    rw [Weighted.ArithmeticComparison.extend_eq_tower]
    have hout : AlgEquiv.restrictNormalHom i.field (Quotient.out (τ : i.Quot)) =
        AlgEquiv.restrictNormalHom i.field τ := by
      rw [← Level.quotEquiv_mk, ← Level.quotEquiv_mk]
      congr 1
      exact Quotient.out_eq _
    have hmul : σ.restrictNormal i.field * AlgEquiv.restrictNormalHom i.field τ =
        (σ * Quotient.out (τ : i.Quot)).restrictNormal i.field := by
      rw [← hout]
      exact (map_mul (AlgEquiv.restrictNormalHom i.field) σ _).symm
    rw [hmul]
    exact cocharacterLattice.towerExtension_galois F i.field K T hE _ _
      (fun y => ((σ * Quotient.out (τ : i.Quot)).restrictNormal_commutes i.field y).symm) x
  symm
  refine (congrArg (fun z : Kˣ => (coefficientEvaluation F K T (Additive.ofMul z ⊗ₜ[ULift.{u} ℤ]
    Geometry.Building.Kottwitz.extendGeometricCocharacters F i.field K T
      ((latticeRepresentation F i.field T).ρ
        (σ.restrictNormal i.field * AlgEquiv.restrictNormalHom i.field τ) x))).toMul) hval).trans ?_
  rw [hext]
  rfl

end Formula

section Duality

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- The identity of a torus induces the identity on first cohomology. -/
private theorem torusH1Map_id {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (y : TorusH1 F K T) : torusH1Map F K (𝟙 T) y = y := by
  apply Subtype.ext
  obtain ⟨z, _, hz⟩ := y.property
  change mapH1 (affinePointsTarget T.toGrp (CommGroupScheme.groupHom (𝟙 T))
    (CommAlgCat.of F K)) _ y.val = y.val
  rw [← hz]
  exact congrArg (Quotient.mk _) (Subtype.ext (funext fun σ => Category.comp_id (z.val σ)))

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]

/-- The value of the evaluation cup of a class with a fixed character does not depend on the
splitting field, lift or cocycle used to compute it. -/
private theorem torusValue_unique (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (κ : fixedDual (torusAction F K T)) (y : TorusH1 F K T) {v w : ℂˣ}
    (hv : HasTorusValue F K T κ y v) (hw : HasTorusValue F K T κ y w) : v = w := by
  have hp : IsDualPullback F K (𝟙 T) κ κ := by
    intro x
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  apply torusCupDescent F K T T hT hT (𝟙 T) κ κ hp y v w hv
  rw [torusH1Map_id]
  exact hw

set_option maxHeartbeats 1000000 in
open GaloisCohomology GaloisCohomology.Local ClassFieldTheory.Local ProfiniteCohomology in
/-- For a level `i` whose subgroup fixes `X_*(T)` and a fundamental cocycle `c` of the field of
`i`, there is a local class map of `T` (characterized by the evaluation cup) whose inverse sends
the class of a cocharacter `λ` to the class of the Tate–Nakayama cochain `c ∪ λ`. -/
theorem Level.exists_torusClassMap (i : Level F K) (c : i.Quot → i.Quot → Kˣ)
    (hc : IsFundamentalCocycle (invariant F K) i c)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (hY : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ m : Ylat F K T, torusAction F K T σ m = m) :
    ∃ d : TorusH1 F K T ≃* TorusClasses F K T, IsTorusClassMap F K T d ∧
      ∀ (ξ : TorsionCoinvariants (torusAction F K T)) (lam : Ylat F K T),
        Coinvariants.mk (torusAction F K T) lam = ξ.val →
        ∃ (zc : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints T.toGrp (CommAlgCat.of F K)))
          (hz : IsLocallyConstant zc.val),
          zc.val = tateNakayamaCochain i c lam ∧ d.symm (ofAdd ξ) = lcClass zc hz := by
  classical
  have hE := i.isSplitTorus_field T hT hY
  let : Fintype (i.field ≃ₐ[F] i.field) := Fintype.ofFinite _
  let A := unitsRepresentation F i.field
  let D := latticeRepresentation F i.field T
  have : Module.Free IntegralScalar.{u} D := latticeRepresentation_free F i.field T hE
  have : Module.Finite IntegralScalar.{u} D :=
    NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F i.field T hE
  let a := i.finiteCocycle c hc.1 hc.2.1
  have hα := i.isFiniteFundamentalClass c hc
  have hclass := localTateClass finiteInvariantStatement F i.field K (H2π A a) hα
  obtain ⟨-, e, he, -⟩ := finiteTensor freeTensorCup normZeroCocycle (i.field ≃ₐ[F] i.field)
    A D (H2π A a) hclass
  obtain ⟨s, hs, -⟩ := torusSplitting F i.field K T hT hE
  let f := AddEquiv.ofBijective (cocharacterLattice.towerExtension F i.field K T)
    (cocharacterLattice.towerExtension_bijective F i.field K T hE)
  obtain ⟨q, hqv, hq⟩ := exists_torsionTransport (integralAction D) (torusAction F K T)
    (AlgEquiv.restrictNormalHom i.field) (AlgEquiv.restrictNormalHom_surjective K) f
    (fun σ => cocharacterLattice.towerExtension_galois F i.field K T hE (σ.restrictNormal i.field) σ
      (fun x => (σ.restrictNormal_commutes i.field x).symm))
  let d : TorusH1 F K T ≃* TorusClasses F K T :=
    s.symm.trans (AddEquiv.toMultiplicative (e.symm.trans q))
  have hvalue : finiteInvariant F i.field K (H2π A a) =
      rationalClass (1 / (Fintype.card (i.field ≃ₐ[F] i.field) : ℚ)) := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]
    exact hα
  have hover : ∀ κ y, HasTorusValueOver F i.field K T κ y
      (torsionRestriction (torusAction F K T) κ (d y)) := by
    intro κ y
    obtain ⟨χ, hχ, heval⟩ := hq κ
    obtain ⟨⟨b, hb⟩, hcup⟩ := exponentialCup normZeroCocycle (i.field ≃ₐ[F] i.field) A D χ
    let ξ := e.symm (s.symm y).toAdd
    obtain ⟨x, hx⟩ := Coinvariants.mk_surjective (integralAction D) ξ.val
    obtain ⟨z, _, hz⟩ := (he a rfl ξ x hx).2
    refine ⟨s, hs, χ, hχ, b, hb, z, ?_, ?_⟩
    · rw [hz, show e ξ = (s.symm y).toAdd from e.apply_symm_apply _]
      exact s.apply_symm_apply y
    · change HasCupValue A D (finiteInvariant F i.field K) b z
        (torsionRestriction (torusAction F K T) κ (ofAdd (q ξ)))
      rw [← heval]
      exact hcup (finiteInvariant F i.field K) a hvalue e (he a rfl) b hb ξ z hz
  have hcm : IsTorusClassMap F K T d := by
    intro κ y v
    have hval : HasTorusValue F K T κ y (torsionRestriction (torusAction F K T) κ (d y)) :=
      ⟨i.field, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, hE, hover κ y⟩
    exact ⟨fun heq => heq ▸ hval, torusValue_unique T hT κ y hval⟩
  refine ⟨d, hcm, fun ξ lam hlam => ?_⟩
  have hq' : Coinvariants.mk (torusAction F K T) lam = (q (q.symm ξ)).val := by
    rw [q.apply_symm_apply]
    exact hlam
  have hx := hqv (q.symm ξ) lam hq'
  obtain ⟨-, z, hz0, hz⟩ := he a rfl (q.symm ξ) (f.symm lam) hx.symm
  obtain ⟨zc, hzc, hzv, hze⟩ := hs z
  refine ⟨zc, hzc, funext fun σ => ?_, ?_⟩
  · rw [hzv σ]
    have h1 : z (σ.restrictNormal i.field) =
        normZeroCochain A D a (f.symm lam) (σ.restrictNormal i.field) := congrFun hz0 _
    rw [h1]
    exact (Level.relativeExtend_normZeroCochain i c hc.1 hc.2.1 T hE (f.symm lam) σ).trans
      (congrArg (fun m => tateNakayamaCochain i c m σ) (f.apply_symm_apply lam))
  · change s (ofAdd (e (q.symm ξ))) = _
    exact (congrArg (fun w => s (ofAdd w)) hz).symm.trans hze

end Duality

end Langlands.Endoscopy.Rigid
