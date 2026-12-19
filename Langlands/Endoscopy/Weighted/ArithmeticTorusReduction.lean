import Langlands.Endoscopy.Weighted.ArithmeticTorusRepresentative
import Langlands.Endoscopy.LocalDuality.TorusDualityProof
import Langlands.ClassFieldTheory.Local.FiniteUnramifiedDegree
import Mathlib.FieldTheory.Galois.GaloisClosure

/-! # Reduction of the arithmetic torus class to norm-zero cocycles -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ArithmeticComparison

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.MonoidalCategory
open ValuativeRel LocalGalois.Separable Geometry.Building Geometry.Building.Kottwitz
open LocalDuality StableOrbit TwistedConjugacy Representation Multiplicative
open ClassFieldTheory.Local GaloisCohomology.Local groupCohomology

universe u
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-- Test a finite torsion class after extension by all fixed dual points. -/
private theorem compare_classes {G H M N : Type u} [Group G] [Group H]
    [AddCommGroup M] [AddCommGroup N] [Module.Finite ℤ N]
    (ρ : Representation ℤ G M) (τ : Representation ℤ H N)
    (r : H → G) (hr : Function.Surjective r) (f : M →+ N)
    (hf : ∀ (h : H) (x : M), f (ρ (r h) x) = τ h (f x))
    (ξ : TorsionCoinvariants ρ) (x : M) (hx : Coinvariants.mk ρ x = ξ.val)
    (y : Multiplicative (TorsionCoinvariants τ))
    (hval : ∀ (κ : fixedDual τ) (χ : fixedDual ρ),
      (∀ v, χ.val (ofAdd v) = κ.val (ofAdd (f v))) →
      torsionRestriction τ κ y = torsionRestriction ρ χ (ofAdd ξ)) :
    Coinvariants.mk τ (f x) = y.toAdd.val := by
  let p : Coinvariants ρ →ₗ[ℤ] Coinvariants τ := Coinvariants.lift ρ
    (Coinvariants.mk τ ∘ₗ f.toIntLinearMap) (by
      intro g
      obtain ⟨h, rfl⟩ := hr g
      apply LinearMap.ext
      intro v
      change Coinvariants.mk τ (f (ρ (r h) v)) = Coinvariants.mk τ (f v)
      rw [hf, Coinvariants.mk_self_apply])
  let xiFull : TorsionCoinvariants τ := ⟨p ξ.val, by
    obtain ⟨n, hn⟩ := ξ.property
    refine ⟨n, ?_⟩
    change (n : ℤ) • p ξ.val = 0
    rw [← map_smul, show (n : ℤ) • ξ.val = 0 from hn, map_zero]⟩
  obtain ⟨ht, _, e, he⟩ := componentDuality τ
  have : Finite (Multiplicative (TorsionCoinvariants τ)) := ht
  have heq : y = ofAdd xiFull := by
    let A := Multiplicative (TorsionCoinvariants τ)
    have : NeZero ((Monoid.exponent A : ℕ) : ℂ) :=
      ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
    apply (CommGroup.forall_apply_eq_apply_iff A (M := ℂ)).mp
    intro ψ
    obtain ⟨c, rfl⟩ := e.surjective ψ
    have hs : Function.Surjective (component τ) := QuotientGroup.mk'_surjective _
    obtain ⟨κ, rfl⟩ := hs c
    rw [he]
    let χ : fixedDual ρ := ⟨κ.val.comp f.toMultiplicative, by
      intro g v
      obtain ⟨h, rfl⟩ := hr g
      change κ.val (ofAdd (f (ρ (r h) v))) = κ.val (ofAdd (f v))
      rw [hf, κ.property]⟩
    refine (hval κ χ (fun _ => rfl)).trans ?_
    change onCoinvariants ρ χ (ofAdd ξ.val) = onCoinvariants τ κ (ofAdd (p ξ.val))
    rw [← hx]
    rfl
  rw [heq]
  change Coinvariants.mk τ (f x) = p ξ.val
  rw [← hx]
  rfl

section Splitting

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
local notation "Ω" => SeparableClosure F
local notation "P" => affinePoints T.toGrp (CommAlgCat.of F Ω)

private theorem splitting (hT : IsTorus T.toGrp) :
    ∃ E : IntermediateField F Ω, FiniteDimensional F E ∧ IsGalois F E ∧
      IsSplitTorus (baseChanged F E T).toGrp ∧ 1 < Module.finrank F E := by
  obtain ⟨M, hMfin, hMgal, hM⟩ := exists_finiteGaloisSplittingField_inside Ω T.toGrp hT
  obtain ⟨W, hWfin, hWgal, _, hW⟩ := exists_finiteUnramified_finrank F 2 (by decide)
  let E := M ⊔ W
  let i := IntermediateField.inclusion (show M ≤ E from le_sup_left)
  let : Algebra M E := i.toRingHom.toAlgebra
  let : IsScalarTower F M E := IsScalarTower.of_algebraMap_eq' i.comp_algebraMap.symm
  refine ⟨E, inferInstance, inferInstance, hM.baseChange_fieldTower F M E T.toGrp, ?_⟩
  have hle := IntermediateField.finrank_le_of_le_right (show W ≤ E from le_sup_right)
  exact lt_of_lt_of_le (by rw [hW]; decide) hle

/-- Passing back from a cohomologous representative multiplies the
trivializing point by the same change of cochain. -/
private theorem transfer (hT : IsTorus T.toGrp) (Fr : Gal(Ω/F))
    (z c : TwistedConjugacy.Cocycle Gal(Ω/F) P)
    (hz : IsLocallyConstant z.val) (hc : IsLocallyConstant c.val)
    (he : lcClass z hz = lcClass c hc) (b : P)
    (hb : ∀ i : separableInertia F, c.val i.val = b * (i.val • b)⁻¹)
    (t : torusKPoints F F T) (y : geometricCocharacters F Ω T)
    (ht : HasUnramifiedValue F T hT Fr c b t y) :
    ∃ b' : P, (∀ i : separableInertia F, z.val i.val = b' * (i.val • b')⁻¹) ∧
      HasUnramifiedValue F T hT Fr z b' t y := by
  have he' : Quotient.mk (cohomologySetoid _ _) z = Quotient.mk _ c := congrArg Subtype.val he
  obtain ⟨a, ha⟩ := Quotient.exact he'
  refine ⟨a * b, ?_, ?_, ht.2⟩
  · intro i
    have hi : a⁻¹ * z.val i.val * (i.val • a) = b * (i.val • b)⁻¹ :=
      (ha i.val).symm.trans (hb i)
    rw [smul_mul', mul_inv_rev, ← mul_assoc, mul_assoc a b, ← hi]
    group
  · rw [ht.1, ha Fr, smul_mul']
    group

/-- Realize a given locally constant class by the finite norm-zero cocycle,
retaining the value of its cocharacter in full coinvariants. -/
private theorem finite_lift (hT : IsTorus T.toGrp)
    (E : IntermediateField F Ω) [FiniteDimensional F E] [IsGalois F E] [Fintype Gal(E/F)]
    (hE : IsSplitTorus (baseChanged F E T).toGrp)
    (z : TwistedConjugacy.Cocycle Gal(Ω/F) P) (hz : IsLocallyConstant z.val) :
    ∃ a : cocycles₂ (unitsRepresentation F E), IsFiniteFundamentalClass F E Ω (H2π _ a) ∧
    ∃ x : cocharacterLattice (baseChanged F E T), (∑ g : Gal(E/F), torusAction F E T g x) = 0 ∧
    ∃ (c : TwistedConjugacy.Cocycle Gal(Ω/F) P) (hc : IsLocallyConstant c.val),
      (∀ σ : Gal(Ω/F), c.val σ = GaloisPoint.relativeExtend F E Ω T.toGrp
        (coefficientEvaluation F E T (Tate.normZeroCochain (unitsRepresentation F E)
          (latticeRepresentation F E T) a x (σ.restrictNormal E))).toMul) ∧
      lcClass z hz = lcClass c hc ∧
      ∀ d, IsTorusClassMap F Ω T d → Coinvariants.mk (torusAction F Ω T)
        (cocharacterLattice.towerExtension F E Ω T x) = (d (lcClass z hz)).toAdd.val := by
  let A := unitsRepresentation F E
  let D := latticeRepresentation F E T
  have : Module.Free Tate.IntegralScalar.{u} D := latticeRepresentation_free F E T hE
  have : Module.Finite Tate.IntegralScalar.{u} D :=
    NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F E T hE
  obtain ⟨α, hα, _⟩ := (finiteInvariantStatement F E Ω).2.2.1
  have hclass := localTateClass finiteInvariantStatement F E Ω α hα
  obtain ⟨_, e, he, _⟩ := finiteTensor Tate.freeTensorCup Tate.normZeroCocycle Gal(E/F) A D α hclass
  obtain ⟨s, hs, _⟩ := torusSplitting F E Ω T hT hE
  obtain ⟨a, ha⟩ : ∃ a : cocycles₂ A, H2π A a = α :=
    H2_induction_on (A := A) (C := fun v => ∃ a, H2π A a = v) α fun b => ⟨b, rfl⟩
  have hfund : IsFiniteFundamentalClass F E Ω (H2π A a) := ha.symm ▸ hα
  let ξ := e.symm (s.symm (lcClass z hz)).toAdd
  obtain ⟨x, hx⟩ := Coinvariants.mk_surjective (integralAction D) ξ.val
  obtain ⟨hn, w, hw, hew⟩ := he a ha ξ x hx
  obtain ⟨c, hc, hcw, hcs⟩ := hs w
  have hsz : s (ofAdd (H1π _ w)) = lcClass z hz := by
    rw [hew, show e ξ = (s.symm (lcClass z hz)).toAdd from e.apply_symm_apply _]
    exact s.apply_symm_apply _
  refine ⟨a, hfund, x, hn, c, hc, ?_, hsz.symm.trans hcs, ?_⟩
  · intro σ
    rw [hcw, ← hw]
    rfl
  intro d hd
  have hΩ : IsSplitTorus (baseChanged F Ω T).toGrp := hE.baseChange_fieldTower F E Ω T.toGrp
  have := hΩ.finite_cocharacterLattice
  refine compare_classes (integralAction D) (torusAction F Ω T) (AlgEquiv.restrictNormalHom E)
    (AlgEquiv.restrictNormalHom_surjective Ω) (cocharacterLattice.towerExtension F E Ω T)
    (fun σ => cocharacterLattice.towerExtension_galois F E Ω T hE (σ.restrictNormal E) σ
      (fun v => (σ.restrictNormal_commutes E v).symm)) ξ x hx (d (lcClass z hz)) ?_
  intro κ χ hχ
  obtain ⟨⟨b, hb⟩, hcup⟩ := exponentialCup Tate.normZeroCocycle Gal(E/F) A D χ
  have hvalue : finiteInvariant F E Ω (H2π A a) =
      rationalClass (1 / (Fintype.card Gal(E/F) : ℚ)) := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]
    exact hfund
  apply (hd κ (lcClass z hz) _).mpr
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hE, s, hs, χ, hχ, b, hb, w, hsz,
    hcup (finiteInvariant F E Ω) a hvalue e (he a ha) b hb ξ w hew⟩

end Splitting

/-- It suffices to compute one unramified representative of the explicit
norm-zero cocycle over a finite Galois splitting field of degree at least two. -/
theorem reduce (h : ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (Fr : Gal(SeparableClosure F/F)),
    LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
      Galois.FiniteField.arithmeticFrobenius 𝓀[F] →
    ∀ (E : IntermediateField F (SeparableClosure F)) [FiniteDimensional F E]
      [IsGalois F E] [Fintype Gal(E/F)], IsSplitTorus (baseChanged F E T).toGrp →
    1 < Module.finrank F E → ∀ (a : cocycles₂ (unitsRepresentation F E)),
    IsFiniteFundamentalClass F E (SeparableClosure F) (H2π _ a) →
    ∀ (x : cocharacterLattice (baseChanged F E T)), (∑ g : Gal(E/F), torusAction F E T g x) = 0 →
    ∀ (z : TwistedConjugacy.Cocycle Gal(SeparableClosure F/F)
      (affinePoints T.toGrp (CommAlgCat.of F (SeparableClosure F)))),
    (∀ σ : Gal(SeparableClosure F/F), z.val σ = GaloisPoint.relativeExtend F E (SeparableClosure F)
      T.toGrp (coefficientEvaluation F E T (Tate.normZeroCochain (unitsRepresentation F E)
        (latticeRepresentation F E T) a x (σ.restrictNormal E))).toMul) →
    ∃ b, (∀ i : separableInertia F, z.val i.val = b * (i.val • b)⁻¹) ∧
    ∃ t y, HasUnramifiedValue F T hT Fr z b t y ∧
      Coinvariants.mk (torusAction F (SeparableClosure F) T) y =
      Coinvariants.mk (torusAction F (SeparableClosure F) T)
        (cocharacterLattice.towerExtension F E (SeparableClosure F) T x)) :
    ArithmeticTorusClassStatement.{u} := by
  intro F _ _ _ _ T hT Fr hFr
  obtain ⟨E, hfin, hgal, hE, hn⟩ := splitting F T hT
  let : Fintype Gal(E/F) := Fintype.ofFinite _
  have hex : ∀ (z : TwistedConjugacy.Cocycle Gal(SeparableClosure F/F)
      (affinePoints T.toGrp (CommAlgCat.of F (SeparableClosure F)))) (hz : IsLocallyConstant z.val),
      ∃ b, (∀ i : separableInertia F, z.val i.val = b * (i.val • b)⁻¹) ∧
      ∃ t y, HasUnramifiedValue F T hT Fr z b t y ∧
      ∀ d, IsTorusClassMap F (SeparableClosure F) T d →
        Coinvariants.mk (torusAction F (SeparableClosure F) T) y = (d (lcClass z hz)).toAdd.val := by
    intro z hz
    obtain ⟨a, ha, x, hx, c, hc, hcw, he, hd⟩ := finite_lift F T hT E hE z hz
    obtain ⟨b, hb, t, y, ht, hy⟩ := h F T hT Fr hFr E hE hn a ha x hx c hcw
    obtain ⟨b', hb', ht'⟩ := transfer F T hT Fr z c hz hc he b hb t y ht
    exact ⟨b', hb', t, y, ht', fun d hmap => hy.trans (hd d hmap)⟩
  constructor
  · intro z hz
    obtain ⟨b, hb, _⟩ := hex z hz
    exact ⟨b, hb⟩
  intro z hz b hb
  obtain ⟨b₀, hb₀, t, y, ht, hy⟩ := hex z hz
  obtain ⟨hex', heq⟩ := change_trivialization F T hT Fr z b₀ b hb₀ hb t y ht
  exact ⟨hex', fun a x ha d hd => (heq a x ha).trans (hy d hd)⟩

end Langlands.Endoscopy.Weighted.ArithmeticComparison
