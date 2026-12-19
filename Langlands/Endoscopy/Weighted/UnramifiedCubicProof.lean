import Langlands.Endoscopy.Weighted.UnramifiedCubic
import Langlands.Endoscopy.LocalDuality.TorusDualityProof
import Langlands.GaloisCohomology.Local.CupSymbol

/-! # The positive class of the unramified cubic norm-one torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.MonoidalCategory TensorProduct Classical
open ValuativeRel LocalGalois.Separable ClassFieldTheory.Local
open LocalDuality StableOrbit TwistedConjugacy Representation Multiplicative
open GroupScheme.TorusPointsTensorGalois Langlands.Algebra.SeparableTensor
open GaloisCohomology.Local Tate groupCohomology

universe u

namespace Cubic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem three_torsion {G M : Type u} [Group G] [AddCommGroup M]
    (ρ : Representation ℤ G M) (g : G) (x : M)
    (hsum : x + ρ g x + ρ g (ρ g x) = 0) :
    (3 : ℕ) • Coinvariants.mk ρ x = 0 := by
  have h := congrArg (Coinvariants.mk ρ) hsum
  simp only [map_add, Coinvariants.mk_self_apply, map_zero] at h
  simpa only [show (3 : ℕ) = 2 + 1 from rfl, add_smul, two_smul, one_smul] using h

private theorem torsion_of_three {M : Type u} [AddCommGroup M] (v : M)
    (hv : (3 : ℕ) • v = 0) : v ∈ Submodule.torsion ℤ M := by
  refine ⟨⟨3, mem_nonZeroDivisors_of_ne_zero (by decide)⟩, ?_⟩
  change (3 : ℤ) • v = 0
  exact (natCast_zsmul v 3).trans hv

/-- A basis of two successive differences gives a cyclic quotient. The sum of
its coefficients modulo three yields a fixed character detecting the generator. -/
private theorem cubic_lattice {G M : Type u} [Group G] [AddCommGroup M]
    (ρ : Representation ℤ G M) (g : G) (x : M) (p q : M →+ ℤ)
    (hx : p x + q x = 1) (hg : p (ρ g x) + q (ρ g x) = 1)
    (hb : ∀ v, v = p v • x + q v • ρ g x)
    (hsum : x + ρ g x + ρ g (ρ g x) = 0)
    (hact : ∀ σ v, ρ σ v = v ∨ ρ σ v = ρ g v ∨ ρ σ v = ρ g (ρ g v)) :
    Nat.card (Multiplicative (TorsionCoinvariants ρ)) = 3 ∧
      ∃ κ : fixedDual ρ, orderOf (κ.val (ofAdd x)) = 3 ∧
        ∀ a : Multiplicative (TorsionCoinvariants ρ),
          torsionRestriction ρ κ a = κ.val (ofAdd x) → a.toAdd.val = Coinvariants.mk ρ x := by
  let f := (Int.castRingHom (ZMod 3)).toAddMonoidHom.comp (p + q)
  have hf : f x = 1 := by change ((p x + q x : ℤ) : ZMod 3) = 1; rw [hx, Int.cast_one]
  have hf' : f (ρ g x) = 1 := by
    change ((p (ρ g x) + q (ρ g x) : ℤ) : ZMod 3) = 1
    rw [hg, Int.cast_one]
  have hf'' : f (ρ g (ρ g x)) = 1 := by
    have h := congrArg f hsum
    rw [map_add, map_add, hf, hf', map_zero] at h
    exact (eq_neg_of_add_eq_zero_right h).trans (by decide)
  have hinv (v : M) : f (ρ g v) = f v := by
    conv => lhs; rw [hb v]
    conv => rhs; rw [hb v]
    simp only [map_add, map_zsmul, hf, hf', hf'']
  obtain ⟨χ, hχ⟩ : ∃ χ : Multiplicative (ZMod 3) →* ℂˣ, χ (ofAdd 1) ≠ 1 := by
    by_contra! h
    have he : (ofAdd (1 : ZMod 3)) = 1 :=
      (CommGroup.forall_apply_eq_apply_iff _ (M := ℂ)).mp (by intro ψ; rw [h ψ, map_one])
    exact one_ne_zero (α := ZMod 3) (congrArg toAdd he)
  let κ : fixedDual ρ := ⟨χ.comp f.toMultiplicative, fun σ v => by
    change χ (ofAdd (f (ρ σ v))) = χ (ofAdd (f v))
    rcases hact σ v with h|h|h <;> rw [h] <;> simp only [hinv]⟩
  let a : Multiplicative (TorsionCoinvariants ρ) :=
    ofAdd ⟨Coinvariants.mk ρ x, torsion_of_three _ (three_torsion ρ g x hsum)⟩
  let r := torsionRestriction ρ κ
  have ha : a ^ 3 = 1 := by
    apply toAdd.injective
    exact Subtype.ext (three_torsion ρ g x hsum)
  have hr : r a ≠ 1 := by change χ (ofAdd (f x)) ≠ 1; rw [hf]; exact hχ
  have ho : orderOf a = 3 := orderOf_eq_prime ha (fun h => hr (h ▸ map_one r))
  have ho' : orderOf (r a) = 3 := orderOf_eq_prime (by rw [← map_pow, ha, map_one]) hr
  have hgen (b : Multiplicative (TorsionCoinvariants ρ)) : b ∈ Subgroup.zpowers a := by
    obtain ⟨v, hv⟩ := Coinvariants.mk_surjective ρ b.toAdd.val
    refine Subgroup.mem_zpowers_iff.mpr ⟨p v + q v, toAdd.injective (Subtype.ext ?_)⟩
    change (p v + q v) • Coinvariants.mk ρ x = b.toAdd.val
    rw [← hv, add_smul]
    conv => rhs; rw [hb v, map_add, map_zsmul, map_zsmul, Coinvariants.mk_self_apply]
  refine ⟨(orderOf_eq_card_of_forall_mem_zpowers hgen).symm.trans ho, κ, ho', ?_⟩
  intro b h
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hgen b)
  change r (a ^ n) = r a at h
  rw [map_zpow] at h
  have e : a ^ n = a ^ (1 : ℤ) := by
    rw [zpow_eq_zpow_iff_modEq, ho, ← ho', ← zpow_eq_zpow_iff_modEq, zpow_one]
    exact h
  rw [zpow_one] at e
  rw [e]
  rfl

/-- Coordinates on the three embeddings in arithmetic order. -/
private theorem difference_basis {G M I : Type u} [Group G] [AddCommGroup M] [Fintype I]
    (ρ : Representation ℤ G M) (g : G) (x : M) (a b c : I)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hcard : Fintype.card I = 3)
    (j : M →+ (I → ℤ)) (hj : Function.Injective j)
    (hs : ∀ v, ∑ i, j v i = 0)
    (hrot : ∀ v, j (ρ g v) a = j v c ∧ j (ρ g v) b = j v a ∧ j (ρ g v) c = j v b)
    (hx : j x a = -1 ∧ j x b = 1 ∧ j x c = 0)
    (hact : ∀ σ v, ρ σ v = v ∨ ρ σ v = ρ g v ∨ ρ σ v = ρ g (ρ g v)) :
    x + ρ g x + ρ g (ρ g x) = 0 ∧
    Nat.card (Multiplicative (TorsionCoinvariants ρ)) = 3 ∧
      ∃ κ : fixedDual ρ, orderOf (κ.val (ofAdd x)) = 3 ∧
        ∀ t : Multiplicative (TorsionCoinvariants ρ),
          torsionRestriction ρ κ t = κ.val (ofAdd x) → t.toAdd.val = Coinvariants.mk ρ x := by
  have he : ({a,b,c} : Finset I) = Finset.univ := Finset.eq_univ_of_card _ (by
    simp [hab, hac, hbc, hcard])
  have hcoord (v : M) : j v a + (j v b + j v c) = 0 := by
    have h := hs v
    rw [← he] at h
    simpa [hab, hac, hbc] using h
  have ext (v w : M) (ha : j v a = j w a) (hc : j v c = j w c) : v = w := by
    apply hj
    funext i
    have hi : i ∈ ({a,b,c} : Finset I) := he.symm ▸ Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact ha
    · have := hcoord v
      have := hcoord w
      omega
    · exact hc
  have hsum : x + ρ g x + ρ g (ρ g x) = 0 := by
    apply ext <;> simp only [map_add, Pi.add_apply, map_zero, Pi.zero_apply,
      (hrot _).1, (hrot _).2.1, (hrot _).2.2, hx.1, hx.2.1, hx.2.2] <;> norm_num
  let p : M →+ ℤ := -((Pi.evalAddMonoidHom _ a).comp j)
  let q : M →+ ℤ := (Pi.evalAddMonoidHom _ c).comp j
  refine ⟨hsum, cubic_lattice ρ g x p q ?_ ?_ ?_ hsum hact⟩
  · change -(j x a) + j x c = 1
    rw [hx.1, hx.2.2]; norm_num
  · change -(j (ρ g x) a) + j (ρ g x) c = 1
    rw [(hrot _).1, (hrot _).2.2, hx.2.2, hx.2.1]; norm_num
  · intro v
    change v = -(j v a) • x + j v c • ρ g x
    apply ext <;> simp only [map_add, map_zsmul, Pi.add_apply, Pi.smul_apply,
      (hrot _).1, (hrot _).2.2, hx.1, hx.2.1, hx.2.2] <;> simp

section LocalField
variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "K" => SeparableClosure F
variable (E : IntermediateField F (SeparableClosure F)) [FiniteDimensional F E] [IsGalois F E]

open LocalGalois IsLocalRing in
private theorem arithmetic_lift (hu : ArithmeticUnramified F E) :
    ∃ Fr : Gal(K/F), SepClosed.absoluteResidueHom F K Fr =
      Galois.FiniteField.arithmeticFrobenius 𝓀[F] ∧
      Fr.restrictNormal E = finiteUnramifiedFrobenius F E hu := by
  obtain ⟨Fr, hFr⟩ := SepClosed.absoluteResidueHom_surjective F K
    (Galois.FiniteField.arithmeticFrobenius 𝓀[F])
  refine ⟨Fr, hFr, finiteUnramified_residueHom_injective F E hu ?_⟩
  let : NontriviallyNormedField F := localNormedField F
  let := localNormedField_ultrametric F
  let := localNormedField_complete F
  let := localResidue_finite F
  apply AlgEquiv.ext
  intro y
  let e := SepClosed.residueClosureEquiv F K
  let i := residueInclusion F K E
  apply i.injective
  change residueInclusion F K E (residueHom F E (Fr.restrictNormal E) y) =
    residueInclusion F K E (residueHom F E (finiteUnramifiedFrobenius F E hu) y)
  apply e.injective
  rw [residueHom_restrict, finiteUnramifiedFrobenius_residue, map_pow, map_pow,
    Nat.card_congr (localResidueEquiv F).toEquiv]
  have h := congrArg (fun r : Gal(AlgebraicClosure 𝓀[F]/𝓀[F]) => r (e (i y))) hFr
  change e (residueHom F K Fr (e.symm (e (i y)))) =
    Galois.FiniteField.arithmetic 𝓀[F] (AlgebraicClosure 𝓀[F]) (e (i y)) at h
  rw [e.symm_apply_apply] at h
  simpa only [Galois.FiniteField.arithmetic, FiniteField.coe_frobeniusAlgEquivOfAlgebraic,
    Fintype.card_eq_nat_card] using h

private theorem carry_invariant (hu : ArithmeticUnramified F E) [NeZero (Module.finrank F E)] :
    IsFiniteFundamentalClass F E K
      (cyclicClass F E (finiteUnramifiedCyclicCoordinate F E hu).toMonoidHom (localUniformizer F)) := by
  open GaloisCohomology in
    change invariant F K ((unitsModuleContinuousEquiv F K 2).symm
      (BrauerComparison.relativeToContinuous F E K 2 _)) = rationalClass _
  rw [GaloisCohomology.unitsModuleContinuousEquiv_symm_relativeToContinuous,
    invariant_unramified F K E hu, spectralUnramifiedInvariant_cyclicClass,
    normalizedUnitOrder_localUniformizer, Int.cast_one]

private theorem cyclic_three {G : Type u} [Group G] {n : ℕ} (hn : n = 3)
    (χ : G ≃* Multiplicative (ZMod n)) (g : G) (hg : χ g = ofAdd 1) :
    g ≠ 1 ∧ g * g ≠ 1 ∧ g * g ≠ g ∧ g * (g * g) = 1 ∧
      ∀ t, t = 1 ∨ t = g ∨ t = g * g := by
  subst n
  have hall (t : G) : t = 1 ∨ t = g ∨ t = g * g := by
    have k : ∀ y : Multiplicative (ZMod 3), y = 1 ∨ y = ofAdd 1 ∨ y = ofAdd 1 * ofAdd 1 := by
      decide
    specialize k (χ t)
    rw [← hg, ← _root_.map_mul χ, ← map_one χ] at k
    simpa only [χ.injective.eq_iff] using k
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, χ.injective ?_, hall⟩
  · have e := congrArg χ h
    rw [hg, map_one χ] at e
    exact (by decide : ofAdd (1 : ZMod 3) ≠ 1) e
  · have e := congrArg χ h
    rw [_root_.map_mul χ, hg, map_one χ] at e
    exact (by decide : ofAdd (1 : ZMod 3) * ofAdd 1 ≠ 1) e
  · have e := congrArg χ h
    rw [_root_.map_mul χ, hg] at e
    exact (by decide : ofAdd (1 : ZMod 3) * ofAdd 1 ≠ ofAdd 1) e
  · rw [_root_.map_mul χ, _root_.map_mul χ, hg, map_one χ]
    decide

private theorem positive_carry {G : Type u} [Group G] {n : ℕ} (hn : n = 3)
    (χ : G ≃* Multiplicative (ZMod n)) (g : G) (hg : χ g = ofAdd 1) (t : G) :
    cyclicCarry (χ g).toAdd (χ t).toAdd = if t = g⁻¹ then 1 else 0 := by
  subst n
  simp only [← χ.injective.eq_iff (a := t) (b := g⁻¹), map_inv, hg]
  exact (by decide : ∀ y : Multiplicative (ZMod 3),
    cyclicCarry (1 : ZMod 3) y.toAdd = if y = (ofAdd 1)⁻¹ then 1 else 0) (χ t)

private theorem generator_coordinate (hu : ArithmeticUnramified F E) (Fr : Gal(K/F))
    (hFr : Fr.restrictNormal E = finiteUnramifiedFrobenius F E hu) :
    finiteUnramifiedCyclicCoordinate F E hu (Fr.restrictNormal E) = ofAdd 1 := by
  rw [hFr, ← cyclicCoordinateGenerator_finiteUnramified F E hu]
  exact MulEquiv.apply_symm_apply _ _

private theorem generator_value [Fintype Gal(E/F)] [NeZero (Module.finrank F E)]
    (hu : ArithmeticUnramified F E) (hdeg : Module.finrank F E = 3)
    (Fr : Gal(K/F)) (hFr : Fr.restrictNormal E = finiteUnramifiedFrobenius F E hu)
    (D : Rep.{u} IntegralScalar.{u} Gal(E/F)) (x : D) :
    normZeroCochain (unitsRepresentation F E) D
      (cyclicUnitCocycle F E (finiteUnramifiedCyclicCoordinate F E hu).toMonoidHom
        (localUniformizer F)) x (Fr.restrictNormal E) =
      baseUnit F E (localUniformizer F) ⊗ₜ[IntegralScalar.{u}] x := by
  let g := Fr.restrictNormal E
  let χ := finiteUnramifiedCyclicCoordinate F E hu
  have hc := positive_carry hdeg χ g (generator_coordinate F E hu Fr hFr)
  change (∑ t : Gal(E/F), (cyclicCarry (χ g).toAdd (χ t).toAdd •
    baseUnit F E (localUniformizer F)) ⊗ₜ[IntegralScalar.{u}] D.ρ (g * t) x) = _
  rw [Finset.sum_eq_single_of_mem g⁻¹ (Finset.mem_univ _) ?_, hc]
  · simp
  intro t _ ht
  simp [hc, ht]

private theorem inertia_restrict (hu : ArithmeticUnramified F E) (i : separableInertia F) :
    i.val.restrictNormal E = 1 := by
  have he := (finiteUnramifiedMaximality F E).mpr hu
  apply AlgEquiv.ext
  intro y
  apply (algebraMap E K).injective
  rw [AlgEquiv.restrictNormal_commutes]
  exact (mem_inertiaFixedField_iff F _).mp (he y.property) i.val i.property

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [FiniteDimensional F E] in
private theorem same_action (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hE : IsSplitTorus (baseChanged F E T).toGrp)
    (σ τ : Gal(K/F)) (h : σ.restrictNormal E = τ.restrictNormal E)
    (v : cocharacterLattice (baseChanged F K T)) :
    torusAction F K T σ v = torusAction F K T τ v := by
  obtain ⟨w, rfl⟩ := (cocharacterLattice.towerExtension_bijective F E K T hE).2 v
  have he (g : Gal(K/F)) := cocharacterLattice.towerExtension_galois F E K T hE
    (g.restrictNormal E) g (fun a => (g.restrictNormal_commutes E a).symm) w
  exact (he σ).symm.trans (by rw [h]; exact he τ)

omit [FiniteDimensional F E] [IsGalois F E] in
open StarActionFiniteStage Geometry.Building.Kottwitz in
private theorem extend_uniformizer (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (v : cocharacterLattice (baseChanged F E T)) :
    GaloisPoint.relativeExtend F E K T.toGrp (coefficientEvaluation F E T
      (baseUnit F E (localUniformizer F) ⊗ₜ[ULift.{u} ℤ] v)).toMul =
    atUniformizer F T (cocharacterLattice.towerExtension F E K T v) := by
  have he : extendGeometricCocharacters F E K T v =
      cocharacterLattice.towerExtension F E K T v := by
    let j := algebraBaseMap E K
    let i := towerIsoOf (algebraBaseMap F E) j T (algebraBaseMap F K) Lie.algebraBaseMap_tower
    apply Additive.toMul.injective
    change _ = CommGroupScheme.groupHom (cocharacterLattice.baseChange j (baseChanged F E T) v) ≫
      CommGroupScheme.groupHom i.inv
    unfold i
    rw [cocharacterLattice.groupHom_towerIsoOf_inv]
    rfl
  rw [relativeExtend_coefficientEvaluation_tmul, he]
  have hb : Units.map (algebraMap E K).toMonoidHom (baseUnit F E (localUniformizer F)).toMul =
      Units.map (algebraMap F K).toMonoidHom (localUniformizer F) := by
    apply Units.ext
    exact (IsScalarTower.algebraMap_apply F E K _).symm
  exact congrArg (fun a : Kˣ => (coefficientEvaluation F K T (Additive.ofMul a ⊗ₜ[ULift.{u} ℤ]
    cocharacterLattice.towerExtension F E K T v)).toMul) hb

private theorem act_uniformizer (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (σ : Gal(K/F)) (v : cocharacterLattice (baseChanged F K T)) :
    σ • atUniformizer F T v = atUniformizer F T (torusAction F K T σ v) := by
  have he := coefficientEvaluation_galois_tmul F K T σ (baseUnit F K (localUniformizer F)) v
  have hfix : Units.map σ.toMonoidHom (baseUnit F K (localUniformizer F)).toMul =
      (baseUnit F K (localUniformizer F)).toMul := by
    apply Units.ext
    exact σ.commutes _
  exact (congrArg Additive.toMul he.symm).trans (congrArg (fun a : Kˣ =>
    (coefficientEvaluation F K T (Additive.ofMul a ⊗ₜ[ULift.{u} ℤ] torusAction F K T σ v)).toMul) hfix)

private theorem push_uniformizer {T W : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : T ⟶ W) (v : cocharacterLattice (baseChanged F K T)) :
    affinePointsTarget T.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K)
      (atUniformizer F T v) = atUniformizer F W
        (v ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f) := by
  unfold atUniformizer
  rw [coefficientEvaluation_tmul, coefficientEvaluation_tmul]
  change affinePointsTarget _ _ _ (GaloisPointComparison.baseChangeCoeffEquiv F K T.toGrp _) =
    GaloisPointComparison.baseChangeCoeffEquiv F K W.toGrp _
  rw [← GaloisPointComparison.baseChangeCoeffEquiv_map]
  congr 1

/-- The finite tensor formula gives the geometric cocycle together with the
cup value of the chosen fixed character. -/
private theorem finite_cocycle (hu : ArithmeticUnramified F E) (hdeg : Module.finrank F E = 3)
    (Fr : Gal(K/F)) (hFr : Fr.restrictNormal E = finiteUnramifiedFrobenius F E hu)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (hE : IsSplitTorus (baseChanged F E T).toGrp)
    (x : cocharacterLattice (baseChanged F K T))
    (hx : x + torusAction F K T Fr x + torusAction F K T Fr (torusAction F K T Fr x) = 0)
    (κ : fixedDual (torusAction F K T)) :
    ∃ (z : Cocycle Gal(K/F) (affinePoints T.toGrp (CommAlgCat.of F K)))
      (hz : IsLocallyConstant z.val),
      (∀ σ τ : Gal(K/F), σ.restrictNormal E = τ.restrictNormal E → z.val σ = z.val τ) ∧
      z.val Fr = atUniformizer F T x ∧
      HasTorusValue F K T κ (lcClass z hz) (κ.val (ofAdd x)) := by
  let : Fintype Gal(E/F) := Fintype.ofFinite _
  let : NeZero (Module.finrank F E) := ⟨by omega⟩
  let A := unitsRepresentation F E
  let D := latticeRepresentation F E T
  let Y := integralAction D
  let j : D →+ cocharacterLattice (baseChanged F K T) := cocharacterLattice.towerExtension F E K T
  have hj := cocharacterLattice.towerExtension_bijective F E K T hE
  have hgal (σ : Gal(K/F)) (w : D) :
      j (Y (σ.restrictNormal E) w) = torusAction F K T σ (j w) :=
    cocharacterLattice.towerExtension_galois F E K T hE (σ.restrictNormal E) σ
      (fun t => (σ.restrictNormal_commutes E t).symm) w
  obtain ⟨v, hv⟩ := hj.2 x
  let w : D := v
  have hw : j w = x := hv
  have hsum : (w : D) + Y (Fr.restrictNormal E) w + Y (Fr.restrictNormal E) (Y (Fr.restrictNormal E) w) = 0 := by
    have inj : Function.Injective j := hj.1
    apply inj
    rw [map_add, map_add, hgal, hgal, hgal, hw, map_zero, hx]
  let ξ : TorsionCoinvariants Y := ⟨Coinvariants.mk Y w,
    torsion_of_three _ (three_torsion Y (Fr.restrictNormal E) w hsum)⟩
  let χ : fixedDual Y := ⟨κ.val.comp j.toMultiplicative, fun g v => by
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective K g
    change κ.val (ofAdd (j (Y (σ.restrictNormal E) v))) = κ.val (ofAdd (j v))
    rw [hgal, κ.property]⟩
  let a := cyclicUnitCocycle F E (finiteUnramifiedCyclicCoordinate F E hu).toMonoidHom
    (localUniformizer F)
  have ha : IsFiniteFundamentalClass F E K (H2π A a) := carry_invariant F E hu
  have hv : finiteInvariant F E K (H2π A a) = rationalClass (1 / (Fintype.card Gal(E/F) : ℚ)) := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]
    exact ha
  let : Module.Free IntegralScalar.{u} D := latticeRepresentation_free F E T hE
  let : Module.Finite IntegralScalar.{u} D :=
    NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F E T hE
  obtain ⟨_, e, he, _⟩ := finiteTensor freeTensorCup normZeroCocycle Gal(E/F) A D (H2π A a)
    (localTateClass finiteInvariantStatement F E K _ ha)
  obtain ⟨c, hc, hec⟩ := (he a rfl ξ w rfl).2
  obtain ⟨s, hs, _⟩ := torusSplitting F E K T hT hE
  obtain ⟨z, hz, hval, hclass⟩ := hs c
  refine ⟨z, hz, fun σ τ h => by rw [hval, hval, h], ?_, ?_⟩
  · have hgen := (congrFun hc (Fr.restrictNormal E)).trans (generator_value F E hu hdeg Fr hFr D w)
    refine (hval Fr).trans ((congrArg (fun t : A ⊗[IntegralScalar.{u}] D =>
      GaloisPoint.relativeExtend F E K T.toGrp (coefficientEvaluation F E T t).toMul) hgen).trans ?_)
    exact (extend_uniformizer F E T w).trans (congrArg (atUniformizer F T) hw)
  · obtain ⟨⟨b, hb⟩, hcup⟩ := exponentialCup normZeroCocycle Gal(E/F) A D χ
    refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, hE, s, hs, χ, fun _ => rfl, b, hb, c, hclass, ?_⟩
    rw [← hw]
    exact hcup (finiteInvariant F E K) a hv e (he a rfl) b hb ξ c hec
private theorem cocycle_one {Γ A : Type u} [Group Γ] [Group A] [MulDistribMulAction Γ A]
    (z : Cocycle Γ A) : z.val 1 = 1 := by
  have h := z.property 1 1
  rw [one_mul, one_smul] at h
  exact mul_eq_left.mp h.symm

private theorem inverse_value (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (z : Cocycle Gal(K/F) (affinePoints T.toGrp (CommAlgCat.of F K)))
    (Fr : Gal(K/F)) (x : cocharacterLattice (baseChanged F K T))
    (hx : z.val Fr = atUniformizer F T x) :
    z.val Fr⁻¹ = atUniformizer F T (-(torusAction F K T Fr⁻¹ x)) := by
  have h := z.property Fr⁻¹ Fr
  rw [inv_mul_cancel, cocycle_one, hx, act_uniformizer] at h
  rw [eq_inv_of_mul_eq_one_left h.symm]
  unfold atUniformizer
  rw [TensorProduct.tmul_neg]
  exact congrArg Additive.toMul (map_neg (coefficientEvaluation F K T) _).symm

omit [FiniteDimensional F E] in
private theorem transporter {T W : CommGroupScheme (Spec (CommRingCat.of F))}
    (hW : IsSplitTorus (baseChanged F E W).toGrp)
    (f : T ⟶ W) (Fr : Gal(K/F))
    (hall : ∀ t : Gal(E/F), t = 1 ∨ t = Fr.restrictNormal E ∨
      t = Fr.restrictNormal E * Fr.restrictNormal E)
    (ν : cocharacterLattice (baseChanged F K W)) (x : cocharacterLattice (baseChanged F K T))
    (hx : x ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f = torusAction F K W Fr ν - ν)
    (z : Cocycle Gal(K/F) (affinePoints T.toGrp (CommAlgCat.of F K)))
    (hz : ∀ σ τ : Gal(K/F), σ.restrictNormal E = τ.restrictNormal E → z.val σ = z.val τ)
    (hFr : z.val Fr = atUniformizer F T x) (σ : Gal(K/F)) :
    affinePointsTarget T.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K) (z.val σ) =
      (atUniformizer F W ν)⁻¹ * (σ • atUniformizer F W ν) := by
  let p := affinePointsTarget T.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K)
  let b := atUniformizer F W ν
  have hp : p (z.val Fr) = b⁻¹ * (Fr • b) := by
    unfold p b
    rw [hFr, push_uniformizer, hx, act_uniformizer]
    unfold atUniformizer
    rw [TensorProduct.tmul_sub, map_sub, toMul_sub, div_eq_mul_inv, mul_comm]
  have hact (τ : Gal(K/F)) (h : σ.restrictNormal E = τ.restrictNormal E) : σ • b = τ • b := by
    unfold b
    rw [act_uniformizer, act_uniformizer, same_action F E W hW σ τ h]
  change p (z.val σ) = b⁻¹ * (σ • b)
  rcases hall (σ.restrictNormal E) with h|h|h
  · have e : σ.restrictNormal E = (1 : Gal(K/F)).restrictNormal E :=
      h.trans (map_one (AlgEquiv.restrictNormalHom E : Gal(K/F) →* Gal(E/F))).symm
    rw [hz σ 1 e, cocycle_one, map_one, hact 1 e, one_smul, inv_mul_cancel]
  · rw [hz σ Fr h, hact Fr h, hp]
  · have e : σ.restrictNormal E = (Fr * Fr).restrictNormal E :=
      h.trans (_root_.map_mul (AlgEquiv.restrictNormalHom E) Fr Fr).symm
    have he : p (Fr • z.val Fr) = Fr • p (z.val Fr) := by
      change (_ ≫ z.val Fr) ≫ (CommGroupScheme.groupHom f).hom.hom =
        _ ≫ z.val Fr ≫ (CommGroupScheme.groupHom f).hom.hom
      rw [Category.assoc]
    rw [hz σ _ e, hact _ e, z.property, _root_.map_mul p, he, hp,
      smul_mul', smul_inv', mul_smul, mul_assoc, ← mul_assoc (Fr • b), mul_inv_cancel, one_mul]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [FiniteDimensional F E] in
private theorem embedding_cycle (Fr : Gal(K/F))
    (hg : Fr.restrictNormal E ≠ 1) (hg₂ : Fr.restrictNormal E * Fr.restrictNormal E ≠ 1)
    (hg₃ : Fr.restrictNormal E * (Fr.restrictNormal E * Fr.restrictNormal E) = 1) :
    let P := embeddingPermutation F E K Fr
    let a := E.val
    a ≠ P a ∧ a ≠ P (P a) ∧ P a ≠ P (P a) ∧ P (P (P a)) = a := by
  let P := embeddingPermutation F E K Fr
  let a := E.val
  have fix (σ : Gal(K/F)) : embeddingPermutation F E K σ a = a ↔ σ.restrictNormal E = 1 := by
    constructor
    · intro h
      apply AlgEquiv.ext
      intro y
      apply (algebraMap E K).injective
      rw [AlgEquiv.restrictNormal_commutes]
      exact DFunLike.congr_fun h y
    · intro h
      apply AlgHom.ext
      intro y
      change σ (algebraMap E K y) = algebraMap E K y
      rw [← AlgEquiv.restrictNormal_commutes, h]
      rfl
  have ha : a ≠ P a := fun h => hg ((fix Fr).mp h.symm)
  refine ⟨ha, fun h => hg₂ ?_, fun h => ha (P.injective h), (fix (Fr * (Fr * Fr))).mpr ?_⟩
  · exact (_root_.map_mul (AlgEquiv.restrictNormalHom E) Fr Fr).symm.trans
      ((fix (Fr * Fr)).mp h.symm)
  · exact (_root_.map_mul (AlgEquiv.restrictNormalHom E) Fr (Fr * Fr)).trans
      ((congrArg (Fr.restrictNormal E * ·) (_root_.map_mul (AlgEquiv.restrictNormalHom E) Fr Fr)).trans hg₃)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem geometric_lattice (hdeg : Module.finrank F E = 3) (Fr : Gal(K/F))
    (hg : Fr.restrictNormal E ≠ 1) (hg₂ : Fr.restrictNormal E * Fr.restrictNormal E ≠ 1)
    (hg₃ : Fr.restrictNormal E * (Fr.restrictNormal E * Fr.restrictNormal E) = 1)
    (hall : ∀ t : Gal(E/F), t = 1 ∨ t = Fr.restrictNormal E ∨
      t = Fr.restrictNormal E * Fr.restrictNormal E)
    (hs : ∀ t : E, ((minpoly F t).map (algebraMap F K)).Splits) :
    let W := WeilGm.commGroupScheme (CommRingCat.of F) E
    let T := WeilGm.normOneCommGroupScheme (CommRingCat.of F) E
    let Y := torusAction F K T
    IsSplitTorus (baseChanged F E W).toGrp ∧ IsSplitTorus (baseChanged F E T).toGrp ∧
    ∃ (ν : cocharacterLattice (baseChanged F K W)) (x : cocharacterLattice (baseChanged F K T)),
      (∀ τ, WeilGm.separableEmbeddingCocharacterEquiv F E K hs ν τ = if τ = E.val then 1 else 0) ∧
      x ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map
        (WeilGm.normOneιHom (CommRingCat.of F) E) = torusAction F K W Fr ν - ν ∧
      x + Y Fr x + Y Fr (Y Fr x) = 0 ∧
      Nat.card (TorusClasses F K T) = 3 ∧
      ∃ κ : fixedDual Y, orderOf (κ.val (ofAdd x)) = 3 ∧
        ∀ t : TorusClasses F K T, torsionRestriction Y κ t = κ.val (ofAdd x) →
          t.toAdd.val = Coinvariants.mk Y x := by
  intro W T Y
  have hsE := Normal.splits (inferInstance : Normal F E)
  have hW : IsSplitTorus (baseChanged F E W).toGrp :=
    ⟨E →ₐ[F] E, inferInstance, ⟨WeilGm.separableEmbeddingIso F E E hsE⟩⟩
  have hT : IsSplitTorus (baseChanged F E T).toGrp :=
    ⟨{τ : E →ₐ[F] E // τ ≠ AlgHom.id F E}, inferInstance,
      ⟨WeilGm.normOneSeparableEmbeddingIso F E E hsE (AlgHom.id F E)⟩⟩
  let P := embeddingPermutation F E K Fr
  let a := E.val
  let b := P a
  let c := P b
  obtain ⟨hab, hac, hbc, he⟩ := embedding_cycle F E Fr hg hg₂ hg₃
  have hca : P.symm a = c := P.symm_apply_eq.mpr he.symm
  let l := WeilGm.separableEmbeddingCocharacterEquiv F E K hs
  let n := WeilGm.normOneSeparableEmbeddingCocharacterEquiv F E K hs
  let ν := l.symm (fun τ => if τ = a then 1 else 0)
  have hν : l ν = (fun τ => if τ = a then 1 else 0) := l.apply_symm_apply _
  let m := torusAction F K W Fr ν - ν
  have hm : l m = (fun τ => l ν (P.symm τ) - l ν τ) := by
    unfold m
    rw [AddEquiv.map_sub]
    exact congrArg (· - l ν) (WeilGm.separableEmbeddingCocharacterEquiv_galoisRepresentation F E K hs Fr ν)
  have hz : l m ∈ (WeilGm.embeddingCoordinateSum F E K).ker := by
    rw [AddMonoidHom.mem_ker, hm]
    change (∑ τ, (l ν (P.symm τ) - l ν τ)) = 0
    rw [Finset.sum_sub_distrib, P.symm.sum_comp, sub_self]
  let x := n.symm ⟨l m, hz⟩
  let j := (WeilGm.embeddingCoordinateSum F E K).ker.subtype.comp n.toAddMonoidHom
  have hx : j x = l m := congrArg Subtype.val (n.apply_symm_apply ⟨l m, hz⟩)
  refine ⟨hW, hT, ν, x, fun τ => congrFun hν τ, l.injective ?_, ?_⟩
  · exact (WeilGm.normOneSeparableEmbeddingCocharacterEquiv_val F E K hs x).symm.trans hx
  · have hj : Function.Injective j := fun _ _ h => n.injective (Subtype.ext h)
    have hr (v) : j (Y Fr v) = fun τ => j v (P.symm τ) :=
      WeilGm.normOneSeparableEmbeddingCocharacterEquiv_galoisRepresentation F E K hs Fr v
    apply difference_basis Y Fr x a b c hab hac hbc
      ((WeilGm.separableEmbedding_card F E K hs).trans hdeg) j hj (fun v => (n v).property)
    · intro v
      rw [hr]
      dsimp only
      rw [hca, show P.symm b = a from P.symm_apply_apply a,
        show P.symm c = b from P.symm_apply_apply b]
      exact ⟨rfl, rfl, rfl⟩
    · rw [hx, hm, hν]
      dsimp only
      rw [hca, show P.symm b = a from P.symm_apply_apply a,
        show P.symm c = b from P.symm_apply_apply b]
      simp [show c ≠ a from Ne.symm hac, show b ≠ a from Ne.symm hab]
    · intro σ v
      rcases hall (σ.restrictNormal E) with h|h|h
      · left
        have e : σ.restrictNormal E = (1 : Gal(K/F)).restrictNormal E :=
          h.trans (map_one (AlgEquiv.restrictNormalHom E : Gal(K/F) →* Gal(E/F))).symm
        exact (same_action F E T hT σ 1 e v).trans (LinearMap.congr_fun (map_one Y) v)
      · exact Or.inr (Or.inl (same_action F E T hT σ Fr h v))
      · have e : σ.restrictNormal E = (Fr * Fr).restrictNormal E :=
          h.trans (_root_.map_mul (AlgEquiv.restrictNormalHom E) Fr Fr).symm
        exact Or.inr (Or.inr ((same_action F E T hT σ (Fr * Fr) e v).trans
          (LinearMap.congr_fun (_root_.map_mul Y Fr Fr) v)))

end LocalField

private theorem distinguish {A : Type*} [Group A] (a : A) (ha : orderOf a = 3) :
    a ≠ a⁻¹ := by
  intro h
  have h₂ : a ^ 2 = 1 := by rw [sq, ← mul_inv_cancel a, ← h]
  have hd := orderOf_dvd_of_pow_eq_one h₂
  rw [ha] at hd
  exact (by decide : ¬ 3 ∣ 2) hd

private theorem order_three {A : Type u} [CommGroup A] (hA : Nat.card A = 3)
    (a : A) (r : A →* ℂˣ) (hr : orderOf (r a) = 3) : orderOf a = 3 := by
  apply orderOf_eq_prime
  · exact hA ▸ (pow_card_eq_one' (x := a))
  · intro h
    rw [h, map_one, orderOf_one] at hr
    contradiction

private theorem class_card (F L : Type u) [Field F] [Field L] [Algebra F L]
    [IsSepClosure F L] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (d : TorusH1 F L T ≃* TorusClasses F L T) :
    Nat.card (TorusH1 F L T) = Nat.card (TorusClasses F L T) :=
  Nat.card_congr d.toEquiv

end Cubic

open Langlands.Endoscopy.Weighted.Cubic in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Arithmetic Frobenius gives the positive coordinate difference, detected
by a fixed character with a primitive cube root as value. -/
theorem unramifiedCubic : UnramifiedCubicStatement.{u} := by
  intro F _ _ _ _ K E W T Y
  let : Module.Free (CommRingCat.of F) E := Module.Free.of_divisionRing F E
  have hu : ArithmeticUnramified F E := finiteUnramifiedFieldOfDegree_unramified F 3 (by decide)
  have hdeg : Module.finrank F E = 3 := finiteUnramifiedFieldOfDegree_finrank F 3 (by decide)
  have hT : IsTorus T.toGrp := WeilGm.normOne_isTorus_of_finite_separable F E
  obtain ⟨Fr, hres, hFr⟩ := arithmetic_lift F E hu
  obtain ⟨hg, hg₂, _, hg₃, hall⟩ := cyclic_three hdeg (finiteUnramifiedCyclicCoordinate F E hu)
    (Fr.restrictNormal E) (generator_coordinate F E hu Fr hFr)
  have hs := WeilGm.separable_minpoly_splits F E K
  obtain ⟨hW, hE, ν, x, hν, hx, hsum, hcard, κ, ho, hdet⟩ :=
    geometric_lattice F E hdeg Fr hg hg₂ hg₃ hall hs
  obtain ⟨z, hz, he, hval, hcup⟩ := finite_cocycle F E hu hdeg Fr hFr T hT hE x hsum κ
  obtain ⟨d, hd, _⟩ := (torusDuality F K T hT).1.2.2.1
  let y : TorusH1 F K T := lcClass z hz
  have hv : torsionRestriction Y κ (d y) = κ.val (ofAdd x) := (hd κ y _).mpr hcup
  have horder := order_three hcard (d y) (torsionRestriction Y κ) (hv.symm ▸ ho)
  refine ⟨hu, hdeg, hT, (class_card F K T d).trans hcard, Fr, hs, ν, x, z, hz, κ,
    hres, hν, hx, ?_, ?_, hval, inverse_value F T z Fr x hval, ho, distinguish _ ho,
    d, hd, horder, hdet _ hv, hv, ?_, ?_⟩
  · intro i
    exact (he i.val 1 ((inertia_restrict F E hu i).trans
      (map_one (AlgEquiv.restrictNormalHom E : Gal(K/F) →* Gal(E/F))).symm)).trans (cocycle_one z)
  · exact transporter F E hW (WeilGm.normOneιHom (CommRingCat.of F) E) Fr hall ν x hx z he hval
  · exact (map_inv (torsionRestriction Y κ) (d y)).trans (congrArg Inv.inv hv)
  · rw [map_inv, MonoidHom.inv_apply]
    exact congrArg Inv.inv hv

end Langlands.Endoscopy.Weighted
