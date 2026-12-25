import Langlands.Ngo.Counting.RationalOrbitDescent
import Langlands.Ngo.Counting.ModelPointActionProof
import Langlands.AlgebraicGeometry.PointTopology.FixedCoefficientDescentProof
import Langlands.GroupScheme.IntegralModel.ValuedIntegralPointDescent

/-! # Rationality of the inverse translate and descent of the orbit test -/

noncomputable section
open CategoryTheory AlgebraicGeometry Function
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Counting
universe u v w r

private lemma orbit_reduction {H : Type u} [Group H] {G : Type v} [Group G]
    {X : Type w} [MulAction H X] {Y : Type r} [MulAction G Y]
    (i : H →* G) (ρ : G ≃* G) (j : X → Y) (σ : Y → Y) (U : Set X) (W : Set Y)
    (hj : Injective j) (hfix : ∀ p, σ p = p → p ∈ Set.range j)
    (hU : ∀ p, p ∈ U ↔ j p ∈ W)
    (he : ∀ h p, j (h • p) = i h • j p) (hc : ∀ g p, σ (g • p) = ρ g • σ p)
    (K : Subgroup H) (x : Y) (hx : σ x = x) (P : G → Prop) (hP : ∀ a, P a ↔ a⁻¹ • x ∈ W)
    (z g : G) (hz : z • x = x) (hg : z * ρ g = g) :
    ∃ y, j y = g⁻¹ • x ∧ (∀ y', j y' = g⁻¹ • x → y' = y) ∧
      (∀ h, h ∈ MulAction.stabilizer H y ↔ g * i h * g⁻¹ ∈ MulAction.stabilizer G x) ∧
      (∀ h, P (g * i h) ↔ h⁻¹ • y ∈ U) ∧
      translatedLocus i K g P = TwistedCoset.locus K y U := by
  have hσ : σ (g⁻¹ • x) = g⁻¹ • x := by
    rw [hc, hx, map_inv]
    calc
      (ρ g)⁻¹ • x = (z * ρ g)⁻¹ • x := by
        rw [mul_inv_rev, mul_smul, inv_smul_eq_iff.mpr hz.symm]
      _ = _ := by rw [hg]
  obtain ⟨y, hy⟩ := hfix _ hσ
  have htest (h) : P (g * i h) ↔ h⁻¹ • y ∈ U := by
    rw [hP, hU, he, hy, map_inv, mul_inv_rev, mul_smul]
  refine ⟨y, hy, fun _ e => hj (e.trans hy.symm), ?_, htest, ?_⟩
  · intro h
    rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← hj.eq_iff,
      he, hy, mul_smul, mul_smul]
    symm
    rw [smul_eq_iff_eq_inv_smul]
  · ext q
    exact exists_congr fun h => and_congr_right fun _ => htest h

section
variable {R A F E : Type u} [CommRing R] [CommRing A] [Field F] [Field E]
  [Algebra R A] [Algebra R F] [Algebra R E]

private lemma lift_integer (b : A →ₐ[R] E) (hb : Injective b) (σ : E →ₐ[R] E)
    (h : ∀ z, z ∈ Set.range b → σ z ∈ Set.range b) :
    ∃ s : A →ₐ[R] A, ∀ x, σ (b x) = b (s x) := by
  let e := AlgEquiv.ofInjective b hb
  let f := (σ.comp b).codRestrict b.range (fun x => h _ ⟨x, rfl⟩)
  refine ⟨e.symm.toAlgHom.comp f, fun x => ?_⟩
  exact (congrArg Subtype.val (e.apply_symm_apply (f x))).symm

private lemma image_descent [IsDomain A] [IsLocalRing A]
    (V : Over (Spec (CommRingCat.of R))) [IsSeparated V.hom]
    (a : R →ₐ[R] F) (ha : Injective a) (b : A →ₐ[R] E) (hb : Injective b)
    (j : F →ₐ[R] E) (σ : E →ₐ[R] E)
    (hs : b.comp (Algebra.ofId R A) = j.comp a)
    (hint : ∀ z, z ∈ Set.range b → σ z ∈ Set.range b)
    (hfix : ∀ z, σ z = z → z ∈ Set.range j) (hj : ∀ x, σ (j x) = j x)
    (hcap : ∀ z, j z ∈ Set.range b → z ∈ Set.range a) :
    Injective (RingPoint.changeRing (X := V) j) ∧
    (∀ p : RingPoint R V E, p.changeRing σ = p → p ∈ Set.range (RingPoint.changeRing j)) ∧
    ∀ p : RingPoint R V F, p ∈ Set.range (RingPoint.changeRing a) ↔
      p.changeRing j ∈ Set.range (RingPoint.changeRing b) := by
  refine ⟨schemeSeparatedCoefficientInjectivity_proof R F E V j j.injective, ?_, ?_⟩
  · have hj' (z) : z ∈ Set.range j ↔ ∀ _ : Unit, σ z = z := by
      constructor
      · rintro ⟨x, rfl⟩ _
        exact hj x
      exact fun h => hfix z (h ())
    exact fun p hp => ((fixedCoefficientDescent j j.injective (fun _ : Unit => σ) hj' V).1 p).mpr
      (fun _ => hp)
  obtain ⟨s, he⟩ := lift_integer b hb σ hint
  let f := Algebra.ofId R A
  have hsq (x) : b (f x) = j (a x) := DFunLike.congr_fun hs x
  have hf : Injective f := fun x y h => ha (j.injective <|
    (hsq x).symm.trans ((congrArg b h).trans (hsq y)))
  have hf' (z) : z ∈ Set.range f ↔ ∀ _ : Unit, s z = z := by
    constructor
    · rintro ⟨x, rfl⟩ _
      apply hb
      rw [← he, hsq, hj]
    intro hz
    obtain ⟨x, hx⟩ := hfix (b z) (by rw [he, hz ()])
    obtain ⟨r, rfl⟩ := hcap x ⟨z, hx.symm⟩
    exact ⟨r, hb ((hsq r).trans hx)⟩
  exact (fixedCoefficientDescent f hf (fun _ : Unit => s) hf' V).2 a b j hb j.injective hs
    (fun _ => σ) (fun _ => AlgHom.ext he) (fun _ => AlgHom.ext hj)

end

theorem rationalOrbitDescent : RationalOrbitDescentStatement.{u} := by
  intro F E _ _ _ _ _ _ τ hint hfix G N V _ α
  let _ : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E) := by
    constructor
    intro x y
    change ValuativeRel.valuation F x ≤ ValuativeRel.valuation F y ↔
      ValuativeRel.valuation E (algebraMap F E x) ≤ ValuativeRel.valuation E (algebraMap F E y)
    simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]
  let R := ↥𝒪[F]
  let A := ↥𝒪[E]
  let _ := modelPointAction N α
  let _ := extendedPointAction N α E
  let b := IsScalarTower.toAlgHom R A E
  let j := IsScalarTower.toAlgHom R F E
  let σ := τ.toAlgHom.restrictScalars R
  obtain ⟨he, hc, hP⟩ := (modelPointAction_compat N α).2 A E
  obtain ⟨hj, hd, hU⟩ := image_descent V (Algebra.ofId R F) (IsFractionRing.injective R F)
    b (IsFractionRing.injective A E) j σ
    (AlgHom.ext fun x => (IsScalarTower.algebraMap_apply R A E x).symm.trans
      (IsScalarTower.algebraMap_apply R F E x))
    (fun z => (hint z).mpr) hfix τ.commutes
    (fun z => (IntegralModel.integerRange_intersection (L := E) z).mp)
  intro x z g hz hg
  refine orbit_reduction (rationalExtend F E G) (rationalConjugate F E G τ)
    (RingPoint.changeRing j) (RingPoint.changeRing σ) (integralLocus R V F)
    (Set.range (RingPoint.changeRing b)) hj hd hU he (hc τ)
    N.integralPoints (modelSection x E) ?_ (modelOrbitTest N α A E x) (hP x) z g hz hg
  unfold modelSection RingPoint.changeRing
  rw [← Category.assoc]
  exact congrArg (· ≫ x) (Subsingleton.elim _ _)

end Langlands.Ngo.Counting
