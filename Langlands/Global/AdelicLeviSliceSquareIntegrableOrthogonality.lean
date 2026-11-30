import Langlands.Global.AdelicNestedLeviInducingProfiles
import Langlands.Global.AdelicNormalizedWeakLeviSliceTop
import Langlands.Global.AdelicTopEisensteinContinuation

/-! # Square-integrable orthogonality from a finite expansion on the Levi -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions InducedInnerProductIntegrable
open RestrictionSplitCentre (canonicalSubgroup)

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (fam : StandardParabolicFamily F G)
  (Q : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)}

local notation "M" => fam.M Q
local notation "A" => AdelicGroupPoints F G
local notation "B" => AdelicGroupPoints F M
local notation "X" => (fam.relativeSimpleRoots Q → ℝ)
local notation "low" => fam.intrinsicStandardFamily Q
local notation "j" => (fam.l Q ≫ fam.p Q)
local notation "inc" => map F M G j
local notation "KM" => K.comap (inc).toMonoidHom
local notation "Qₘ" => NormOneRationalQuotient F M
local notation "dq" => normOneRationalQuotientHaarMeasure F M

local instance leviSliceOrthogonalityIsAffineHom : IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
local instance leviSliceOrthogonalityIsAffine : IsAffine (fam.M Q).X.left := fam.affineM Q
local instance leviSliceOrthogonalityFiniteType : LocallyOfFiniteType (fam.M Q).X.hom :=
  fam.finiteTypeM Q

variable {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "rhoM" => rho.restrict j
local notation "hsM" => fam.leviSmooth Q
local notation "hcM" => adelicDifferentialCommutator_of_smooth F M hsM

/-- A function on the adelic points of the Levi is orthogonal, on the norm-one automorphic
quotient of the Levi, to every square-integrable automorphic form of the Levi, after every
left translation by a point of the positive split centre of the Levi. Both functions are
evaluated at the chosen representative of the quotient point. -/
def IsLeviNormOneOrthogonal (hKM : IsCompact ((KM : Subgroup B) : Set B)) (u : B → ℂ) : Prop :=
  ∀ ψ : B → ℂ,
    IsSquareIntegrableInducedForm KM hKM rhoM hsM hcM ((low).p (low).top) ((low).iU (low).top)
      ((low).l (low).top) ψ →
    ∀ z ∈ canonicalSubgroup F M,
      Integrable (fun q : Qₘ => ψ (q.out : normOneSubgroup F M).val *
          starRingEnd ℂ (u (z * (q.out : normOneSubgroup F M).val))) dq ∧
        ∫ q : Qₘ, ψ (q.out : normOneSubgroup F M).val *
          starRingEnd ℂ (u (z * (q.out : normOneSubgroup F M).val)) ∂dq = 0

/-- Suppose the restriction of a function to the Levi times the compact subgroup is the
parabolic half-modulus times a finite sum of continuous functions on the compact subgroup
times functions on the Levi, each orthogonal on the norm-one quotient of the Levi to the
square-integrable automorphic forms of the Levi. Then the function satisfies the
orthogonality condition for the parabolic subgroup. -/
def LeviSliceSquareIntegrableOrthogonalityStatement : Prop :=
  ∀ (hMax : IsMaximalCompactSubgroup F G K) (hMaxM : IsMaximalCompactSubgroup F M KM),
    IsIwasawaCompact ((low).p (low).bot) KM → IsClosedSubgroup rho →
  ∀ {κ : Type} [Fintype κ] (f : A → ℂ) (c : κ → K → ℂ) (u : κ → B → ℂ),
    (∀ a, Continuous (c a)) →
    (∀ (k : K) (m : B), f (inc m * k.val) =
      fam.halfModulus Q (map F M (fam.P Q) (fam.l Q) m) * ∑ a, c a k * u a m) →
    (∀ a, fam.IsLeviNormOneOrthogonal Q rho hMaxM.1 (u a)) →
    fam.IsSquareIntegrableOrthogonal K hMax.1 rho hsmooth hcalc Q f

set_option maxHeartbeats 2000000 in
theorem leviSliceSquareIntegrableOrthogonality :
    fam.LeviSliceSquareIntegrableOrthogonalityStatement Q rho hsmooth hcalc (K := K) := by
  classical
  intro hMax hMaxM hKM hrho κ _ f c u hc hf hu φ hφ x hx
  let : CompactSpace K := isCompact_iff_compactSpace.mp hMax.1
  obtain ⟨r, v, c', D, -, hv, hc', -, hslice⟩ :=
    fam.nestedLeviInducingProfiles (le_rfl : Q ≤ Q) rho hsmooth hcalc hMax hMaxM hKM hrho φ hφ
  have hvTop (t : Fin r) : IsSquareIntegrableInducedForm KM hMaxM.1 rhoM hsM hcM
      ((low).p (low).top) ((low).iU (low).top) ((low).l (low).top) (v t) := by
    have key : ∀ J : StandardIndex F M (low).i (low).ν,
        fam.intrinsicStandardIndex Q Q le_rfl = J →
        IsSquareIntegrableInducedForm KM hMaxM.1 rhoM hsM hcM
          ((low).p J) ((low).iU J) ((low).l J) (v t) := by
      rintro J rfl
      exact hv t
    exact key _ (fam.intrinsicStandardIndex_self Q)
  -- the expansion of the inducing form on the Levi times the compact subgroup
  have hφm (k : K) (m : B) : φ (inc m * k.val) =
      fam.halfModulus Q (map F M (fam.P Q) (fam.l Q) m) * ∑ t, c' t k * v t m := by
    have h := hslice (0 : X) k m
    have hb : (fam.relativeSplitCoordinatesEquiv Q).symm (0 : X) = 1 := by
      let e := (fam.relativeCorootHaar Q).choose
      apply (fam.relativeSplitCoordinatesEquiv Q).injective
      rw [(fam.relativeSplitCoordinatesEquiv Q).apply_symm_apply]
      change 0 = (e 1).toAdd
      rw [map_one]
      rfl
    have h0 : fam.relativeParabolicSplitPoint Q 1 = 1 := by simp [relativeParabolicSplitPoint]
    unfold normalizedRelativeLeviSlice at h
    rw [fam.relativeSplitAdelicPoint_zero Q, hb, h0, one_mul, one_mul] at h
    have hne : fam.halfModulus Q (map F M (fam.P Q) (fam.l Q) m) ≠ 0 := parameterPower_ne_zero _ _
    rw [← h, mul_inv_cancel_left₀ hne]
  obtain ⟨t₀, ht₀, rfl⟩ := hx
  let zM : B := map F (fam.A Q).toGrp M (fam.a Q) t₀
  have hzM : zM ∈ canonicalSubgroup F M := by
    rw [← RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup
      (fam.isCompatible Q).splitComponent]
    exact ⟨t₀, ht₀, rfl⟩
  have hxz : map F (fam.P Q) G (fam.p Q) (map F (fam.A Q).toGrp (fam.P Q) (fam.a Q ≫ fam.l Q) t₀) =
      inc zM := by
    rw [← map_comp_apply_of_hom, Category.assoc, map_comp_apply_of_hom]
  let H : ℂ := fam.halfModulus Q (map F M (fam.P Q) (fam.l Q) zM)
  have hvz (t : Fin r) (m : B) : v t (zM * m) = v t m :=
    ((low).topInducingInvariance ((low).isIwasawaCompact_index hKM (low).top) (hvTop t)).2 zM hzM m
  let dk := compactHaarProbability F G K hMax.1
  let term (t : Fin r) (a : κ) (z : K × Qₘ) : ℂ :=
    (c' t z.1 * starRingEnd ℂ (c a z.1)) *
      (v t (z.2.out : normOneSubgroup F M).val *
        starRingEnd ℂ (u a (zM * (z.2.out : normOneSubgroup F M).val)))
  have hEq : fam.squareIntegrablePairingIntegrand K Q
      (map F (fam.A Q).toGrp (fam.P Q) (fam.a Q ≫ fam.l Q) t₀) φ f =
      fun z => (H * starRingEnd ℂ H) * ∑ t, ∑ a, term t a z := by
    funext z
    have hm : (z.2.out : normOneSubgroup F M).val ∈ normOneSubgroup F M := (z.2.out).property
    have hH : fam.halfModulus Q (map F M (fam.P Q) (fam.l Q)
        (zM * (z.2.out : normOneSubgroup F M).val)) = H := by
      unfold halfModulus
      rw [map_mul, InducedInnerProductIntegrable.parameterPower_mul,
        InducedInnerProductIntegrable.parameterPower_map_of_mem_normOne _ _ hm, mul_one]
      rfl
    simp only [squareIntegrablePairingIntegrand]
    rw [hxz, ← map_mul, hφm, hf, hH]
    simp only [hvz, term, map_mul, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  have hTerm (t : Fin r) (a : κ) : Integrable (term t a) (dk.prod dq) ∧
      ∫ z, term t a z ∂(dk.prod dq) = 0 := by
    obtain ⟨hI, h0⟩ := hu a (v t) (hvTop t) zM hzM
    have hck : Integrable (fun k : K => c' t k * starRingEnd ℂ (c a k)) dk :=
      ((hc' t).mul (Complex.continuous_conj.comp (hc a))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    refine ⟨hck.mul_prod hI, ?_⟩
    have hprod : ∫ z : K × Qₘ, term t a z ∂(dk.prod dq) =
        (∫ k : K, c' t k * starRingEnd ℂ (c a k) ∂dk) *
          ∫ q : Qₘ, v t (q.out : normOneSubgroup F M).val *
            starRingEnd ℂ (u a (zM * (q.out : normOneSubgroup F M).val)) ∂dq :=
      integral_prod_mul (L := ℂ) (fun k : K => c' t k * starRingEnd ℂ (c a k))
        (fun q : Qₘ => v t (q.out : normOneSubgroup F M).val *
          starRingEnd ℂ (u a (zM * (q.out : normOneSubgroup F M).val)))
    rw [hprod, h0, mul_zero]
  have hSum : Integrable (fun z => ∑ t, ∑ a, term t a z) (dk.prod dq) :=
    integrable_finsetSum _ fun t _ => integrable_finsetSum _ fun a _ => (hTerm t a).1
  have hInt : (∫ z, (H * starRingEnd ℂ H) * ∑ t, ∑ a, term t a z ∂(dk.prod dq)) = 0 := by
    rw [integral_const_mul, integral_finsetSum _ fun t _ =>
      integrable_finsetSum _ fun a _ => (hTerm t a).1]
    simp_rw [integral_finsetSum _ fun a _ => (hTerm _ a).1, (hTerm _ _).2]
    simp
  exact ⟨(hSum.const_mul _).congr (Filter.Eventually.of_forall fun z => (congrFun hEq z).symm),
    (integral_congr_ae (Filter.Eventually.of_forall fun z => congrFun hEq z)).trans hInt⟩

end Langlands.Global.StandardParabolicFamily
