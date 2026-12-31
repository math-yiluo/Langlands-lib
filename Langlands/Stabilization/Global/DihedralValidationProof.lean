import Langlands.Stabilization.Global.DihedralValidation
import Langlands.Stabilization.Global.JointTensorProof
import Langlands.Stabilization.Global.HeckeFamilyProductProof
import Langlands.Stabilization.Global.PlaceTestsProof
import Langlands.Stabilization.Global.HeckeSumProof
import Langlands.Analysis.OperatorTraceProof

/-! # Proof of the signed test criterion for split type (a) -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.Global
open HeckeSpectrum Dihedral
universe r u v w k z y

namespace Dihedral.Validation

private theorem pointwise (m : ℕ) (s : ℂ) (hs : s ^ 2 = 1) :
    4 * (m : ℝ) * s.re ≤ 2 * (m : ℝ) ^ 2 + 1 + s.re ∧
      (4 * (m : ℝ) * s.re = 2 * (m : ℝ) ^ 2 + 1 + s.re ↔ m = if s = 1 then 1 else 0) := by
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · rw [Complex.one_re, ite_eq_left rfl]
    refine ⟨by nlinarith [sq_nonneg ((m : ℝ) - 1)], ?_⟩
    constructor
    · intro h
      have he : (m : ℝ) = 1 := by nlinarith
      exact_mod_cast he
    · rintro rfl
      norm_num
  · rw [Complex.neg_re, Complex.one_re, ite_eq_right (by norm_num : -(1 : ℂ) ≠ 1)]
    have hn := Nat.cast_nonneg (α := ℝ) m
    refine ⟨by nlinarith [sq_nonneg (m : ℝ)], ?_⟩
    constructor
    · intro h
      have he : (m : ℝ) = 0 := by nlinarith [sq_nonneg (m : ℝ)]
      exact_mod_cast he
    · rintro rfl
      norm_num

private theorem sharp {J : Type*} [Fintype J] (m : J → ℕ) (s : J → ℂ)
    (hs : ∀ b, s b ^ 2 = 1) (r : J → J) (hi : Function.Involutive r)
    (hr : ∀ b, s (r b) = -s b) (x : ℂ)
    (hx : x = ∑ b, 2 * ((m b : ℂ) - m (r b)) * s b) :
    x = 4 * ∑ b, (m b : ℂ) * s b ∧
    x.re ≤ 2 * ∑ b, (m b : ℝ) ^ 2 + Fintype.card J ∧
    (x.re = 2 * ∑ b, (m b : ℝ) ^ 2 + Fintype.card J ↔
      ∀ b, m b = if s b = 1 then 1 else 0) := by
  let e : Equiv.Perm J := ⟨r, r, hi, hi⟩
  have changeVar : (∑ b, (m (r b) : ℂ) * s b) = -(∑ b, (m b : ℂ) * s b) := by
    rw [← Equiv.sum_comp e (fun b => (m (r b) : ℂ) * s b), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    change (m (r (r b)) : ℂ) * s (r b) = _
    rw [hi, hr, mul_neg]
  have hval : x = 4 * ∑ b, (m b : ℂ) * s b := by
    calc
      x = 2 * ((∑ b, (m b : ℂ) * s b) - ∑ b, (m (r b) : ℂ) * s b) := by
        rw [hx, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [changeVar]; ring
  refine ⟨hval, ?_⟩
  have hz : ∑ b, (s b).re = 0 := by
    have he := Equiv.sum_comp e (fun b => (s b).re)
    change ∑ b, (s (r b)).re = _ at he
    simp only [hr, Complex.neg_re, Finset.sum_neg_distrib] at he
    linarith
  have hx' : x.re = ∑ b, 4 * (m b : ℝ) * (s b).re := by
    rw [hval, Finset.mul_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun b _ => by simp [Complex.mul_re, Complex.mul_im, mul_assoc]
  have hb : 2 * ∑ b, (m b : ℝ) ^ 2 + Fintype.card J =
      ∑ b, (2 * (m b : ℝ) ^ 2 + 1 + (s b).re) := by
    rw [Finset.sum_add_distrib, hz, add_zero, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
  rw [hx', hb]
  have le (b : J) (_ : b ∈ Finset.univ) := (pointwise (m b) (s b) (hs b)).1
  refine ⟨Finset.sum_le_sum le, ?_⟩
  rw [Finset.sum_eq_sum_iff_of_le le]
  simp only [Finset.mem_univ, forall_const]
  exact forall_congr' fun b => (pointwise (m b) (s b) (hs b)).2

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  {S : Finset (FinitePlace F)} {f : X.Level S} (R : PacketTest.{k,z} X S f)

private def localForm (v : R.places) (j : R.label v) :
    X.D.localTests R.σ v.val →ₗ[ℂ] ℂ where
  toFun := R.localTrace v j
  map_add' := by
    intro p q
    let T := R.rep v j
    let := (R.volume v).measurable
    have h : T.act (p + q) = T.act p + T.act q := by
      ext x
      rw [add_apply, T.integrated, T.integrated, T.integrated]
      simp only [Submodule.coe_add, Pi.add_apply, add_smul]
      exact integral_add (T.integrable p x) (T.integrable q x)
    change operatorTrace (T.act (p + q)) = _
    rw [h, operatorTrace_add _ _ (T.traceClass p) (T.traceClass q)]
    rfl
  map_smul' := by
    intro c p
    let T := R.rep v j
    let := (R.volume v).measurable
    have h : T.act (c • p) = c • T.act p := by
      ext x
      rw [smul_apply, T.integrated, T.integrated, ← integral_smul]
      simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_assoc]
    change operatorTrace (T.act (c • p)) = _
    rw [h, operatorTrace_smul _ _ (T.traceClass p)]
    rfl

private theorem signedProduct (sep : R.Separates) (ord : ∀ x, X.D.θ x = x) :
    ∃ (h : R.Tests) (u : X.Level S), u.val = R.product.tensor h ∧
      ∀ v j, R.localTrace v j (h v) = R.sign v j := by
  choose g hg using sep
  let h : R.Tests := fun v => ∑ j, R.sign v j • g v j
  have twist : R.product.TwistPreserves := by
    intro x hx
    rwa [ord]
  have hl := ((jointTensor heckeFamilyProduct placeTests R.infinity).2 R.product h).2 twist
  rw [R.level, R.finite] at hl
  refine ⟨h, ⟨_, hl⟩, rfl, fun v j => ?_⟩
  have hi (i : R.label v) : localForm R v j (g v i) = if j = i then 1 else 0 := hg v i j
  change localForm R v j (∑ i, R.sign v i • g v i) = _
  simp [map_sum, hi]

variable {E : Type} {B : HeckeSystem X E} {e : E} {c : Dihedral.Class X}
  (P : Pair B e c) (T : B.Classes)

private theorem support (hf : DihedralFibreStatement.{y}) (realized : P.Realized.{y} T S) :
    P.SoleFibre T S := by
  obtain ⟨Q, he, hE, K, fld, top, ringK, sep, emb, χ, hc, h₁, h₂, hall⟩ := realized
  exact (hf P Q he hE emb χ hc h₁ h₂).2.2 T hall

private theorem test [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (D : HeckeDiscrete X) (t : ℝ) (l : D.parts id t c → Option R.Labels)
    (m : R.Labels → ℕ) (W : X.U.ClassParts X.D) (p : R.places)
    (adm : B.Admissible) (hS : X.V ⊆ S) (sep : R.Separates)
    (weight : P.Weights W T R p m) (rule : m = R.multiplicity ↔ R.SignRule D t c l) :
    P.SignedTest T R D t l m := by
  obtain ⟨h, u, hu, hh⟩ := signedProduct R sep P.ordinary
  obtain ⟨g₀, hm⟩ := B.exists_levelMatching adm hS u
  refine ⟨h, u, hu, hh, ⟨_, hm e⟩, fun g hg => ?_⟩
  obtain ⟨τ, hi, hr, -, htor, -⟩ := weight.2
  let r := R.relabel p τ
  have tor := (htor (fun b => 2 * ((m b : ℂ) - m (r b)))).mpr (fun b => rfl) h u hu g hg
  have tr (b : R.Labels) : R.productTrace b h = R.globalSign b :=
    Finset.prod_congr rfl fun v _ => hh v (b v)
  simp only [tr] at tor
  have sq (b : R.Labels) : R.globalSign b ^ 2 = 1 := by
    unfold PacketTest.globalSign
    rw [← Finset.prod_pow]
    simp [R.square]
  obtain ⟨val, le, eq⟩ := sharp m R.globalSign sq r hi hr _ tor
  exact ⟨val, le, eq.trans (funext_iff.symm.trans rule)⟩

end Dihedral.Validation

/-- The signed test detects simultaneous agreement with the stable, torus
and discrete coefficients of split type (a). -/
theorem dihedralValidation : DihedralValidationStatement.{r,u,v,w,k,z,y} := by
  intro Z F _ _ Idx A G H i hq t ht X B I
  obtain ⟨V, W, U, T, hI, hW, hT, classId, hw⟩ :=
    Z.weights Z.comparison Z.reflection Z.twist G H i hq t ht
  refine ⟨V, W, U, T, hI, hW, hT, classId, ?_⟩
  intro _ _ e c P S hS real D A₀ _ _ _ _ _ _ κ L _ _ ord spectral empty cov tc counted f R p
    hp cal trivial unit distinct occ
  have sole := Validation.support P T Z.fibre real
  have sep := (Z.separation Z.separate Z.nonzero Z.localNonzero Z.correlation Z.localProducts
    Z.interpolation R D.reductive D.central P.ordinary trivial unit).1.mpr distinct
  obtain ⟨l, copy, -, labels⟩ := Z.products Z.copy Z.individual Z.haar Z.spherical Z.pure
    D t c cov tc hS R cal sep unit occ
  obtain ⟨m, counts, presents, -, rule⟩ := Z.split G H i t ht D c S hS L ord spectral empty
    cov tc counted R l sep copy
  have weight := hw P hS sole R p sep hp m presents
  refine ⟨sole, weight.1, l, m, fun a => (labels a).2, counts, presents, weight,
    Validation.test R P T D t l m W p (H.admissible i) hS sep weight rule, rule.symm, ?_⟩
  obtain ⟨_, -, -, -, -, iff⟩ := weight.2
  exact rule.symm.trans iff

end Langlands.Stabilization.Global
