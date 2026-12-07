import Langlands.Shimura.Unitary.HarrisClozelRegularRealNorm
import Langlands.BaseChange.RegularCyclicBasis
import Langlands.TraceFormula.TwistedOrbitHomeomorph
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Matrix.Normed

/-! # Closed twisted orbits with regular norm in the complex matrix group -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.ClozelRealPlace

open _root_.Topology Filter
open Langlands.TraceFormula Langlands.BaseChange Langlands.QuotientIntegration
open Langlands.Shimura.AlgebraInvolution

variable {n : ℕ}

section Topology

private local instance : SecondCountableTopology (MatrixAlgebra n) :=
  inferInstanceAs (SecondCountableTopology (Unit → Fin n → Fin n → ℂ))

private local instance : SecondCountableTopology (MatrixAlgebra n)ᵐᵒᵖ :=
  MulOpposite.opHomeomorph.symm.secondCountableTopology

private local instance : SecondCountableTopology (ComplexGroup n) :=
  Units.isEmbedding_embedProduct.secondCountableTopology

private local instance : LocallyCompactSpace (MatrixAlgebra n) :=
  inferInstanceAs (LocallyCompactSpace (Unit → Fin n → Fin n → ℂ))

/-- The matrix of a unit depends continuously on the unit. -/
theorem continuous_matrixOf :
    Continuous (matrixOf : ComplexGroup n → Matrix (Fin n) (Fin n) ℂ) :=
  (continuous_apply ()).comp Units.continuous_val

/-- The units with a prescribed characteristic polynomial form a closed set. -/
theorem isClosed_setOf_charpoly_eq (p : Polynomial ℂ) :
    IsClosed {m : ComplexGroup n | (matrixOf m).charpoly = p} := by
  have h : {m : ComplexGroup n | (matrixOf m).charpoly = p} =
      ⋂ t : ℂ, {m | (Matrix.scalar (Fin n) t - matrixOf m).det = p.eval t} := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, ← Matrix.eval_charpoly]
    exact ⟨fun h t => by rw [h], fun h => Polynomial.funext h⟩
  rw [h]
  exact isClosed_iInter fun t =>
    isClosed_eq (continuous_const.sub continuous_matrixOf).matrix_det continuous_const

/-- Conjugation does not change the characteristic polynomial. -/
theorem charpoly_matrixOf_conj (y a : ComplexGroup n) :
    (matrixOf (y⁻¹ * a * y)).charpoly = (matrixOf a).charpoly := by
  change ((y⁻¹ : ComplexGroup n).val () * a.val () * y.val ()).charpoly = (a.val ()).charpoly
  have hy : y.val () * (y⁻¹ : ComplexGroup n).val () = 1 := congrFun y.mul_inv ()
  rw [mul_assoc, Matrix.charpoly_mul_comm, mul_assoc, hy, mul_one]

/-- Two units with the same separable characteristic polynomial are conjugate. -/
theorem exists_conj_eq_of_charpoly_eq {a b : ComplexGroup n} (ha : IsRegular a)
    (hab : (matrixOf b).charpoly = (matrixOf a).charpoly) :
    ∃ y : ComplexGroup n, y⁻¹ * a * y = b := by
  have hb : (matrixOf b).charpoly.Separable := by rw [hab]; exact ha
  obtain ⟨v, hv⟩ := regularCyclicBasis ℂ n (matrixOf a) ha
  obtain ⟨w, hw⟩ := regularCyclicBasis ℂ n (matrixOf b) hb
  have hc := cyclicBasis_conjugator hv hw hab.symm
  let P : (Matrix (Fin n) (Fin n) ℂ)ˣ := hv.unit * hw.unit⁻¹
  refine ⟨⟨fun _ => P.val, fun _ => (P⁻¹).val, funext fun _ => P.mul_inv,
    funext fun _ => P.inv_mul⟩, ?_⟩
  apply Units.ext
  funext i
  change (P⁻¹).val * a.val () * P.val = b.val ()
  have hc' : a.val () * P.val = P.val * b.val () := hc
  rw [mul_assoc, hc', ← mul_assoc, P.inv_mul, one_mul]

/-- The conjugacy class of a regular unit is the set of units with its characteristic
polynomial. -/
theorem conjugacyClass_eq_setOf_charpoly (a : ComplexGroup n) (ha : IsRegular a) :
    TwistedOrbit (ContinuousMulEquiv.refl (ComplexGroup n)) a =
      {m | (matrixOf m).charpoly = (matrixOf a).charpoly} := by
  ext m
  constructor
  · rintro ⟨y, rfl⟩
    exact charpoly_matrixOf_conj y a
  · intro hm
    obtain ⟨y, hy⟩ := exists_conj_eq_of_charpoly_eq ha hm
    exact ⟨y, hy⟩

/-- The conjugacy class of a regular unit is closed. -/
theorem isClosed_conjugacyClass (a : ComplexGroup n) (ha : IsRegular a) :
    IsClosed (TwistedOrbit (ContinuousMulEquiv.refl (ComplexGroup n)) a) := by
  rw [conjugacyClass_eq_setOf_charpoly a ha]
  exact isClosed_setOf_charpoly_eq _

/-- **Local sections of the conjugation map.** Near a regular unit `a`, every unit with the
characteristic polynomial of `a` is conjugate to `a` by a unit in any prescribed neighbourhood
of `1`. -/
theorem exists_nhds_conj_mem (a : ComplexGroup n) (ha : IsRegular a)
    {U : Set (ComplexGroup n)} (hU : U ∈ 𝓝 1) :
    ∃ V ∈ 𝓝 a, ∀ m ∈ V, (matrixOf m).charpoly = (matrixOf a).charpoly →
      ∃ y ∈ U, y⁻¹ * a * y = m := by
  let θ₀ := ContinuousMulEquiv.refl (ComplexGroup n)
  let e := twistedOrbitHomeomorph θ₀ a (isClosed_conjugacyClass a ha).isLocallyClosed
  have hS : IsOpen (leftQuotientMap (twistedCentralizer θ₀ a) '' interior U) :=
    (leftQuotient_isOpenQuotientMap _).isOpenMap _ isOpen_interior
  obtain ⟨V, hV, hVS⟩ := isOpen_induced_iff.mp (e.isOpenMap _ hS)
  refine ⟨V, hV.mem_nhds ?_, fun m hm hp => ?_⟩
  · have h1 : (⟨a, 1, by simp [θ₀]⟩ : TwistedOrbit θ₀ a) ∈
        e '' (leftQuotientMap (twistedCentralizer θ₀ a) '' interior U) :=
      ⟨leftQuotientMap _ 1, ⟨1, mem_interior_iff_mem_nhds.mpr hU, rfl⟩,
        Subtype.ext (by simp [e, θ₀])⟩
    rw [← hVS] at h1
    exact h1
  · have hmO : m ∈ TwistedOrbit θ₀ a := by
      rw [conjugacyClass_eq_setOf_charpoly a ha]
      exact hp
    have hm' : (⟨m, hmO⟩ : TwistedOrbit θ₀ a) ∈
        e '' (leftQuotientMap (twistedCentralizer θ₀ a) '' interior U) := by
      rw [← hVS]
      exact hm
    obtain ⟨q, ⟨y, hy, rfl⟩, hq⟩ := hm'
    refine ⟨y, interior_subset hy, ?_⟩
    have := congrArg Subtype.val hq
    simpa [e, θ₀] using this

end Topology

section SquareRoot

open scoped Matrix.Norms.Elementwise

/-- Multiplication of the complex matrix algebra as a continuous real bilinear map. -/
private def mulCLM : MatrixAlgebra n →L[ℝ] MatrixAlgebra n →L[ℝ] MatrixAlgebra n :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap :
        (MatrixAlgebra n →ₗ[ℝ] MatrixAlgebra n) ≃ₗ[ℝ]
          (MatrixAlgebra n →L[ℝ] MatrixAlgebra n)).toLinearMap ∘ₗ
      LinearMap.mul ℝ (MatrixAlgebra n))

private theorem mulCLM_apply (x y : MatrixAlgebra n) : mulCLM x y = x * y := rfl

/-- The squaring map has derivative `2` at `1`. -/
private theorem hasStrictFDerivAt_sq :
    HasStrictFDerivAt (fun x : MatrixAlgebra n => x * x)
      ((ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero) :
          MatrixAlgebra n ≃L[ℝ] MatrixAlgebra n) : MatrixAlgebra n →L[ℝ] MatrixAlgebra n) 1 := by
  have h := (mulCLM (n := n)).hasStrictFDerivAt_of_bilinear
    (hasStrictFDerivAt_id (1 : MatrixAlgebra n)) (hasStrictFDerivAt_id (1 : MatrixAlgebra n))
  refine h.congr_fderiv ?_
  ext1 y
  change (1 : MatrixAlgebra n) * y + y * 1 = (Units.mk0 (2 : ℝ) two_ne_zero : ℝˣ) • y
  rw [Units.smul_def, Units.val_mk0, two_smul, one_mul, mul_one]

/-- **Square roots near `1`.** Let `ρ` be a continuous map of the complex matrix algebra with
`ρ 1 = 1` and `ρ (x * x) = ρ x * ρ x`. Every point near `1` fixed by `ρ` is the square of a
point fixed by `ρ`. -/
private theorem exists_fixed_sqrt_nhds (ρ : MatrixAlgebra n → MatrixAlgebra n)
    (hρ : Continuous ρ) (hρ1 : ρ 1 = 1) (hρsq : ∀ x, ρ (x * x) = ρ x * ρ x) :
    ∃ V ∈ 𝓝 (1 : MatrixAlgebra n), ∀ u ∈ V, ρ u = u → ∃ x, x * x = u ∧ ρ x = x := by
  have hf := hasStrictFDerivAt_sq (n := n)
  let Φ := hf.toOpenPartialHomeomorph (fun x : MatrixAlgebra n => x * x)
  have h1s : (1 : MatrixAlgebra n) ∈ Φ.source := hf.mem_toOpenPartialHomeomorph_source
  have h1t : (1 : MatrixAlgebra n) ∈ Φ.target := by
    have := hf.image_mem_toOpenPartialHomeomorph_target
    rwa [mul_one] at this
  have hsymm1 : Φ.symm 1 = 1 := by
    have := Φ.left_inv h1s
    change Φ.symm (1 * 1) = 1 at this
    rwa [mul_one] at this
  have hV : IsOpen (Φ.target ∩ Φ.symm ⁻¹' (Φ.source ∩ ρ ⁻¹' Φ.source)) :=
    Φ.continuousOn_symm.isOpen_inter_preimage Φ.open_target
      (Φ.open_source.inter (Φ.open_source.preimage hρ))
  refine ⟨_, hV.mem_nhds ⟨h1t, ?_, ?_⟩, fun u hu hρu => ?_⟩
  · rw [hsymm1]
    exact h1s
  · change ρ (Φ.symm 1) ∈ Φ.source
    rw [hsymm1, hρ1]
    exact h1s
  obtain ⟨hut, hxs, hρxs⟩ := hu
  have hxx : Φ.symm u * Φ.symm u = u := Φ.right_inv hut
  refine ⟨Φ.symm u, hxx, Φ.injOn hρxs hxs ?_⟩
  change ρ (Φ.symm u) * ρ (Φ.symm u) = Φ.symm u * Φ.symm u
  rw [← hρsq, hxx, hρu]

end SquareRoot

section Closed

variable (τ : AlgebraInvolution ℝ (MatrixAlgebra n))

/-- Two elements commuting with a regular unit commute with each other. -/
private theorem commute_of_commute_regular {a : ComplexGroup n} (ha : IsRegular a)
    {x y : MatrixAlgebra n} (hx : Commute x a.val) (hy : Commute y a.val) : Commute x y := by
  obtain ⟨_, _, _, hrange⟩ := regularMatrixCentralizerAlgebra ℂ n (matrixOf a) ha
  have hx' : Commute (x ()) (matrixOf a) := congrFun hx.eq ()
  have hy' : Commute (y ()) (matrixOf a) := congrFun hy.eq ()
  obtain ⟨p, hp⟩ := (hrange (x ())).2 hx'
  obtain ⟨q, hq⟩ := (hrange (y ())).2 hy'
  show x * y = y * x
  funext i
  cases i
  change x () * y () = y () * x ()
  rw [← hp, ← hq]
  exact ((Commute.all p q).map (charpolyRootEvaluation (matrixOf a))).eq

/-- The real involution is continuous. -/
theorem continuous_algebraInvolution : Continuous fun x : MatrixAlgebra n => τ x :=
  τ.linear.continuous_of_finiteDimensional

/-- The automorphism `y ↦ τ(y)⁻¹` of the complex matrix group is continuous. -/
theorem continuous_inverseUnits :
    Continuous (τ.inverseUnits : ComplexGroup n → ComplexGroup n) :=
  Units.continuous_iff.2 ⟨(continuous_algebraInvolution τ).comp Units.continuous_coe_inv,
    (continuous_algebraInvolution τ).comp Units.continuous_val⟩

/-- A unit `t` is fixed by `x ↦ g τ(x) g⁻¹` exactly when `τ(t) = g⁻¹ t g`. -/
private theorem twistLinear_eq_iff (g t : ComplexGroup n) :
    τ.twistLinear g t.val = t.val ↔ τ.units t = g⁻¹ * t * g := by
  constructor
  · intro h
    have h' : g * τ.units t * g⁻¹ = t := Units.ext h
    calc τ.units t = g⁻¹ * (g * τ.units t * g⁻¹) * g := by group
      _ = g⁻¹ * t * g := by rw [h']
  · intro h
    have h' : g * τ.units t * g⁻¹ = t := by rw [h]; group
    exact congrArg Units.val h'

/-- Units with the norm of `g` are the translates `t * g` by units fixed by `x ↦ g τ(x) g⁻¹`. -/
private theorem twistLinear_eq_of_twistedNorm_eq (g z : ComplexGroup n)
    (hz : τ.twistedNorm z = τ.twistedNorm g) :
    τ.twistLinear g (z * g⁻¹).val = (z * g⁻¹).val :=
  (twistedNorm_mul_left_eq_iff τ g (z * g⁻¹)).mp (by rwa [inv_mul_cancel_right])

/-- The twisted orbit `{y⁻¹ g τ(y)⁻¹ : y ∈ GL_n(ℂ)}` of a unit `g` of the complex matrix
algebra under the automorphism `y ↦ τ(y)⁻¹` defined by a real algebra involution `τ`. -/
def complexTwistedOrbit (g : ComplexGroup n) : Set (ComplexGroup n) :=
  Set.range fun y : ComplexGroup n => twistedConj τ.inverseUnits y g

/-- **Closed twisted orbits.** Let `τ` be a real algebra involution of the complex matrix
algebra. If the twisted norm `g τ(g)⁻¹` of a unit `g` has a separable characteristic polynomial,
then the twisted orbit `{y⁻¹ g τ(y)⁻¹}` of `g` under `y ↦ τ(y)⁻¹` is closed. -/
theorem isClosed_twistedOrbit_of_isRegular (g : ComplexGroup n)
    (hr : IsRegular (τ.twistedNorm g)) : IsClosed (complexTwistedOrbit τ g) := by
  unfold complexTwistedOrbit
  set h := τ.twistedNorm g with hh
  set O := Set.range fun y : ComplexGroup n => twistedConj τ.inverseUnits y g with hO
  have hθc := continuous_inverseUnits τ
  have hNc : Continuous (τ.twistedNorm : ComplexGroup n → ComplexGroup n) :=
    continuous_id.mul hθc
  have htc (b : ComplexGroup n) : Continuous fun y => twistedConj τ.inverseUnits b y :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hOinv (b : ComplexGroup n) {z : ComplexGroup n} (hz : z ∈ O) :
      twistedConj τ.inverseUnits b z ∈ O := by
    obtain ⟨y, rfl⟩ := hz
    exact ⟨y * b, (twistedConj_mul _ y b g).symm⟩
  have hNO {z : ComplexGroup n} (hz : z ∈ O) :
      (matrixOf (τ.twistedNorm z)).charpoly = (matrixOf h).charpoly := by
    obtain ⟨y, rfl⟩ := hz
    rw [twistedNorm_twistedConj]
    exact charpoly_matrixOf_conj y h
  have hfix (t : ComplexGroup n) (ht : τ.twistLinear g t.val = t.val) : Commute t.val h.val :=
    commute_twistedNorm_of_twistLinear_eq τ g t.val ht
  -- Points of the closure of the orbit inside the norm fibre of `h` lie on the orbit.
  have hW : ∀ z ∈ closure (O ∩ {w | τ.twistedNorm w = h}), z ∈ O := by
    intro z hz
    have hNz : τ.twistedNorm z = h :=
      (isClosed_eq hNc continuous_const).closure_subset (closure_mono Set.inter_subset_right hz)
    obtain ⟨U, hU, hroot⟩ := exists_fixed_sqrt_nhds (τ.twistLinear g)
      (τ.twistLinear g).continuous_of_finiteDimensional
      (by simp [twistLinear_apply])
      (fun x => by
        simp only [twistLinear_apply, apply_mul]
        have h1 : ((g⁻¹ : ComplexGroup n) : MatrixAlgebra n) * g = 1 := g.inv_mul
        calc (g : MatrixAlgebra n) * (τ x * τ x) * ↑g⁻¹ =
            g * τ x * (↑g⁻¹ * g) * τ x * ↑g⁻¹ := by rw [h1]; noncomm_ring
          _ = _ := by noncomm_ring)
    have hU' : Units.val ⁻¹' U ∈ 𝓝 (1 : ComplexGroup n) :=
      Units.continuous_val.continuousAt.preimage_mem_nhds (by rwa [Units.val_one])
    have hzU : {w : ComplexGroup n | z * w⁻¹ ∈ Units.val ⁻¹' U} ∈ 𝓝 z :=
      (continuous_const.mul continuous_inv).continuousAt.preimage_mem_nhds
        (by change Units.val ⁻¹' U ∈ 𝓝 (z * z⁻¹); rwa [mul_inv_cancel])
    obtain ⟨w, hwU, hwO, hNw⟩ := mem_closure_iff_nhds.mp hz _ hzU
    have hNw' : τ.twistedNorm w = h := hNw
    have ha := twistLinear_eq_of_twistedNorm_eq τ g z hNz
    have hb := twistLinear_eq_of_twistedNorm_eq τ g w hNw'
    have hab : Commute (z * g⁻¹) (w * g⁻¹) :=
      Commute.units_of_val (commute_of_commute_regular hr (hfix _ ha) (hfix _ hb))
    have hu : τ.twistLinear g (z * w⁻¹).val = (z * w⁻¹).val := by
      rw [twistLinear_eq_iff] at ha hb ⊢
      calc τ.units (z * w⁻¹) = τ.units ((z * g⁻¹) * (w * g⁻¹)⁻¹) := by congr 1; group
        _ = (τ.units (w * g⁻¹))⁻¹ * τ.units (z * g⁻¹) := by rw [units_mul, units_inv]
        _ = (g⁻¹ * (w * g⁻¹) * g)⁻¹ * (g⁻¹ * (z * g⁻¹) * g) := by rw [ha, hb]
        _ = g⁻¹ * ((w * g⁻¹)⁻¹ * (z * g⁻¹)) * g := by group
        _ = g⁻¹ * ((z * g⁻¹) * (w * g⁻¹)⁻¹) * g := by rw [hab.inv_right.eq]
        _ = g⁻¹ * (z * w⁻¹) * g := by group
    obtain ⟨x, hxx, hρx⟩ := hroot _ hwU hu
    have hx : IsUnit x := ((Commute.refl x).isUnit_mul_iff.mp (hxx ▸ (z * w⁻¹).isUnit)).1
    set t := hx.unit with ht
    have htt : t * t = z * w⁻¹ := Units.ext hxx
    have htfix : τ.twistLinear g t.val = t.val := hρx
    have hbt : Commute (w * g⁻¹) t :=
      Commute.units_of_val (commute_of_commute_regular hr (hfix _ hb) (hfix _ htfix))
    have htu := (twistLinear_eq_iff τ g t).mp htfix
    have hz' : twistedConj τ.inverseUnits t⁻¹ w = z := by
      change t⁻¹⁻¹ * w * τ.units (t⁻¹)⁻¹ = z
      rw [inv_inv, htu]
      calc t * w * (g⁻¹ * t * g) = t * ((w * g⁻¹) * t) * g := by group
        _ = t * (t * (w * g⁻¹)) * g := by rw [hbt.eq]
        _ = (t * t) * w := by group
        _ = z := by rw [htt]; group
    rw [← hz']
    exact hOinv _ hwO
  -- Points of the closure of the orbit with norm `h` lie on the orbit.
  have hstep : ∀ z ∈ closure O, τ.twistedNorm z = h → z ∈ O := by
    intro z hz hNz
    apply hW
    rw [mem_closure_iff_nhds]
    intro V hV
    let F : ComplexGroup n × ComplexGroup n → ComplexGroup n :=
      fun p => twistedConj τ.inverseUnits p.1⁻¹ p.2
    have hFc : Continuous F :=
      (continuous_fst.inv.inv.mul continuous_snd).mul (hθc.comp continuous_fst.inv)
    have hF1 : F (1, z) = z := by simp [F]
    have hFV : F ⁻¹' V ∈ 𝓝 ((1 : ComplexGroup n), z) :=
      hFc.continuousAt.preimage_mem_nhds (by rwa [hF1])
    obtain ⟨U, hU, V', hV', hUV⟩ := mem_nhds_prod_iff.mp hFV
    obtain ⟨Vh, hVh, hsec⟩ := exists_nhds_conj_mem h hr hU
    have hV'' : V' ∩ τ.twistedNorm ⁻¹' Vh ∈ 𝓝 z :=
      Filter.inter_mem hV' (hNc.continuousAt.preimage_mem_nhds (by rwa [hNz]))
    obtain ⟨o, ⟨hoV', hoVh⟩, hoO⟩ := mem_closure_iff_nhds.mp hz _ hV''
    obtain ⟨y, hyU, hy⟩ := hsec _ hoVh (hNO hoO)
    refine ⟨F (y, o), hUV ⟨hyU, hoV'⟩, hOinv _ hoO, ?_⟩
    change τ.twistedNorm (twistedConj τ.inverseUnits y⁻¹ o) = h
    rw [twistedNorm_twistedConj, ← hy]
    group
  refine isClosed_of_closure_subset fun z hz => ?_
  have hp : τ.twistedNorm z ∈ {m : ComplexGroup n | (matrixOf m).charpoly = (matrixOf h).charpoly} :=
    (isClosed_setOf_charpoly_eq _).closure_subset (map_mem_closure hNc hz fun w hw => hNO hw)
  obtain ⟨c, hc⟩ := exists_conj_eq_of_charpoly_eq hr hp
  have hz' : twistedConj τ.inverseUnits c⁻¹ z ∈ O := by
    refine hstep _ (map_mem_closure (htc c⁻¹) hz fun w hw => hOinv c⁻¹ hw) ?_
    rw [twistedNorm_twistedConj, ← hc]
    group
  have := hOinv c hz'
  rwa [twistedConj_mul, inv_mul_cancel, twistedConj_one] at this

end Closed

end Langlands.Shimura.ClozelRealPlace
