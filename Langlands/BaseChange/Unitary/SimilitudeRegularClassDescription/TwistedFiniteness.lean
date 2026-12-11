import Langlands.BaseChange.Unitary.SimilitudeRegularClassDescription.TwistedClasses
import Langlands.BaseChange.Unitary.SimilitudeRegularClassDescription.CyclicFactors
import Langlands.BaseChange.Unitary.SimilitudeRegularClassDescription.OrdinaryFiniteness

/-! # Finitely many twisted classes among the norms of a regular element

Twisted class parameters `(a, b, c)` of the norms of a regular semisimple `γ` live in the
commutative centralizer `T` of the base-changed matrix and in the units of the cyclic algebra
`L`. Two parameters have cyclic norms `N(b) = N(b')` in `T` and `N(c) = N(c')` in `L`, so the
quotients `b'/b` and `c'/c` have cyclic norm one; these fall into finitely many classes
modulo coboundaries. After normalizing `b` and `c` by coboundaries, the remaining freedom in
`a` is a unit of `T` fixed by the generator and the adjoint, and parameters whose such units
differ by a square of a fixed unit are equivalent. -/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura Langlands.Shimura.KottwitzLocal Langlands.TraceFormula
open scoped BigOperators Matrix

namespace Langlands.BaseChange.Unitary

universe u v r

section TwistedParameterCodes

/-- Compare two elements of a commutative group through a known equality. -/
theorem eq_of_eq_of_mul_inv {G : Type*} [CommGroup G] {x y p q : G} (h : p = q)
    (hd : x * y⁻¹ = p * q⁻¹) : x = y := by
  rw [h, mul_inv_cancel] at hd
  exact mul_inv_eq_one.mp hd

variable {T L : Type*} [CommGroup T] [CommGroup L] (θ ι : MulAut T) (g : MulAut L)
  (lam : L →* T) (d : ℕ)

/-- Abstract twisted parameters `(a, b, c)` with `ι(a) = a`, `ι(b) a b = λ(c) θ(a)` and fixed
cyclic norms of `b` and `c` admit a finite code: parameters with equal codes are related by
`a' = λ(s) ι(t) a t`, `b' = t⁻¹ b θ(t)` and `c' = c s / g(s)`. -/
theorem exists_twistedParameterCode
    (hθι : ∀ x, θ (ι x) = ι (θ x)) (hιι : ∀ x, ι (ι x) = x)
    (hθl : ∀ s, θ (lam s) = lam (g s)) (hιl : ∀ s, ι (lam s) = lam s)
    (hT : PowerClassFinite d T) (hL : PowerClassFinite d L) (h2 : PowerClassFinite 2 T)
    {Y : Type*} (a b : Y → T) (c : Y → L)
    (ha : ∀ y, ι (a y) = a y) (hb : ∀ y, ι (b y) * a y * b y = lam (c y) * θ (a y))
    (hNb : ∀ y y', cyclicNormHom θ d (b y) = cyclicNormHom θ d (b y'))
    (hNc : ∀ y y', cyclicNormHom g d (c y) = cyclicNormHom g d (c y')) :
    ∃ (k : ℕ) (code : Y → Fin k), ∀ y y', code y = code y' →
      ∃ (s : L) (t : T), a y' = lam s * ι t * a y * t ∧ b y' = t⁻¹ * b y * θ t ∧
        c y' = c y * s / g s := by
  classical
  by_cases hY : Nonempty Y
  swap
  · exact ⟨0, fun y => (hY ⟨y⟩).elim, fun y => (hY ⟨y⟩).elim⟩
  obtain ⟨y₀⟩ := hY
  let rB (y : Y) : {r : T // cyclicNormHom θ d r = 1} := ⟨b y * (b y₀)⁻¹, by
    rw [map_mul, map_inv, hNb y y₀, mul_inv_cancel]⟩
  let rC (y : Y) : {r : L // cyclicNormHom g d r = 1} := ⟨c y * (c y₀)⁻¹, by
    rw [map_mul, map_inv, hNc y y₀, mul_inv_cancel]⟩
  obtain ⟨codeB, hcodeB⟩ := exists_cyclicCode θ d
  obtain ⟨codeC, hcodeC⟩ := exists_cyclicCode g d
  let code₁ (y : Y) := (codeB (rB y), codeC (rC y))
  let rep : _ → Y := fun q => if h : ∃ y, code₁ y = q then h.choose else y₀
  have hstar (y : Y) : code₁ (rep (code₁ y)) = code₁ y := by
    have h : ∃ y', code₁ y' = code₁ y := ⟨y, rfl⟩
    have hr : rep (code₁ y) = h.choose := dite_eq_left h
    rw [hr]
    exact h.choose_spec
  let star (y : Y) : Y := rep (code₁ y)
  have hB (y : Y) : ∃ u : T, b (star y) = b y * (θ u * u⁻¹) := by
    obtain ⟨u, hu⟩ := hcodeB (rB y) (rB (star y)) (congrArg Prod.fst (hstar y)).symm
    refine ⟨u, ?_⟩
    change b (star y) * (b y₀)⁻¹ = b y * (b y₀)⁻¹ * (θ u * u⁻¹) at hu
    rw [mul_right_comm (b y), mul_left_inj] at hu
    exact hu
  have hC (y : Y) : ∃ u : L, c (star y) = c y * (g u * u⁻¹) := by
    obtain ⟨u, hu⟩ := hcodeC (rC y) (rC (star y)) (congrArg Prod.snd (hstar y)).symm
    refine ⟨u, ?_⟩
    change c (star y) * (c y₀)⁻¹ = c y * (c y₀)⁻¹ * (g u * u⁻¹) at hu
    rw [mul_right_comm (c y), mul_left_inj] at hu
    exact hu
  choose ub hub using hB
  choose uc huc using hC
  let w (y : Y) : T := (lam (uc y))⁻¹ * ι (ub y) * ub y * a y * (a (star y))⁻¹
  let σ : Bool → MulAut T := fun j => cond j θ ι
  let Z := fixedFamily σ
  have hwι (y : Y) : ι (w y) = w y := by
    simp only [w, map_mul, map_inv, hιl, hιι, ha]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  have hwθ (y : Y) : θ (w y) = w y := by
    have e1 : θ (a y) = (lam (c y))⁻¹ * (ι (b y) * a y * b y) := by
      rw [hb y, inv_mul_cancel_left]
    have e2 : θ (a (star y)) =
        (lam (c (star y)))⁻¹ * (ι (b (star y)) * a (star y) * b (star y)) := by
      rw [hb (star y), inv_mul_cancel_left]
    simp only [w, map_mul, map_inv, hθl, hθι]
    rw [e1, e2, hub y, huc y]
    simp only [map_mul, map_inv]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  have wmem (y : Y) : w y ∈ Z := (mem_fixedFamily σ _).mpr fun j => by
    cases j
    · exact hwι y
    · exact hwθ y
  have := hT.1
  have := hT.2
  have := hL.1
  have := hL.2
  have := finite_fixedFamily_sqClasses h2 σ
  let code (y : Y) := (code₁ y,
    ((⟨w y, wmem y⟩ : Z) : Z ⧸ (powMonoidHom 2 : Z →* Z).range))
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin
    ((((T ⧸ (powMonoidHom d : T →* T).range) × {ζ : T // ζ ^ d = 1}) ×
      ((L ⧸ (powMonoidHom d : L →* L).range) × {ζ : L // ζ ^ d = 1})) ×
        (Z ⧸ (powMonoidHom 2 : Z →* Z).range))
  refine ⟨k, fun y => e (code y), fun y y' hyy' => ?_⟩
  have hcode : code y = code y' := e.injective hyy'
  have hs : star y = star y' := congrArg rep (congrArg Prod.fst hcode)
  obtain ⟨v, hv⟩ := QuotientGroup.eq.mp (congrArg Prod.snd hcode)
  have hvT : v.val ^ 2 = (w y)⁻¹ * w y' := congrArg Subtype.val hv
  have hvι : ι v.val = v.val := (mem_fixedFamily σ _).mp v.property false
  have hvθ : θ v.val = v.val := (mem_fixedFamily σ _).mp v.property true
  refine ⟨uc y' * (uc y)⁻¹, ub y * v.val * (ub y')⁻¹, ?_, ?_, ?_⟩
  · have key : w y' = w y * v.val ^ 2 := by rw [hvT, mul_inv_cancel_left]
    simp only [w] at key
    rw [← hs] at key
    refine eq_of_eq_of_mul_inv key ?_
    simp only [map_mul, map_inv, hvι]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_pow]
    abel
  · have key : b y' * (θ (ub y') * (ub y')⁻¹) = b y * (θ (ub y) * (ub y)⁻¹) := by
      rw [← hub y', ← hub y, hs]
    refine eq_of_eq_of_mul_inv key ?_
    simp only [map_mul, map_inv, hvθ]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · have key : c y' * (g (uc y') * (uc y')⁻¹) = c y * (g (uc y) * (uc y)⁻¹) := by
      rw [← huc y', ← huc y, hs]
    refine eq_of_eq_of_mul_inv key ?_
    simp only [map_mul, map_inv]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_div]
    abel

end TwistedParameterCodes

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (D : UnramifiedSimilitudeDatum F n)

namespace UnramifiedSimilitudeDatum

omit [NeZero n] in
/-- The cyclic degree is positive. -/
theorem degree_ne_zero : D.degree ≠ 0 := by
  let := D.cyclic.1
  obtain ⟨i⟩ := D.extension.nonempty
  let : Nontrivial D.extension.L := Pi.nontrivial_at i
  rw [← D.cyclic.2.1]
  exact Module.finrank_pos.ne'

omit [NeZero n] in
/-- The generator acts on scalar units through the cyclic algebra. -/
theorem ambientAction_scalarUnits (s : D.extension.Lˣ) :
    D.ambientAction (AlgebraInvolution.scalarUnits s) =
      AlgebraInvolution.scalarUnits (Units.mapEquiv D.generator.toRingEquiv.toMulEquiv s) := by
  apply Units.ext
  funext k i j
  have h1 := D.ambientAction_pow_apply 1 (AlgebraInvolution.scalarUnits s) k i j
  rw [pow_one, pow_one] at h1
  rw [h1]
  change D.coefficientAction (fun w => D.upper.scalarMatrix s.val w i j) k =
    D.upper.scalarMatrix (D.generator s.val) k i j
  simp only [SimilitudeModel.scalarMatrix_apply]
  by_cases hij : i = j
  · simp only [ite_eq_left hij]
    exact congrFun (D.coefficientAction_scalar s.val) k
  · simp only [ite_eq_right hij]
    exact congrFun (map_zero D.coefficientAction) k

omit [NeZero n] in
/-- The cyclic norm on the units of the cyclic algebra is the embedded determinant norm. -/
theorem cyclicNormHom_scalar (s : D.extension.Lˣ) :
    cyclicNormHom (Units.mapEquiv D.generator.toRingEquiv.toMulEquiv) D.degree s =
      Units.map (algebraMap F D.extension.L).toMonoidHom (D.scalarNorm s) := by
  let σ : MulAut D.extension.Lˣ := Units.mapEquiv D.generator.toRingEquiv.toMulEquiv
  have hp (i : ℕ) (x : D.extension.Lˣ) : ((σ ^ i) x).val = (D.generator ^ i) x.val := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', pow_succ', MulAut.mul_apply, AlgEquiv.mul_apply]
      change D.generator (((σ ^ i) x).val) = _
      rw [ih]
  apply Units.ext
  rw [cyclicNormHom_apply, Units.coe_prod]
  exact (Finset.prod_congr rfl fun i _ => hp i s).trans
    (D.cyclic.prod_powers_eq_algebraMap_norm _)

/-- The generator preserves the centralizer of a base-changed matrix. -/
theorem ambientAction_mem_unitCentralizer (γ : D.base.G) (x : D.upper.H) :
    D.ambientAction x ∈ D.upper.unitary.unitCentralizer (D.upper.matrixUnit (D.baseChange γ)) ↔
      x ∈ D.upper.unitary.unitCentralizer (D.upper.matrixUnit (D.baseChange γ)) := by
  simp only [UnramifiedUnitaryDatum.mem_unitCentralizer_iff]
  conv_lhs => rw [← D.ambientAction_baseChange γ]
  constructor
  · intro h
    simpa only [MulEquiv.symm_apply_apply] using h.map D.ambientAction.symm
  · intro h
    exact h.map D.ambientAction

/-- The norms of a regular semisimple similitude fall into finitely many twisted conjugacy
classes. -/
theorem nonempty_twistedRepresentatives {γ : D.base.G} (hγ : D.base.IsRegularSemisimple γ) :
    Nonempty (ConjugacyRepresentatives D.action.toMonoidHom
      {δ : D.upper.G | D.IsNormOf γ δ}) := by
  classical
  have hγL := D.regular_baseChange hγ
  let := D.upper.unitary.unitCentralizerCommGroup hγL
  let T := D.upper.unitary.unitCentralizer (D.upper.matrixUnit (D.baseChange γ))
  let θ : MulAut T := restrictAut D.ambientAction T (D.ambientAction_mem_unitCentralizer γ)
  let ι : MulAut T := D.upper.centralizerAdjoint hγL
  let g : MulAut D.extension.Lˣ := Units.mapEquiv D.generator.toRingEquiv.toMulEquiv
  let lam : D.extension.Lˣ →* T := (AlgebraInvolution.scalarUnits :
      D.extension.Lˣ →* D.upper.H).codRestrict T fun s =>
    (UnramifiedUnitaryDatum.mem_unitCentralizer_iff _).mpr
      (AlgebraInvolution.scalarUnits_commute s _)
  have hd := D.degree_ne_zero
  let := D.cyclic.1
  let := D.cyclic.2.2.1
  have hL : PowerClassFinite D.degree D.extension.Lˣ :=
    PowerClassFinite.finiteAlgebra hd F D.extension.L
  let Y : Set D.upper.G := {δ : D.upper.G | D.IsNormOf γ δ}
  have param : ∀ δ : Y, ∃ (a b : D.upper.H) (c : D.extension.Lˣ),
      D.IsTwistedClassParameter γ a b c ∧ D.PresentsTwistedClass δ.val a b c :=
    fun δ => D.exists_twistedClassParameter hγ δ.property
  choose a b c hp hpres using param
  have memT {x : D.upper.H} (hx : D.upper.InRegularAlgebra (D.baseChange γ) x.val) : x ∈ T :=
    (UnramifiedUnitaryDatum.mem_unitCentralizer_iff _).mpr
      (D.upper.commute_of_inRegularAlgebra hγL hx)
  let aT (δ : Y) : T := ⟨a δ, memT (hp δ).1.1⟩
  let bT (δ : Y) : T := ⟨b δ, memT (hp δ).2.1⟩
  have hnorm (δ : Y) : (cyclicNormHom θ D.degree (bT δ)).val =
      D.upper.matrixUnit (D.baseChange γ) := by
    rw [cyclicNormHom_apply, ← orderedNorm_eq_prod]
    have := orderedNorm_hom T.subtype θ D.ambientAction (fun _ => rfl) D.degree (bT δ)
    exact this.trans (hp δ).2.2.1
  obtain ⟨k, code, hcode⟩ := exists_twistedParameterCode θ ι g lam D.degree
    (fun x => Subtype.ext (D.ambientAction_adjoint x.val))
    (fun x => Subtype.ext (AlgebraInvolution.units_units _ _))
    (fun s => Subtype.ext (D.ambientAction_scalarUnits s))
    (fun s => Subtype.ext (Units.ext (D.upper.adjoint.apply_algebraMap s.val)))
    (D.upper.unitary.powerClassFinite_unitCentralizer hγL hd) hL
    (D.upper.unitary.powerClassFinite_unitCentralizer hγL two_ne_zero)
    aT bT c (fun δ => Subtype.ext (hp δ).1.2.1) (fun δ => Subtype.ext (hp δ).2.2.2.1)
    (fun δ δ' => Subtype.ext ((hnorm δ).trans (hnorm δ').symm))
    (fun δ δ' => by
      rw [D.cyclicNormHom_scalar, D.cyclicNormHom_scalar, (hp δ).2.2.2.2,
        (hp δ').2.2.2.2])
  refine nonempty_representatives_of_codes code fun δ δ' hδδ' => ?_
  obtain ⟨s, t, hta, htb, htc⟩ := hcode δ δ' hδδ'
  refine (D.isTwistedConjugate_iff_isEquivalentTwistedParameter hγ (hp δ) (hp δ')
    (hpres δ) (hpres δ')).mpr ⟨s, t.val, ?_, congrArg Subtype.val hta,
      congrArg Subtype.val htb, htc⟩
  exact (D.upper.inRegularAlgebra_iff hγL _).mpr
    ((UnramifiedUnitaryDatum.mem_unitCentralizer_iff _).mp t.property).units_val

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
