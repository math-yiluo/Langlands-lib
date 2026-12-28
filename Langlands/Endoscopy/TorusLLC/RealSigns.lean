import Langlands.Endoscopy.TorusLLC.RealCocycles
import Langlands.Endoscopy.TorusLLC.SplitCharacters
import Langlands.GroupScheme.Torus.RealTorusNormRepresentatives

/-! # Norms and signs of a real torus -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Cover LocalDuality Multiplicative
open Weil.Archimedean.RealWeil
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

local notation "Ω" => AlgebraicClosure ℝ
local notation "σ" => MW.realWeilProjection j
local instance : TopologicalSpace Ω := moduleTopology ℝ Ω

variable (T : CommGroupScheme (Spec (CommRingCat.of ℝ)))

local notation "U" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap ℝ Ω)) T
local notation "X" => characterLattice U
local notation "Y" => cocharacterLattice U
local notation "P" => TorusPoints Ω U
local notation "sX" => characterLattice.galoisRepresentation ℝ Ω T σ
local notation "sY" => torusAction ℝ Ω T σ

/-- Change from split to original coefficients for the complex points. -/
def realGeometricEquiv : P ≃* Lie.AffinePoints T.toGrp Ω :=
  Lie.affineBaseChangeEquiv ℝ Ω T.toGrp Ω

/-- Complex conjugation in split coordinates. -/
def realConj : P →* P :=
  (realGeometricEquiv T).symm.toMonoidHom.comp
    ((GaloisPoint.conjugate ℝ Ω T.toGrp σ).comp (realGeometricEquiv T).toMonoidHom)

/-- The norm as a geometric point. -/
def realNorm : P →* P := MonoidHom.id P * realConj T

theorem realNorm_apply (x : P) : realNorm T x = x * realConj T x := rfl

/-- Evaluation of geometric cocharacters at minus one. -/
def realSign : Multiplicative Y →* P where
  toFun m := cocharacterPoint U m.toAdd (-1)
  map_mul' m n := cocharacterPoint_add U m.toAdd n.toAdd (-1)
  map_one' := by
    have h := cocharacterPoint_add U 0 0 (-1)
    rw [add_zero] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem realSign_sq (m : Multiplicative Y) : realSign T m ^ 2 = 1 := by
  change cocharacterPoint U m.toAdd (-1) ^ 2 = 1
  rw [← map_pow, neg_one_sq, map_one]

/-- Evaluation of a geometric character, as a homomorphism on points. -/
def realEval (χ : X) : P →* Ωˣ :=
  (gmUnits Ω).toMonoidHom.comp (pointsHom χ).toMonoidHom

theorem realEval_cocharacter (χ : X) (ν : Y) (u : Ωˣ) :
    realEval T χ (cocharacterPoint U ν u) = u ^ latticePairing U χ ν := by
  have h := Lie.characterValue_cocharacter χ ν (CommAlgCat.of Ω Ω) ((gmUnits Ω).symm u)
  change realEval T χ (cocharacterPoint U ν u) =
    gmUnits Ω ((gmUnits Ω).symm u) ^ latticePairing U χ ν at h
  rwa [MulEquiv.apply_symm_apply] at h

theorem realGeometricEquiv_conj (x : P) :
    realGeometricEquiv T (realConj T x) =
      GaloisPoint.conjugate ℝ Ω T.toGrp σ (realGeometricEquiv T x) :=
  (realGeometricEquiv T).apply_symm_apply _

private theorem realConj_eq (x : P) :
    realConj T x = EquivariantCharacterValueDescent.inverseConjugate ℝ Ω T σ x := by
  apply (realGeometricEquiv T).injective
  rw [realGeometricEquiv_conj]
  have h := EquivariantCharacterValueDescent.affineBaseChangeEquiv_inverseConjugate ℝ Ω T σ x
  rw [show (σ).symm = σ from realProjection_j_inv] at h
  exact h.symm

private theorem realEval_eq (χ : X) (x : P) :
    realEval T χ x = Lie.characterValue χ x := rfl

private theorem realEval_invConj (τ : Gal(Ω/ℝ)) (χ : X) (x : P) :
    realEval T χ (EquivariantCharacterValueDescent.inverseConjugate ℝ Ω T τ x) =
    Units.map τ.symm.toMonoidHom (realEval T (characterLattice.galoisRepresentation ℝ Ω T τ χ) x) := by
  rw [realEval_eq, realEval_eq]
  apply Units.ext
  exact EquivariantCharacterValueDescent.characterValue_inverseConjugate ℝ Ω T τ χ x

theorem realEval_conj (χ : X) (x : P) :
    realEval T χ (realConj T x) = Units.map (σ).toMonoidHom (realEval T (sX χ) x) := by
  rw [realConj_eq, realEval_invConj, show (σ).symm = σ from realProjection_j_inv]

variable (hT : IsTorus T.toGrp)

theorem real_split (hT : IsTorus T.toGrp) : IsSplitTorus (U).toGrp :=
  (hT.baseChange (K := Ω)).isRelativeTorus.isSplitTorus_of_isAlgClosed

include hT

theorem realEval_ext {x y : P} (h : ∀ χ, realEval T χ x = realEval T χ y) : x = y :=
  EquivariantCharacterValueDescent.eq_of_characterValue_eq (real_split T hT) h

theorem realConj_cocharacter (ν : Y) (u : Ωˣ) :
    realConj T (cocharacterPoint U ν u) =
      cocharacterPoint U (sY ν) (Units.map (σ).toMonoidHom u) := by
  apply realEval_ext T hT
  intro χ
  rw [realEval_conj, realEval_cocharacter, realEval_cocharacter, map_zpow]
  unfold torusAction
  rw [latticePairing_galoisRepresentation_right, realProjection_j_inv]

omit hT in
theorem realSign_apply (ν : Y) :
    realSign T (ofAdd ν) = cocharacterPoint U ν (-1) := rfl

theorem realConj_sign (ν : Y) :
    realConj T (realSign T (ofAdd ν)) = realSign T (ofAdd (sY ν)) := by
  have h : Units.map (σ).toMonoidHom (-1) = -1 := by
    apply Units.ext
    change σ (-1 : Ω) = -1
    simp
  rw [realSign_apply, realSign_apply, realConj_cocharacter T hT, h]

theorem realNorm_sign (ν : Y) :
    realNorm T (realSign T (ofAdd ν)) = realSign T (ofAdd (ν + sY ν)) := by
  rw [realNorm_apply, realConj_sign T hT, ofAdd_add, map_mul]

omit hT in
private theorem conjugate_product_ne_neg_one (x : Ω) : x * σ x ≠ -1 := by
  intro he
  obtain ⟨z, rfl⟩ := realClosureEquiv.surjective x
  have hc : σ (realClosureEquiv z) = realClosureEquiv (star z) := by
    rw [realWeilProjection_apply, toGalois_j]
    change realClosureEquiv (star (realClosureEquiv.symm (realClosureEquiv z))) = _
    rw [AlgEquiv.symm_apply_apply]
  rw [hc, ← map_mul, Complex.star_def, Complex.mul_conj] at he
  have h : (Complex.normSq z : ℂ) = -1 := realClosureEquiv.injective (by rw [he, map_neg, map_one])
  have hr : Complex.normSq z = -1 := by simpa using congrArg Complex.re h
  linarith [Complex.normSq_nonneg z]

omit hT in
private theorem realSign_cases {u : Ωˣ} (h : u ^ 2 = 1) : u = 1 ∨ u = -1 := by
  have h' : (u : Ω) ^ 2 = (1 : Ω) ^ 2 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp h').imp Units.ext Units.ext

omit hT in
private theorem neg_one_ne_one_units : (-1 : Ωˣ) ≠ 1 := by
  intro h
  have hh : (-1 : Ω) = 1 := congrArg Units.val h
  norm_num at hh

omit hT in
theorem realNorm_sign_fixed (y : P) (hy : realNorm T y ^ 2 = 1) (χ : X) (hχ : sX χ = χ) :
    realEval T χ (realNorm T y) = 1 := by
  have h : realEval T χ (realNorm T y) ^ 2 = 1 := by rw [← map_pow, hy, map_one]
  refine (realSign_cases h).resolve_right ?_
  rw [realNorm_apply, map_mul, realEval_conj, hχ]
  exact fun hneg => conjugate_product_ne_neg_one (realEval T χ y) (congrArg Units.val hneg)

omit hT in
private theorem realEval_add (χ ψ : X) (x : P) :
    realEval T (χ + ψ) x = realEval T χ x * realEval T ψ x :=
  SplitCharacterPoint.value_add χ ψ x

omit hT in
private theorem realEval_two_torsion (x : P) (h : x ^ 2 = 1) (χ : X) :
    realEval T χ x = 1 ∨ realEval T χ x = -1 :=
  realSign_cases (by rw [← map_pow, h, map_one])

/-- The mod-two functional giving the values of characters at a two-torsion point. -/
def realParity (x : P) (h : x ^ 2 = 1) : X →ₗ[ℤ] ZMod 2 := by
  classical
  let c : X →+ ZMod 2 :=
    { toFun χ := if realEval T χ x = 1 then 0 else 1
      map_zero' := by
        have hz : realEval T 0 x = 1 := SplitCharacterPoint.value_zero x
        exact ite_eq_left hz
      map_add' χ ψ := by
        rw [realEval_add]
        rcases realEval_two_torsion T x h χ with hχ | hχ <;>
          rcases realEval_two_torsion T x h ψ with hψ | hψ <;>
          simp [hχ, hψ, show (1 : ZMod 2) + 1 = 0 by decide] }
  exact c.toIntLinearMap

omit hT in
theorem realParity_zero_iff (x : P) (h : x ^ 2 = 1) (χ : X) :
    realParity T x h χ = 0 ↔ realEval T χ x = 1 := by
  classical
  change (if realEval T χ x = 1 then (0 : ZMod 2) else 1) = 0 ↔ _
  simp

omit hT in
private theorem realEval_of_parity (x : P) (h : x ^ 2 = 1) (χ : X) (n : ℤ)
    (hn : (n : ZMod 2) = realParity T x h χ) :
    realEval T χ x = (-1 : Ωˣ) ^ n := by
  have he : Even n ↔ realEval T χ x = 1 := by
    rw [← ZMod.intCast_eq_zero_iff_even, hn, realParity_zero_iff]
  by_cases hn' : Even n
  · rw [hn'.neg_one_zpow, he.mp hn']
  · rw [(Int.not_even_iff_odd.mp hn').neg_one_zpow]
    exact (realEval_two_torsion T x h χ).resolve_left (mt he.mpr hn')

omit hT in
theorem realLattice_involutive {M : Type} [AddCommGroup M]
    (ρ : Representation ℤ Gal(Ω/ℝ) M) : Function.Involutive (ρ σ) := by
  intro m
  change (ρ σ * ρ σ) m = m
  rw [← map_mul, ← map_mul, j_sq, realProjection_ofComplex, map_one]
  rfl

/-- A two-torsion norm is a sign of an anti-invariant cocharacter. -/
theorem realNorm_anti_sign (y : P) (hy : realNorm T y ^ 2 = 1) :
    ∃ m₀ : Y, sY m₀ = -m₀ ∧ realNorm T y = realSign T (ofAdd m₀) := by
  have hU := real_split T hT
  have hf := TorusSurjectionIsogenySection.characterLattice_free_finite hU
  let : Module.Free ℤ X := hf.1
  let : Module.Finite ℤ X := hf.2
  have hs : Function.Involutive (-sX) := by
    intro χ
    change -(sX (-(sX χ))) = χ
    rw [map_neg, neg_neg]
    exact realLattice_involutive (characterLattice.galoisRepresentation ℝ Ω T) χ
  let s := LinearEquiv.ofInvolutive (-sX) hs
  have hc (χ : X) (hχ : s χ = -χ) : realParity T (realNorm T y) hy χ = 0 := by
    apply (realParity_zero_iff T _ hy χ).mpr
    exact realNorm_sign_fixed T y hy χ (neg_injective hχ)
  obtain ⟨f, hf', hp⟩ := Langlands.LinearAlgebra.involutiveLatticeSign X s hs
    (realParity T (realNorm T y) hy) hc
  obtain ⟨m₀, hm₀⟩ := hU.isPerfPair_latticePairing.bijective_right.surjective f
  have hpair (χ : X) : latticePairing U χ m₀ = f χ := LinearMap.congr_fun hm₀ χ
  refine ⟨m₀, ?_, ?_⟩
  · apply hU.isPerfPair_latticePairing.bijective_right.injective
    ext χ
    change latticePairing U χ (sY m₀) = latticePairing U χ (-m₀)
    unfold torusAction
    rw [latticePairing_galoisRepresentation_right, realProjection_j_inv, map_neg, hpair, hpair]
    have hh : f (-(sX χ)) = f χ := hf' χ
    rw [map_neg] at hh
    rw [← hh, neg_neg]
  · apply realEval_ext T hT
    intro χ
    rw [realSign_apply, realEval_cocharacter, hpair]
    exact realEval_of_parity T _ hy χ (f χ) (hp χ)

/-- The kernel of sign evaluation consists of doubles. -/
theorem realSign_double (ν : Y) (hν : realSign T (ofAdd ν) = 1) :
    ∃ v : Y, ν = v + v := by
  let f := (latticePairing U).flip ν
  have he (χ : X) : Even (f χ) := by
    by_contra hn
    have hh := congrArg (realEval T χ) hν
    rw [realSign_apply, realEval_cocharacter, map_one] at hh
    exact neg_one_ne_one_units (((Int.not_even_iff_odd.mp hn).neg_one_zpow).symm.trans hh)
  have hh (χ : X) : f χ = f χ / 2 + f χ / 2 := by
    obtain ⟨k, hk⟩ := he χ
    omega
  let g : X →+ ℤ :=
    { toFun χ := f χ / 2
      map_zero' := by rw [map_zero]; rfl
      map_add' χ ψ := by
        have hχ := hh χ
        have hψ := hh ψ
        rw [map_add]
        omega }
  have hU := real_split T hT
  obtain ⟨v, hv⟩ := hU.isPerfPair_latticePairing.bijective_right.surjective g.toIntLinearMap
  refine ⟨v, hU.isPerfPair_latticePairing.bijective_right.injective ?_⟩
  rw [map_add, hv]
  exact LinearMap.ext hh

/-- For a fixed cocharacter whose sign is a norm, the cocharacter
itself is a lattice norm. -/
theorem realSign_norm_lift (ν : Y) (hν : sY ν = ν) (y : P)
    (hy : realNorm T y = realSign T (ofAdd ν)) : ∃ v : Y, ν = v + sY v := by
  obtain ⟨m₀, hm₀, he⟩ := realNorm_anti_sign T hT y (by rw [hy, realSign_sq])
  obtain ⟨v, hv⟩ := realSign_double T hT (ν - m₀) (by
    rw [sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv, ← he, hy, mul_inv_cancel])
  have hv' := congrArg (sY) hv
  rw [map_sub, hν, hm₀, map_add] at hv'
  refine ⟨v, ?_⟩
  apply (real_split T hT).isPerfPair_latticePairing.bijective_right.injective
  ext χ
  change latticePairing U χ ν = latticePairing U χ (v + sY v)
  have h₁ := congrArg (latticePairing U χ) hv
  have h₂ := congrArg (latticePairing U χ) hv'
  simp only [map_sub, map_neg, map_add] at h₁ h₂ ⊢
  omega

end Langlands.Endoscopy.TorusLLC
