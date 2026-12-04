import Langlands.Covering.KazhdanPatterson.KPIntertwiningLaurentInduction
import Langlands.Covering.KazhdanPatterson.KPIntertwiningConvergenceProof

/-! # Laurent continuation of the pole-cleared standard genuine intertwiners

Kazhdan–Patterson, Proposition I.2.3(b) and p. 66. For a genuine inducing datum `P`, a
permutation `w` with a lift `g` and a Haar measure on the lifted inversion subgroup, the standard
intertwiners of the unramified twists `P_z`, multiplied by the product of the reciprocal Euler
factors of the roots inverted by `w`, extend to a family of intertwiners defined at every parameter
`z` whose scalar values on the unramified sections are finite Laurent polynomials in `z`.

The module `KPIntertwiningLaurentInduction` gives, for each vector `f` and point `x`, a Laurent
polynomial `p f x` whose values in the convergence chamber are the pole-cleared scalar values. The
identities expressing linearity in `f`, left covariance in `x` and compatibility with right
translation hold in the chamber, and both sides are finite Laurent functions of `z`; since the
chamber is open and nonempty they hold at every `z`. The operator at `z` is then the intertwiner
whose scalar values are `x ↦ p (S_z⁻¹ v) x` evaluated at `z`. -/

noncomputable section

open scoped NNReal ENNReal
open MeasureTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open Plancherel (finiteLaurentEvaluation finiteLaurentEvaluation_single)

attribute [local instance] trivialCoefficientAction

universe u

namespace IsFiniteLaurentOn

variable {r : ℕ} {S : Set (Fin r → ℂˣ)} {f g : (Fin r → ℂˣ) → ℂ}

/-- Two finite Laurent functions on the whole torus that agree on a nonempty open set agree at
every point. -/
theorem apply_eq_of_eqOn_open (hS : IsOpen S) (hne : S.Nonempty)
    (hf : IsFiniteLaurentOn Set.univ f) (hg : IsFiniteLaurentOn Set.univ g)
    (h : ∀ z ∈ S, f z = g z) (z : Fin r → ℂˣ) : f z = g z := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  have hpq : p = q := finiteLaurent_eq_of_eqOn_open hS hne fun z' hz' => by
    rw [← hp z' (Set.mem_univ _), ← hq z' (Set.mem_univ _), h z' hz']
  rw [hp z (Set.mem_univ _), hq z (Set.mem_univ _), hpq]

end IsFiniteLaurentOn

section Assembly

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
  (P : KPPrincipalSeriesCharacter σ D ε) {w : Equiv.Perm (Fin (m + 1))} {g : σ.Extension}
  (hg : projection σ g = permutation (m + 1) F w)

/-- The unramified twist `P_z` of a genuine inducing datum `P`. -/
local notation "𝒯" => KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The unramified torus character at a fixed covered torus element, with permuted parameter, is
a Laurent monomial in the parameter. -/
theorem isFiniteLaurentOn_unramifiedTorusCharacter_comp (π : Equiv.Perm (Fin (m + 1)))
    (b : leviPreimage (BlockShape.singletons (m + 1)) σ) (S : Set (Fin (m + 1) → ℂˣ)) :
    IsFiniteLaurentOn S (fun z => (kpUnramifiedTorusCharacter hϖ σ (z ∘ π) b : ℂ)) :=
  (((IsFiniteLaurentOn.monomial (S := Set.univ)
    (fun i => Conductor.UnramifiedPrincipalSeries.ord hϖ (kpTorusCoordinates σ b i))).comp_perm
      π).mono fun _ _ => Set.mem_univ _).congr fun z _ => by
    change _ = ((kpUnramifiedDiagonalCharacter hϖ (z ∘ π) (kpTorusCoordinates σ b) : ℂˣ) : ℂ)
    rw [kpUnramifiedDiagonalCharacter_apply, Units.coe_prod]

/-- The character of the Weyl pullback of `P_z` is that of the Weyl pullback of `P` times the
unramified torus character at the permuted parameter `z ∘ w⁻¹`. -/
theorem unramifiedTwist_weylTwist_character (z : Fin (m + 1) → ℂˣ)
    (a : (P.weylTwist hg).subgroup) :
    ((((𝒯 P z).weylTwist hg).character a : ℂˣ) : ℂ) =
      ((P.weylTwist hg).character a : ℂ) *
        (kpUnramifiedTorusCharacter hϖ σ (z ∘ w.symm)
          (a : leviPreimage (BlockShape.singletons (m + 1)) σ) : ℂ) := by
  rw [← kpUnramifiedTorusCharacter_torusPermutationConj hϖ z hg, ← Units.val_mul]
  rfl

variable (μF : @Measure F (borel F)) (hF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)

include hF in
/-- In the convergence chamber the standard integral of `P_z` with the coordinate measure is
realized by an intertwiner. -/
theorem exists_hasKPIntertwiningIntegral_of_mem_chamber {z : Fin (m + 1) → ℂˣ}
    (hz : z ∈ kpUnramifiedConvergenceChamber hϖ P H c hA hσ w) :
    ∃ I : KPPrincipalSeriesIntertwiner hn (𝒯 P z) ((𝒯 P z).weylTwist hg),
      HasKPIntertwiningIntegral hn (𝒯 P z) hg (kpInversionMeasure D hn hg μF) I :=
  exists_hasKPIntertwiningIntegral_coordinate hn μF hF (ord_eq_one_of_isUniformizingElement hϖ) _
    w rfl (𝒯 P z) g hg
    (powerRootCondition_of_mem_kpUnramifiedConvergenceChamber hϖ hn P H c hA hσ hz)

/-- A family of finite Laurent polynomials `p f x` regularizes the standard integral if, at every
parameter `z` of the convergence chamber and for the intertwiner realizing the standard integral of
`P_z` with the coordinate measure, the value of `p f x` at `z` is the scalar value at `x` of the
image of the unramified section `S_z f`, multiplied by the product of the reciprocal Euler factors
of the roots inverted by `w`. -/
def IsKPRegularizedPolynomialFamily
    (p : (letI := D.topology; (P.principalSeries hn).obj) → σ.Extension →
      AddMonoidAlgebra ℂ (Fin (m + 1) → ℤ)) : Prop :=
  letI := D.topology
  ∀ z ∈ kpUnramifiedConvergenceChamber hϖ P H c hA hσ w,
    ∀ I : KPPrincipalSeriesIntertwiner hn (𝒯 P z) ((𝒯 P z).weylTwist hg),
      HasKPIntertwiningIntegral hn (𝒯 P z) hg (kpInversionMeasure D hn hg μF) I →
        ∀ (f : (P.principalSeries hn).obj) (x : σ.Extension),
          finiteLaurentEvaluation z (p f x) =
            kpIntertwiningRegularizingFactor ϖ w (kpUnramifiedRootCharacters hϖ P H c hA hσ z) *
              ((𝒯 P z).weylTwist hg).scalarValue hn (I (P.unramifiedSectionEquiv hϖ hn z f)) x

include hF in
/-- A regularizing family of finite Laurent polynomials exists
(Kazhdan–Patterson, Proposition I.2.3(b) and p. 66). -/
theorem exists_isKPRegularizedPolynomialFamily :
    ∃ p, IsKPRegularizedPolynomialFamily hϖ hn H c hA hσ P hg μF p := by
  have h := fun (f : letI := D.topology; (P.principalSeries hn).obj) (x : σ.Extension) =>
    isFiniteLaurentOn_regularizedCoordinateIntegral hϖ hn H c hA hσ μF hF _ w rfl P g hg f x
  refine ⟨fun f x => Classical.choose (h f x), fun z hz I HI f x => ?_⟩
  exact (Classical.choose_spec (h f x) z hz).symm.trans
    (congrArg (kpIntertwiningRegularizingFactor ϖ w (kpUnramifiedRootCharacters hϖ P H c hA hσ z) * ·)
      ((HI (P.unramifiedSectionEquiv hϖ hn z f) x).2).symm)

/-- The scalar values of `S_z⁻¹ v` are those of `v` divided by the unramified multiplier. -/
theorem unramifiedSectionEquiv_symm_scalarValue (z : Fin (m + 1) → ℂˣ)
    (v : letI := D.topology; ((𝒯 P z).principalSeries hn).obj) (t : σ.Extension) :
    P.scalarValue hn ((P.unramifiedSectionEquiv hϖ hn z).symm v) t =
      ((kpUnramifiedMultiplier hϖ z t : ℂ))⁻¹ * (𝒯 P z).scalarValue hn v t := by
  have h := P.unramifiedSectionEquiv_scalarValue hϖ hn z
    ((P.unramifiedSectionEquiv hϖ hn z).symm v) t
  rw [LinearEquiv.apply_symm_apply] at h
  rw [h, inv_mul_cancel_left₀ (Units.ne_zero (kpUnramifiedMultiplier hϖ z t))]

/-- The scalar values of `S_z⁻¹ (ρ_z(y) (S_z f))`. -/
theorem unramifiedSectionEquiv_symm_action_scalarValue (z : Fin (m + 1) → ℂˣ)
    (f : letI := D.topology; (P.principalSeries hn).obj) (y t : σ.Extension) :
    P.scalarValue hn ((P.unramifiedSectionEquiv hϖ hn z).symm
      ((letI := D.topology; ((𝒯 P z).principalSeries hn).obj.representation) y
        (P.unramifiedSectionEquiv hϖ hn z f))) t =
      ((kpUnramifiedMultiplier hϖ z t : ℂ))⁻¹ *
        (𝒯 P z).scalarValue hn (P.unramifiedSectionEquiv hϖ hn z f) (t * y) :=
  unramifiedSectionEquiv_symm_scalarValue hϖ hn P z _ t

/-- The vectors `S_z⁻¹ (ρ_z(y) (S_z f))`, for all parameters `z`, are fixed by one open
subgroup. -/
theorem exists_openSubgroup_unramifiedAction_fixed
    (f : letI := D.topology; (P.principalSeries hn).obj) (y : σ.Extension) :
    letI := D.topology
    ∃ K : OpenSubgroup σ.Extension, ∀ (z : Fin (m + 1) → ℂˣ) (k : K),
      (P.principalSeries hn).obj.representation k ((P.unramifiedSectionEquiv hϖ hn z).symm
        (((𝒯 P z).principalSeries hn).obj.representation y
          (P.unramifiedSectionEquiv hϖ hn z f))) =
      (P.unramifiedSectionEquiv hϖ hn z).symm
        (((𝒯 P z).principalSeries hn).obj.representation y
          (P.unramifiedSectionEquiv hϖ hn z f)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  obtain ⟨K₁, hK₁⟩ := P.scalarValue_exists_openSubgroup hn f
  let K' : OpenSubgroup σ.Extension := K₁ ⊓ kpIntegralOpenSubgroup σ D
  let conj : σ.Extension →* σ.Extension :=
    { toFun := fun k => y⁻¹ * k * y
      map_one' := by group
      map_mul' := fun a b => by group }
  have hconj : Continuous conj := by
    change Continuous fun k => y⁻¹ * k * y
    fun_prop
  refine ⟨kpIntegralOpenSubgroup σ D ⊓ K'.comap conj hconj, fun z k => ?_⟩
  apply P.scalarValue_injective hn
  funext t
  have hk : y⁻¹ * (k : σ.Extension) * y ∈ K' := OpenSubgroup.mem_comap.mp k.2.2
  have h1 : P.scalarValue hn f (t * y * (y⁻¹ * (k : σ.Extension) * y)) =
      P.scalarValue hn f (t * y) := hK₁ ⟨_, hk.1⟩ (t * y)
  have h2 : t * (k : σ.Extension) * y = t * y * (y⁻¹ * (k : σ.Extension) * y) := by group
  rw [P.scalarValue_action hn, unramifiedSectionEquiv_symm_action_scalarValue hϖ hn P z f y,
    unramifiedSectionEquiv_symm_action_scalarValue hϖ hn P z f y,
    kpUnramifiedMultiplier_mul_integral hϖ z t k.2.1, h2,
    P.unramifiedSectionEquiv_scalarValue hϖ hn z f (t * y * (y⁻¹ * (k : σ.Extension) * y)),
    P.unramifiedSectionEquiv_scalarValue hϖ hn z f (t * y),
    kpUnramifiedMultiplier_mul_integral hϖ z (t * y) hk.2, h1]

/-- The product of the inverse unramified multiplier at `t` and the scalar value of `S_z f` at
`t y` is a finite Laurent function of `z`. -/
theorem isFiniteLaurentOn_multiplier_inv_mul_scalarValue
    (f : letI := D.topology; (P.principalSeries hn).obj) (t y : σ.Extension)
    (S : Set (Fin (m + 1) → ℂˣ)) :
    IsFiniteLaurentOn S (fun z => ((kpUnramifiedMultiplier hϖ z t : ℂ))⁻¹ *
      (𝒯 P z).scalarValue hn (P.unramifiedSectionEquiv hϖ hn z f) (t * y)) :=
  ((IsFiniteLaurentOn.monomial _).congr fun z _ => (kpUnramifiedMultiplier_inv_eq hϖ z t).symm).mul
    (isFiniteLaurentOn_unramifiedScalarValue hϖ hn P f (t * y) S)

section Properties

variable {hϖ hn H c hA hσ P hg μF}
  {p : (letI := D.topology; (P.principalSeries hn).obj) → σ.Extension →
    AddMonoidAlgebra ℂ (Fin (m + 1) → ℤ)}
  (hp : IsKPRegularizedPolynomialFamily hϖ hn H c hA hσ P hg μF p) (hn₀ : n ≠ 0)

include hF hp hn₀

/-- The regularizing polynomials are additive in the vector. -/
theorem IsKPRegularizedPolynomialFamily.add (f f' : letI := D.topology; (P.principalSeries hn).obj)
    (x : σ.Extension) : p (f + f') x = p f x + p f' x := by
  let : TopologicalSpace σ.Extension := D.topology
  refine finiteLaurent_eq_of_eqOn_open (isOpen_kpUnramifiedConvergenceChamber hϖ P H c hA hσ w)
    (kpUnramifiedConvergenceChamber_nonempty hϖ P H c hA hσ w hn₀) fun z hz => ?_
  obtain ⟨I, HI⟩ := exists_hasKPIntertwiningIntegral_of_mem_chamber hϖ hn H c hA hσ P hg μF hF hz
  simp only [map_add, hp z hz I HI, KPPrincipalSeriesCharacter.scalarValue_add, Pi.add_apply,
    mul_add]

/-- The regularizing polynomials are homogeneous in the vector. -/
theorem IsKPRegularizedPolynomialFamily.smul (a : ℂ)
    (f : letI := D.topology; (P.principalSeries hn).obj) (x : σ.Extension) :
    p (a • f) x = a • p f x := by
  let : TopologicalSpace σ.Extension := D.topology
  refine finiteLaurent_eq_of_eqOn_open (isOpen_kpUnramifiedConvergenceChamber hϖ P H c hA hσ w)
    (kpUnramifiedConvergenceChamber_nonempty hϖ P H c hA hσ w hn₀) fun z hz => ?_
  obtain ⟨I, HI⟩ := exists_hasKPIntertwiningIntegral_of_mem_chamber hϖ hn H c hA hσ P hg μF hF hz
  simp only [map_smul, hp z hz I HI, KPPrincipalSeriesCharacter.scalarValue_smul, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- The regularizing polynomials are linear in the vector: values at finite combinations. -/
theorem IsKPRegularizedPolynomialFamily.eval_sum_smul {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (v : ι → (letI := D.topology; (P.principalSeries hn).obj)) (x : σ.Extension)
    (z : Fin (m + 1) → ℂˣ) :
    finiteLaurentEvaluation z (p (∑ i ∈ s, a i • v i) x) =
      ∑ i ∈ s, a i * finiteLaurentEvaluation z (p (v i) x) := by
  let : TopologicalSpace σ.Extension := D.topology
  let pL : (P.principalSeries hn).obj →ₗ[ℂ] AddMonoidAlgebra ℂ (Fin (m + 1) → ℤ) :=
    { toFun := fun f => p f x
      map_add' := fun f f' => hp.add hF hn₀ f f' x
      map_smul' := fun b f => hp.smul hF hn₀ b f x }
  have hpL : ∀ f, p f x = pL f := fun _ => rfl
  simp only [hpL, map_sum, map_smul, smul_eq_mul]

/-- The regularizing polynomials are invariant under left translation by the lifted upper
unipotent group. -/
theorem IsKPRegularizedPolynomialFamily.unipotent_mul
    (f : letI := D.topology; (P.principalSeries hn).obj) {u : σ.Extension}
    (hu : u ∈ kpWhittakerSubgroup σ D hn) (x : σ.Extension) : p f (u * x) = p f x := by
  let : TopologicalSpace σ.Extension := D.topology
  refine finiteLaurent_eq_of_eqOn_open (isOpen_kpUnramifiedConvergenceChamber hϖ P H c hA hσ w)
    (kpUnramifiedConvergenceChamber_nonempty hϖ P H c hA hσ w hn₀) fun z hz => ?_
  obtain ⟨I, HI⟩ := exists_hasKPIntertwiningIntegral_of_mem_chamber hϖ hn H c hA hσ P hg μF hF hz
  rw [hp z hz I HI, hp z hz I HI,
    ((𝒯 P z).weylTwist hg).scalarValue_unipotent_mul hn _ hu x]

/-- The values of the regularizing polynomials are covariant under left translation by the
inducing subgroup of the Weyl pullback, with the character of the Weyl pullback of `P_z`. -/
theorem IsKPRegularizedPolynomialFamily.eval_torus_mul
    (f : letI := D.topology; (P.principalSeries hn).obj) (a : (P.weylTwist hg).subgroup)
    (x : σ.Extension) (z : Fin (m + 1) → ℂˣ) :
    finiteLaurentEvaluation z
        (p f (((a : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) * x)) =
      (((kpTorusHalfModulus σ D hn a : ℝ≥0) : ℝ) : ℂ) * ((P.weylTwist hg).character a : ℂ) *
        (kpUnramifiedTorusCharacter hϖ σ (z ∘ w.symm)
          (a : leviPreimage (BlockShape.singletons (m + 1)) σ) : ℂ) *
        finiteLaurentEvaluation z (p f x) := by
  let : TopologicalSpace σ.Extension := D.topology
  refine IsFiniteLaurentOn.apply_eq_of_eqOn_open
    (isOpen_kpUnramifiedConvergenceChamber hϖ P H c hA hσ w)
    (kpUnramifiedConvergenceChamber_nonempty hϖ P H c hA hσ w hn₀) (IsFiniteLaurentOn.eval _)
    (((IsFiniteLaurentOn.const _).mul
      (isFiniteLaurentOn_unramifiedTorusCharacter_comp hϖ w.symm _ _)).mul
        (IsFiniteLaurentOn.eval _)) (fun z hz => ?_) z
  obtain ⟨I, HI⟩ := exists_hasKPIntertwiningIntegral_of_mem_chamber hϖ hn H c hA hσ P hg μF hF hz
  have h1 := ((𝒯 P z).weylTwist hg).scalarValue_mul hn
    (I (P.unramifiedSectionEquiv hϖ hn z f)) a x
  rw [unramifiedTwist_weylTwist_character hϖ P hg z a] at h1
  simp only [hp z hz I HI]
  rw [h1]
  ring

/-- Compatibility with right translation: the value at `z` of the regularizing polynomial of the
vector `S_z⁻¹ (ρ_z(y) (S_z f))` at `x` is the value of the regularizing polynomial of `f` at `x y`.
Both are expanded, by finite interpolation, as finite Laurent functions of `z`, and agree in the
chamber by the intertwining property of the standard integral. -/
theorem IsKPRegularizedPolynomialFamily.eval_action
    (f : letI := D.topology; (P.principalSeries hn).obj) (y x : σ.Extension)
    (z : Fin (m + 1) → ℂˣ) :
    finiteLaurentEvaluation z (p ((P.unramifiedSectionEquiv hϖ hn z).symm
      ((letI := D.topology; ((𝒯 P z).principalSeries hn).obj.representation) y
        (P.unramifiedSectionEquiv hϖ hn z f))) x) =
      finiteLaurentEvaluation z (p f (x * y)) := by
  let : TopologicalSpace σ.Extension := D.topology
  obtain ⟨K, hK⟩ := exists_openSubgroup_unramifiedAction_fixed hϖ hn P f y
  obtain ⟨X, e, hXe⟩ := P.exists_scalarValue_interpolation hn K
  -- the expansion of the left side by finite interpolation
  have hexp (z' : Fin (m + 1) → ℂˣ) :
      finiteLaurentEvaluation z' (p ((P.unramifiedSectionEquiv hϖ hn z').symm
        (((𝒯 P z').principalSeries hn).obj.representation y
          (P.unramifiedSectionEquiv hϖ hn z' f))) x) =
        ∑ t ∈ X, ((kpUnramifiedMultiplier hϖ z' t : ℂ))⁻¹ *
          (𝒯 P z').scalarValue hn (P.unramifiedSectionEquiv hϖ hn z' f) (t * y) *
            finiteLaurentEvaluation z' (p (e t) x) := by
    rw [hXe _ (hK z'), hp.eval_sum_smul hF hn₀]
    simp only [unramifiedSectionEquiv_symm_action_scalarValue hϖ hn P z' f y]
  -- the right side has the same expansion in the chamber, hence everywhere
  have hG (z' : Fin (m + 1) → ℂˣ) : finiteLaurentEvaluation z' (p f (x * y)) =
      ∑ t ∈ X, ((kpUnramifiedMultiplier hϖ z' t : ℂ))⁻¹ *
        (𝒯 P z').scalarValue hn (P.unramifiedSectionEquiv hϖ hn z' f) (t * y) *
          finiteLaurentEvaluation z' (p (e t) x) := by
    refine IsFiniteLaurentOn.apply_eq_of_eqOn_open
      (isOpen_kpUnramifiedConvergenceChamber hϖ P H c hA hσ w)
      (kpUnramifiedConvergenceChamber_nonempty hϖ P H c hA hσ w hn₀) (IsFiniteLaurentOn.eval _)
      (IsFiniteLaurentOn.sum X fun t _ =>
        (isFiniteLaurentOn_multiplier_inv_mul_scalarValue hϖ hn P f t y _).mul
          (IsFiniteLaurentOn.eval _)) (fun z' hz' => ?_) z'
    obtain ⟨I, HI⟩ :=
      exists_hasKPIntertwiningIntegral_of_mem_chamber hϖ hn H c hA hσ P hg μF hF hz'
    have e2 : ((𝒯 P z').weylTwist hg).scalarValue hn (I (P.unramifiedSectionEquiv hϖ hn z' f))
        (x * y) = ((𝒯 P z').weylTwist hg).scalarValue hn (I (P.unramifiedSectionEquiv hϖ hn z'
          ((P.unramifiedSectionEquiv hϖ hn z').symm
            (((𝒯 P z').principalSeries hn).obj.representation y
              (P.unramifiedSectionEquiv hϖ hn z' f))))) x := by
      rw [LinearEquiv.apply_symm_apply, Representation.IntertwiningMap.isIntertwining _ _ I y
        (P.unramifiedSectionEquiv hϖ hn z' f)]
      exact (((𝒯 P z').weylTwist hg).scalarValue_action hn y x _).symm
    exact (hp z' hz' I HI f (x * y)).trans
      ((congrArg (kpIntertwiningRegularizingFactor ϖ w
        (kpUnramifiedRootCharacters hϖ P H c hA hσ z') * ·) e2).trans
        ((hp z' hz' I HI _ x).symm.trans (hexp z')))
  exact (hexp z).trans (hG z).symm

end Properties

include hF in
/-- The Laurent continuation for a positive finite multiple of the coordinate measure. -/
theorem exists_isKPRegularizedIntegralFamily_smul (hn₀ : n ≠ 0) {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    ∃ R : KPUnramifiedIntertwinerFamily hϖ hn P hg,
      IsKPRegularizedIntegralFamily hϖ hn P hg H c hA hσ (C • kpInversionMeasure D hn hg μF) R := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  obtain ⟨p, hp⟩ := exists_isKPRegularizedPolynomialFamily hϖ hn H c hA hσ P hg μF hF
  -- the scalar functions of the continued operators
  let A : ∀ z : Fin (m + 1) → ℂˣ, ((𝒯 P z).principalSeries hn).obj → σ.Extension → ℂ :=
    fun z v x => (C.toReal : ℂ) *
      finiteLaurentEvaluation z (p ((P.unramifiedSectionEquiv hϖ hn z).symm v) x)
  have hadd (z : Fin (m + 1) → ℂˣ) (v v' : ((𝒯 P z).principalSeries hn).obj) :
      A z (v + v') = A z v + A z v' := by
    funext x
    simp only [A, map_add, hp.add hF hn₀, Pi.add_apply, mul_add]
  have hsmul (z : Fin (m + 1) → ℂˣ) (a : ℂ) (v : ((𝒯 P z).principalSeries hn).obj) :
      A z (a • v) = a • A z v := by
    funext x
    simp only [A, map_smul, hp.smul hF hn₀, Pi.smul_apply, smul_eq_mul]
    ring
  have hact (z : Fin (m + 1) → ℂˣ) (y : σ.Extension) (v : ((𝒯 P z).principalSeries hn).obj)
      (x : σ.Extension) :
      A z (((𝒯 P z).principalSeries hn).obj.representation y v) x = A z v (x * y) := by
    obtain ⟨f, rfl⟩ := (P.unramifiedSectionEquiv hϖ hn z).surjective v
    simp only [A, LinearEquiv.symm_apply_apply]
    rw [hp.eval_action hF hn₀ f y x z]
  have hex (z : Fin (m + 1) → ℂˣ) (v : ((𝒯 P z).principalSeries hn).obj) :
      ∃ v' : (((𝒯 P z).weylTwist hg).principalSeries hn).obj,
        ((𝒯 P z).weylTwist hg).scalarValue hn v' = A z v := by
    obtain ⟨K, hK⟩ := (𝒯 P z).scalarValue_exists_openSubgroup hn v
    refine ((𝒯 P z).weylTwist hg).exists_scalarValue_eq hn (A z v) (fun u hu y => ?_)
      (fun a y => ?_) K (fun k y => ?_)
    · simp only [A]
      rw [hp.unipotent_mul hF hn₀ _ hu]
    · simp only [A]
      rw [hp.eval_torus_mul hF hn₀ _ a y z, unramifiedTwist_weylTwist_character hϖ P hg z a]
      ring
    · have hkv : ((𝒯 P z).principalSeries hn).obj.representation k v = v :=
        (𝒯 P z).scalarValue_injective hn (funext fun x => hK k x)
      rw [← hact z k v y, hkv]
  choose R hR using fun z => (𝒯 P z).exists_intertwiner_of_scalar hn ((𝒯 P z).weylTwist hg)
    (A z) (hex z) (hadd z) (hsmul z) (hact z)
  refine ⟨R, ?_⟩
  unfold IsKPRegularizedIntegralFamily
  refine ⟨fun f x => ⟨AddMonoidAlgebra.single 0 (C.toReal : ℂ) * p f x, fun z => ?_⟩,
    fun z hz => ?_⟩
  · refine (hR z _ x).trans ?_
    simp [A, finiteLaurentEvaluation_single]
  · obtain ⟨I₀, HI₀⟩ :=
      exists_hasKPIntertwiningIntegral_of_mem_chamber hϖ hn H c hA hσ P hg μF hF hz
    refine ⟨(C.toReal : ℂ) • I₀, fun f x => ⟨(HI₀ f x).1.smul_measure hC, ?_⟩, ?_⟩
    · rw [Representation.IntertwiningMap.smul_apply, KPPrincipalSeriesCharacter.scalarValue_smul,
        Pi.smul_apply, (HI₀ f x).2, integral_smul_measure, smul_eq_mul, Complex.real_smul]
    · apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro v
      apply ((𝒯 P z).weylTwist hg).scalarValue_injective hn
      funext x
      obtain ⟨f, rfl⟩ := (P.unramifiedSectionEquiv hϖ hn z).surjective v
      change ((𝒯 P z).weylTwist hg).scalarValue hn (R z (P.unramifiedSectionEquiv hϖ hn z f)) x =
        ((𝒯 P z).weylTwist hg).scalarValue hn
          ((kpIntertwiningRegularizingFactor ϖ w (kpUnramifiedRootCharacters hϖ P H c hA hσ z) •
            ((C.toReal : ℂ) • I₀)) (P.unramifiedSectionEquiv hϖ hn z f)) x
      rw [hR z, Representation.IntertwiningMap.smul_apply,
        Representation.IntertwiningMap.smul_apply, KPPrincipalSeriesCharacter.scalarValue_smul,
        KPPrincipalSeriesCharacter.scalarValue_smul]
      simp only [A, LinearEquiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, hp z hz I₀ HI₀]
      ring

end Assembly

/-- The Laurent continuation of the pole-cleared standard integrals on covers of `GL_{m+1}` with
the specified torus formula, for every Haar measure. -/
theorem kpIntertwiningRationalityAtCover {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {m n : ℕ}
    {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
    {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
    (hn : (n : F) ≠ 0) (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v) :
    KPIntertwiningRationalityAtCover (σ := σ) (D := D) (ε := ε) hn H c hA hσ := by
  intro P w g hg ϖ hϖ U μ hμ
  have hn₀ : n ≠ 0 := by
    rintro rfl
    exact hn Nat.cast_zero
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  have hF : (Measure.addHaar : Measure F).IsAddHaarMeasure := inferInstance
  obtain ⟨C, -, hC, rfl⟩ := exists_eq_smul_kpInversionMeasure hg Measure.addHaar μ hμ
  exact exists_isKPRegularizedIntegralFamily_smul hϖ hn H c hA hσ P hg Measure.addHaar hF hn₀ hC

/-- Kazhdan–Patterson, Proposition I.2.3(b) and the continuation on printed p. 66: multiplied by
the product of the reciprocal Euler factors of the inverted roots, the standard genuine intertwining
integrals have a Laurent continuation by intertwiners to the whole unramified parameter torus. -/
theorem kpIntertwiningRationality : KPIntertwiningRationalityStatement.{u} := by
  intro F _ _ _ _ s n _ hζ hn H _ c hc ψ _ hA σ D ε hσ
  exact kpIntertwiningRationalityAtCover hn H c hA hσ

end Langlands.KazhdanPatterson
