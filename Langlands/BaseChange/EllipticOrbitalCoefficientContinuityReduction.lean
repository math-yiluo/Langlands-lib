import Langlands.BaseChange.EllipticOrbitalCoefficientContinuityStatement
import Langlands.BaseChange.EllipticSchwartzOrbitalContinuityStatement
import Langlands.BaseChange.SquareIntegrableCoefficientRapidDecayStatement

/-! # Elliptic orbital integrals of coefficients from Schwartz orbital integrals

`EllipticOrbitalCoefficientContinuityReductionStatement` is the implication
`SquareIntegrableCoefficientRapidDecayStatement → EllipticSchwartzOrbitalContinuityStatement →
EllipticOrbitalCoefficientContinuityStatement`, and `ellipticOrbitalCoefficientContinuityReduction`
proves it: a coefficient of a square-integrable representation, cut off to the determinant shell
of `γ`, lies in the Harish-Chandra Schwartz space, and near `γ` its orbital functions are those of
the coefficient.
-/

open Filter Topology

namespace Langlands.BaseChange

open JacquetLanglands MeasureTheory

universe u uV

/-- The reduction of `EllipticOrbitalCoefficientContinuityStatement` to the rapid decay of
square-integrable coefficients on `ker |det|` and to local boundedness and continuity of
regular elliptic orbital integrals on the Harish-Chandra Schwartz space of `GL_n(F)`. -/
def EllipticOrbitalCoefficientContinuityReductionStatement.{u', uV'} : Prop :=
  SquareIntegrableCoefficientRapidDecayStatement.{u', uV'} →
    EllipticSchwartzOrbitalContinuityStatement.{u'} →
      EllipticOrbitalCoefficientContinuityStatement.{u', uV'}

/-- The orbital functions `gZ ↦ ℓ(π(g x g⁻¹) v)` on the central quotient. -/
def centralOrbitalCoefficient {F : Type u} [Field F] {n : ℕ} (h : GeneralLinear n F → ℂ) (x : GeneralLinear n F) :
    GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F) → ℂ :=
  Quotient.lift (fun g : GeneralLinear n F => h (g * x * g⁻¹)) (by
    intro a b hab
    have hz : a⁻¹ * b ∈ Subgroup.center (GeneralLinear n F) :=
      QuotientGroup.leftRel_apply.mp hab
    have hc := Subgroup.mem_center_iff.mp hz x
    have hb : b = a * (a⁻¹ * b) := by group
    change h (a * x * a⁻¹) = h (b * x * b⁻¹)
    rw [hb, mul_inv_rev, show a * (a⁻¹ * b) * x * ((a⁻¹ * b)⁻¹ * a⁻¹) =
      a * ((a⁻¹ * b) * x) * (a⁻¹ * b)⁻¹ * a⁻¹ by group, ← hc]
    congr 1
    group)

theorem centralOrbitalCoefficient_mk {F : Type u} [Field F] {n : ℕ} (h : GeneralLinear n F → ℂ)
    (x g : GeneralLinear n F) :
    centralOrbitalCoefficient h x (QuotientGroup.mk g) = h (g * x * g⁻¹) :=
  rfl

/-- Proof of `EllipticOrbitalCoefficientContinuityReductionStatement`. -/
theorem ellipticOrbitalCoefficientContinuityReduction :
    EllipticOrbitalCoefficientContinuityReductionStatement.{u, uV} := by
  intro hD hS F _ _ _ _ _ n hn G Z μ _ W _ _ π hπ _ γ hγ v ℓ
  -- the determinant shell of `γ`
  let N : Subgroup G := (determinantNorm F n).ker
  have hNnormal : N.Normal := MonoidHom.normal_ker _
  have hNopen : IsOpen (N : Set G) := isOpen_determinantNorm_ker F n
  let f : G → ℂ := fun g => ℓ.val (π g v)
  let φ : G ⧸ N → ℂ := fun q => if q = (γ : G ⧸ N) then 1 else 0
  let fS : G → ℂ := fun g => f g * φ g
  -- an open subgroup fixing `v` and `ℓ`, inside `N`
  obtain ⟨K₁, hK₁⟩ := hπ.isAdmissible.1 v
  obtain ⟨K₂, hK₂⟩ := ℓ.2
  obtain ⟨L, hLc, hLsub⟩ := LocalFieldTopology.generalLinear_compactOpen F n
    ((K₁ ⊓ K₂ ⊓ ⟨N, hNopen⟩ : OpenSubgroup G) : Set G)
    ((K₁ ⊓ K₂ ⊓ ⟨N, hNopen⟩ : OpenSubgroup G).isOpen.mem_nhds
      (K₁ ⊓ K₂ ⊓ ⟨N, hNopen⟩ : OpenSubgroup G).one_mem)
  let H : HarishChandraSchwartz.CompactOpenSubgroup G := ⟨L, hLc⟩
  have hHN : H.toSubgroup ≤ N := fun x hx => (hLsub hx).2
  have hf : HarishChandraSchwartz.IsBiInvariant H.toSubgroup f := by
    intro h₁ h₁m h₂ h₂m g
    have h₁K := (hLsub h₁m).1.2
    have h₂K := (hLsub h₂m).1.1
    have hv : π h₂ v = v := (Representation.mem_invariants _ v).mp hK₁ ⟨h₂, h₂K⟩
    have hℓ : π.dual h₁⁻¹ ℓ.val = ℓ.val :=
      (Representation.mem_invariants _ ℓ.val).mp hK₂ ⟨h₁⁻¹, K₂.inv_mem h₁K⟩
    change ℓ.val (π (h₁ * g * h₂) v) = ℓ.val (π g v)
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hv]
    conv_rhs => rw [← hℓ]
    simp only [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply]
    rw [_root_.inv_inv]
  have hdec : ∀ g₀ : G, HarishChandraSchwartz.IsRapidlyDecreasingOn (minorSphericalWeight F n)
      (matrixHeight F n) N (fun x => f (g₀ * x)) := by
    intro g₀
    let ℓ' : SmoothDual π :=
      ⟨π.dual g₀⁻¹ ℓ.val, (smoothSubrepresentation π.dual).apply_mem_toSubmodule _ ℓ.2⟩
    have h := hD F n π hπ v ℓ'
    have heq : (fun x => ℓ'.val (π x v)) = fun x => f (g₀ * x) := by
      funext x
      change (π.dual g₀⁻¹ ℓ.val) (π x v) = ℓ.val (π (g₀ * x) v)
      simp only [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
        map_mul, Module.End.mul_apply]
      rw [_root_.inv_inv]
    rw [heq] at h
    exact h
  have hφ : HasCompactSupport φ := by
    have := QuotientGroup.discreteTopology hNopen
    refine HasCompactSupport.intro' (K := {(γ : G ⧸ N)}) isCompact_singleton
      (isClosed_discrete _) fun q hq => ?_
    have hq' : q ≠ (γ : G ⧸ N) := Set.notMem_singleton_iff.mp hq
    simp only [φ, hq', ite_false]
  have hmem : fS ∈ HarishChandraSchwartz.schwartzSubmodule (minorSphericalWeight F n)
      (matrixHeight F n) :=
    HarishChandraSchwartz.levelSubmodule_le_schwartzSubmodule _ _ H
      ((translationWeights (F := F) (n := n)).mul_mem_levelSubmodule hNopen hHN hf hdec hφ)
  obtain ⟨o', ho', U, hUo, hγU, B, hB, hT⟩ := hS F n hn μ fS hmem γ hγ
  -- the orbital functions of the coefficient agree with those of `fS` on the shell of `γ`
  let o : G → G ⧸ Z → ℂ := fun x => centralOrbitalCoefficient f x
  have hoo' : ∀ x : G, determinantNorm F n x = determinantNorm F n γ → o x = o' x := by
    intro x hx
    funext q
    induction q using QuotientGroup.induction_on with
    | H g =>
      rw [ho' x g]
      change f (g * x * g⁻¹) = f (g * x * g⁻¹) * φ (g * x * g⁻¹ : G)
      have hq : ((g * x * g⁻¹ : G) : G ⧸ N) = (γ : G ⧸ N) := by
        rw [QuotientGroup.eq]
        change determinantNorm F n ((g * x * g⁻¹)⁻¹ * γ) = 1
        rw [map_mul, map_inv, map_mul, map_mul, map_inv, hx, mul_comm (determinantNorm F n g),
          mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel]
      simp only [φ, hq, ite_true, mul_one]
  let U' : Set G := U ∩ {x | determinantNorm F n x = determinantNorm F n γ}
  have hU'o : IsOpen U' :=
    hUo.inter ((determinantNorm_isLocallyConstant F n).isOpen_fiber _)
  have hγU' : γ ∈ U' := ⟨hγU, rfl⟩
  refine ⟨o, fun x g => rfl, U', hU'o, hγU', B, fun x hx => ?_, ?_⟩
  · rw [hoo' x hx.2]
    exact hB x hx.1
  · have heq : (fun x => ∫ q, o' x q ∂μ) =ᶠ[𝓝 γ] fun x => ∫ q, o x q ∂μ :=
      Filter.eventually_of_mem (hU'o.mem_nhds hγU') fun x hx => by
        show ∫ q, o' x q ∂μ = ∫ q, o x q ∂μ
        rw [hoo' x hx.2]
    rw [hoo' γ rfl]
    exact hT.congr' heq

end Langlands.BaseChange
