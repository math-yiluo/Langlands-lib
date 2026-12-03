import Langlands.Automorphic.SplitSimpleAlgebraGammaLevelStatement
import Langlands.Automorphic.SplitGammaCoefficientComparison
import Langlands.Automorphic.SplitMatrixGammaOrder
import Langlands.Automorphic.SplitMatrixFixedVectors
import Langlands.Representation.GodementJacquet.SubquotientCoefficientInclusionProof

/-! # The uniform fixed-vector bound for a single split-algebra gamma factor -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Langlands.Automorphic.DivisionHeckeClass

open MeasureTheory HarmonicAnalysis GodementJacquet RankinSelberg LocalFactor Conductor
open GeneralLinear SplitGamma SplitMatrixGamma
open scoped BigOperators

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)

local notation "T" => F.canonicalTopologicalData
local instance splitLevelTopologicalSpace : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance splitLevelValuativeRel : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance splitLevelIsNonarchimedeanLocalField : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
local instance splitLevelMeasurableSpace : MeasurableSpace F.Carrier := borel _
local instance splitLevelBorelSpace : BorelSpace F.Carrier := ⟨rfl⟩
local instance splitLevelGLTopologicalGroup (n : ℕ) : IsTopologicalGroup (Langlands.GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearTopologicalGroup n

namespace SplitMatrixGamma

private theorem hasData_supercuspidal
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : PadicAbelian.SelfDualHaar T ψ) {r : ℕ}
    (A : SmoothRep.{0, 0, 0} ℂ (Langlands.GeneralLinear (r + 1) F.Carrier))
    (hIrr : A.IsIrreducible) (hSc : IsSupercuspidal A.representation) :
    GodementJacquet.Padic.HasNormalizedMatrixFunctionalEquationData F ψ ν.val
      A.representation := by
  cases r with
  | zero =>
    exact tateMatrixFunctionalEquation.{0, 0} p F ψ ν.val ν.property A A.representation hSc.1 hIrr
  | succ t =>
    obtain ⟨c, m, h⟩ :=
      supercuspidalMatrixFunctionalEquation.{0, 0} p F ψ ν.val ν.property t
        A A.representation hSc hIrr
    exact ⟨1, 1, c, m, h⟩

private theorem biSmoothMatrixCoefficients_le_of_injective {k : ℕ}
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ (Langlands.GeneralLinear (k + 1) F.Carrier) V}
    {τ : Representation ℂ (Langlands.GeneralLinear (k + 1) F.Carrier) W}
    (j : σ.IntertwiningMap τ) (hj : Function.Injective j) (hτ : IsSmooth τ) :
    biSmoothMatrixCoefficients σ ≤ biSmoothMatrixCoefficients τ := by
  let jR : σ.IntertwiningMap j.range.toRepresentation :=
    { toLinearMap := j.toLinearMap.rangeRestrict
      isIntertwining' g := by
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        exact congrArg (fun f : V →ₗ[ℂ] W => f v) (j.isIntertwining' g) }
  have hbij : Function.Bijective jR := by
    constructor
    · intro v w h
      exact hj (congrArg Subtype.val h)
    · rintro ⟨w, v, rfl⟩
      exact ⟨v, rfl⟩
  let e := jR.ofBijective hbij
  exact GodementJacquet.Padic.subquotientCoefficientInclusion.{0, 0, 0} p F k
    W V τ σ hτ j.range e.symm.toIntertwiningMap e.symm.surjective

section SplitAlgebra

variable {k : ℕ} {B : Type} [Ring B] [Algebra F.Carrier B] [TopologicalSpace B]
  [IsModuleTopology F.Carrier B] [IsTopologicalAddGroup B] [MeasurableSpace B] [BorelSpace B]

/-- The sum of the inducing block conductors is bounded by the gamma order
after the additive-character shift. Every positive principal level at least
this sum gives a fixed vector in the original representation. -/
private theorem exists_splitLevel
    (e : B ≃ₐ[F.Carrier] Matrix (Fin (k + 1)) (Fin (k + 1)) F.Carrier)
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : PadicAbelian.SelfDualHaar T ψ)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ Bˣ V) (ha : IsAdmissible π) (hi : π.IsIrreducible)
    (f : B → ℂ) (hfπ : (fun u : Bˣ => f u) ∈ biSmoothMatrixCoefficients π)
    (hf : ∀ x, ¬ IsUnit x → f x = 0) (hf₀ : f ≠ 0)
    (meas : Measure B) [meas.IsAddHaarMeasure] (gam : RatFunc ℂ) (hgam₀ : gam ≠ 0)
    (hgam : IsSimpleGammaFactor (T).residueCardinality (T).normalizedAbs
      (k + 1) ψ meas {f} gam) :
    ∃ a : ℕ, (a : ℤ) + ((k + 1 : ℕ) : ℤ) * (T).additiveConductor ψ ≤ orderAtZero gam ∧
      ∀ b : ℕ, 0 < b → a ≤ b →
        ∃ v : V, v ≠ 0 ∧ ∀ g ∈ principalLevelSubgroup F.Carrier k b,
          π (splitUnitsEquiv F e g) v = v := by
  classical
  let φ := splitUnitsEquiv F e
  let ρ : Representation ℂ (Langlands.GeneralLinear (k + 1) F.Carrier) V :=
    π.comp φ.toMonoidHom
  have haρ : IsAdmissible ρ := isAdmissible_comp_continuousMulEquiv π φ ha
  have hiρ : ρ.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff π φ).mpr hi
  have : Nontrivial V := by
    let := hiρ
    exact IsSimpleModule.nontrivial
      (MonoidAlgebra ℂ (Langlands.GeneralLinear (k + 1) F.Carrier)) ρ.asModule
  let πs : SmoothRep.{0, 0, 0} ℂ (Langlands.GeneralLinear (k + 1) F.Carrier) :=
    SmoothRep.of ρ haρ.1
  obtain ⟨⟨l, size, pos, total⟩, C, j, hj⟩ :=
    Classification.irreducible_supercuspidalProduct_embedding.{0, 0, 0}
      F T (k + 1) (Nat.succ_pos k) πs hiρ
  obtain ⟨r, hr⟩ : ∃ r : Fin l → ℕ, size = fun i => r i + 1 := by
    refine ⟨fun i => size i - 1, funext fun i => ?_⟩
    change size i = size i - 1 + 1
    have := pos i
    omega
  subst size
  let shape := succBlockShape r total
  let A (i : Fin l) := (C i).obj
  have hIrr (i : Fin l) : (A i).IsIrreducible := (C i).property.1
  have hSc (i : Fin l) : IsSupercuspidal (A i).representation := (C i).property.2
  have hAdm (i : Fin l) : (A i).IsAdmissible := (C i).property.2.1
  choose ω hω using fun i => HighlyRamified.exists_quasicharacter_hasGLCentralCharacter F ψ
    (A i).representation (SupercuspidalLFactorCharacterization.isGeneric_of_isSupercuspidal
      F ψ (r i) (A i) (hIrr i) (hSc i))
  obtain ⟨P, D, c, m, hdata⟩ :=
    finiteProductMatrixFunctionalEquation p F (k + 1) (Nat.succ_pos k) shape
      A hAdm ψ ν.val ν.property ω hω
      (fun i => hasData_supercuspidal F ψ ν (A i) (hIrr i) (hSc i))
  let τ := F.canonicalNormalizedProductInduced shape (fun i => (A i).representation)
  have hsmooth : IsSmooth τ := (((T).normalizedProductInductionFunctor shape).obj A).isSmooth
  have hj₀ : j ≠ 0 := by
    intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (hj (by simp [h]))
  have hfρ : (fun g : Langlands.GeneralLinear (k + 1) F.Carrier => f (e.symm g.val)) ∈
      biSmoothMatrixCoefficients ρ :=
    map_biSmoothMatrixCoefficients_le π φ.toMonoidHom φ.continuous ⟨_, hfπ, rfl⟩
  have hfτ := biSmoothMatrixCoefficients_le_of_injective F j hj hsmooth hfρ
  have hnz : ∃ g : Langlands.GeneralLinear (k + 1) F.Carrier, f (e.symm g.val) ≠ 0 := by
    obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
      by_contra! h
      exact hf₀ (funext h)
    obtain ⟨u, rfl⟩ : IsUnit x := not_not.mp fun h => hx (hf x h)
    obtain ⟨g, rfl⟩ := φ.surjective u
    exact ⟨g, hx⟩
  have horder := orderAtZero_of_singletonGamma F ν.val e τ ψ hdata meas f
    hf hfτ hnz gam hgam₀ hgam
  obtain ⟨a, hLevel, hBound⟩ :=
    exists_blockLevels_le_gammaOrder F k l r total A hIrr hSc ψ ν hdata
  refine ⟨∑ i, a i, ?_, ?_⟩
  · rw [Nat.cast_sum, horder]
    exact hBound
  · intro b hb hAb
    have hBlock (i : Fin l) : a i ≤ b :=
      (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => Nat.zero_le (a j))
        (Finset.mem_univ i)).trans hAb
    exact exists_fixed_of_embedding F total A hIrr hAdm ρ haρ.1 j hj₀ hb
      (fun i => hLevel i b (hBlock i))

end SplitAlgebra
end SplitMatrixGamma

/-- **Uniform split-algebra level from a singleton gamma factor.** The lower
bound is the rank times the additive conductor. The common subgroup is the
transport of a positive principal congruence subgroup of the matrix group. -/
theorem splitSimpleAlgebraGammaLevel : SplitSimpleAlgebraGammaLevelStatement := by
  intro p _ F TF
  obtain rfl := PadicField.TopologicalData.eq_canonicalTopologicalData TF
  intro n B _ _ _ _ hSimple _ hSplit ψ
  obtain ⟨e⟩ := hSplit
  let : TopologicalSpace B := moduleTopology F.Carrier B
  let : MeasurableSpace B := borel B
  have : IsModuleTopology F.Carrier B := ⟨rfl⟩
  have : BorelSpace B := ⟨rfl⟩
  have : IsTopologicalAddGroup B := IsModuleTopology.isTopologicalAddGroup F.Carrier B
  cases n with
  | zero =>
    exfalso
    let : IsSimpleRing B := hSimple
    exact not_subsingleton B e.toEquiv.subsingleton
  | succ k =>
  obtain ⟨_, hsdex⟩ := HarmonicAnalysis.padicSelfDualMeasureExists F F.canonicalTopologicalData
  obtain ⟨μ, hμ⟩ := hsdex ψ
  let ν : PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ := ⟨μ, hμ⟩
  let c : ℤ := ((k + 1 : ℕ) : ℤ) * F.canonicalTopologicalData.additiveConductor ψ
  refine ⟨⟨c, ?_⟩, ?_⟩
  · intro V _ _ π ha hi f hfπ hf hf₀ meas gam hmeas hgam₀ hgam
    let := hmeas
    obtain ⟨a, hBound, -⟩ := exists_splitLevel F e ψ ν π ha hi f hfπ hf hf₀ meas gam hgam₀ hgam
    change (a : ℤ) + c ≤ orderAtZero gam at hBound
    omega
  · intro N
    let b := max 1 (N - c).toNat
    let K := principalLevelOpenSubgroup F.Carrier k b
    let φ := splitUnitsEquiv F e
    let U := K.toSubgroup.comap φ.symm.toMonoidHom
    refine ⟨U, K.isOpen.preimage φ.symm.continuous, ?_⟩
    intro V _ _ π ha hi f hfπ hf hf₀ meas gam hmeas hgam₀ hgam hN
    let := hmeas
    obtain ⟨a, hBound, hLevel⟩ :=
      exists_splitLevel F e ψ ν π ha hi f hfπ hf hf₀ meas gam hgam₀ hgam
    change (a : ℤ) + c ≤ orderAtZero gam at hBound
    have hab : a ≤ b := by
      apply le_trans _ (le_max_right 1 _)
      omega
    have hb : 0 < b := Nat.zero_lt_one.trans_le (le_max_left 1 _)
    obtain ⟨v, hv, hfix⟩ := hLevel b hb hab
    refine ⟨v, hv, fun u hu => ?_⟩
    have h := hfix (φ.symm u) hu
    change π (φ (φ.symm u)) v = v at h
    simpa only [φ.apply_symm_apply] using h

end Langlands.Automorphic.DivisionHeckeClass
