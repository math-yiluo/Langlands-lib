import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationReductionStatement
import Langlands.Representation.RealReductive.CompactFiniteDimensionalUnitary
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.IrreducibleGKFiniteGeneration
import Langlands.Representation.RealReductive.JointInvariantQuotient
import Langlands.Representation.RealReductive.MinimalParabolicZeroLeviCompact
import Langlands.Representation.RealReductive.NilradicalQuotientAction

/-! # The algebraic subrepresentation theorem from its three inputs

For a minimal parabolic pair `P = M A N` and an irreducible `(𝔤_ℂ, K)`-module `X` with an
infinitesimal character, the finite-dimensional nonzero quotient `X ⧸ 𝔫_ℂ X` carries commuting
actions of `M` and `𝔞`. An irreducible quotient for `M`, on which `𝔞` acts by a character, gives
the inducing data of a minimal principal series, and Frobenius reciprocity gives a nonzero, hence
injective, intertwiner from `X` into its Harish-Chandra module.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory
open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace

universe u v w w'

/-- A map into a finite-dimensional complex normed space is continuous when all of its linear
coordinates are continuous. -/
theorem continuous_of_forall_linearMap_comp {T E : Type*} [TopologicalSpace T]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {f : T → E}
    (hf : ∀ ℓ : E →ₗ[ℂ] ℂ, Continuous fun t => ℓ (f t)) : Continuous f := by
  let b := Module.finBasis ℂ E
  have h : ∀ t, f t = b.equivFunL.symm (fun i => b.coord i (f t)) := fun t => by
    conv_lhs => rw [← b.equivFunL.symm_apply_apply (f t)]
    rfl
  rw [show f = fun t => b.equivFunL.symm (fun i => b.coord i (f t)) from funext h]
  exact b.equivFunL.symm.continuous.comp (continuous_pi fun i => hf (b.coord i))

/-- The action of a monoid on the quotient by an invariant subspace. -/
def quotientEndHom {M Q : Type*} [Monoid M] [AddCommGroup Q] [Module ℂ Q]
    (B : M →* Module.End ℂ Q) (U : Submodule ℂ Q) (hU : ∀ m, ∀ q ∈ U, B m q ∈ U) :
    M →* Module.End ℂ (Q ⧸ U) where
  toFun m := U.mapQ U (B m) (hU m)
  map_one' := by
    ext q
    simp
  map_mul' m m' := by
    ext q
    simp

@[simp] theorem quotientEndHom_mk {M Q : Type*} [Monoid M] [AddCommGroup Q] [Module ℂ Q]
    (B : M →* Module.End ℂ Q) (U : Submodule ℂ Q) (hU : ∀ m, ∀ q ∈ U, B m q ∈ U) (m : M)
    (q : Q) :
    quotientEndHom B U hU m (Submodule.Quotient.mk q) = Submodule.Quotient.mk (B m q) :=
  rfl

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace ParabolicPair

variable (P : ParabolicPair R) (hP : P.IsMinimal)

/-- The inclusion `M → K` for a minimal pair. -/
def zeroLeviToCompact : P.zeroLeviSubgroup →* R.maximalCompact :=
  Subgroup.inclusion fun _ hm => P.mem_maximalCompact_of_mem_zeroLeviSubgroup hP hm

@[simp] theorem coe_zeroLeviToCompact (m : P.zeroLeviSubgroup) :
    ((P.zeroLeviToCompact hP m : R.maximalCompact) : G) = m :=
  rfl

theorem continuous_zeroLeviToCompact : Continuous (P.zeroLeviToCompact hP) :=
  continuous_induced_rng.2 continuous_subtype_val

theorem zeroLeviToCompact_mem_leviSubgroup (m : P.zeroLeviSubgroup) :
    ((P.zeroLeviToCompact hP m : R.maximalCompact) : G) ∈ P.leviSubgroup :=
  m.2.fst

end ParabolicPair

namespace GKModule

variable (P : ParabolicPair R) (hP : P.IsMinimal) (X : GKModule.{u, v, w} R)

/-- The action of `M` on `X ⧸ 𝔫_ℂ X`, for a minimal pair. -/
def nilradicalQuotientZeroLevi :
    P.zeroLeviSubgroup →* Module.End ℂ (X.Space ⧸ X.nilradicalPower P 1) :=
  quotientEndHom (X.compactAction.comp (P.zeroLeviToCompact hP)) (X.nilradicalPower P 1)
    fun m _ hx =>
      X.compactAction_mem_nilradicalPower_one P (P.zeroLeviToCompact_mem_leviSubgroup hP m) hx

theorem nilradicalQuotientZeroLevi_mk (m : P.zeroLeviSubgroup) (x : X.Space) :
    X.nilradicalQuotientZeroLevi P hP m (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (X.compactAction (P.zeroLeviToCompact hP m) x) :=
  rfl

/-- The action of `H ∈ 𝔞` on `X ⧸ 𝔫_ℂ X`. -/
def nilradicalQuotientSplit (H : P.splitPart) :
    Module.End ℂ (X.Space ⧸ X.nilradicalPower P 1) :=
  (X.nilradicalPower P 1).mapQ (X.nilradicalPower P 1)
    (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (⟨(H : 𝔸), P.splitPart_le H.2⟩ : R.lieAlgebra)))
    fun _ hx => X.lieAction_splitPart_mem_nilradicalPower_one P H hx

theorem nilradicalQuotientSplit_mk (H : P.splitPart) (x : X.Space) :
    X.nilradicalQuotientSplit P H (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (⟨(H : 𝔸), P.splitPart_le H.2⟩ : R.lieAlgebra)) x) :=
  rfl

theorem nilradicalQuotientSplit_add (H H' : P.splitPart) :
    X.nilradicalQuotientSplit P (H + H') =
      X.nilradicalQuotientSplit P H + X.nilradicalQuotientSplit P H' := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
  have e : (⟨((H + H' : P.splitPart) : 𝔸), P.splitPart_le (H + H').2⟩ : R.lieAlgebra) =
      ⟨(H : 𝔸), P.splitPart_le H.2⟩ + ⟨(H' : 𝔸), P.splitPart_le H'.2⟩ := rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.add_apply, Submodule.mkQ_apply,
    nilradicalQuotientSplit_mk, nilradicalQuotientSplit_mk, nilradicalQuotientSplit_mk,
    ← Submodule.Quotient.mk_add, e, TensorProduct.tmul_add, map_add, LinearMap.add_apply]

theorem nilradicalQuotientSplit_smul (r : ℝ) (H : P.splitPart) :
    X.nilradicalQuotientSplit P (r • H) = (r : ℂ) • X.nilradicalQuotientSplit P H := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
  have e : ((1 : ℂ) ⊗ₜ[ℝ]
      (⟨((r • H : P.splitPart) : 𝔸), P.splitPart_le (r • H).2⟩ : R.lieAlgebra) :
        R.complexLieAlgebra) =
      (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] (⟨(H : 𝔸), P.splitPart_le H.2⟩ : R.lieAlgebra)) := by
    show (1 : ℂ) ⊗ₜ[ℝ] (r • (⟨(H : 𝔸), P.splitPart_le H.2⟩ : R.lieAlgebra)) = _
    rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Complex.real_smul, smul_eq_mul,
      mul_one]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, Submodule.mkQ_apply,
    nilradicalQuotientSplit_mk, nilradicalQuotientSplit_mk, e, map_smul, LinearMap.smul_apply,
    Submodule.Quotient.mk_smul]

theorem commute_nilradicalQuotientSplit_zeroLevi (H : P.splitPart) (m : P.zeroLeviSubgroup) :
    Commute (X.nilradicalQuotientSplit P H) (X.nilradicalQuotientZeroLevi P hP m) := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Module.End.mul_apply, Module.End.mul_apply,
    Submodule.mkQ_apply, nilradicalQuotientSplit_mk, nilradicalQuotientZeroLevi_mk,
    nilradicalQuotientZeroLevi_mk, nilradicalQuotientSplit_mk,
    X.compactAction_lieAction_splitPart P (P.zeroLeviToCompact_mem_leviSubgroup hP m)]

theorem commute_nilradicalQuotientSplit (H H' : P.splitPart) :
    Commute (X.nilradicalQuotientSplit P H) (X.nilradicalQuotientSplit P H') := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Module.End.mul_apply, Module.End.mul_apply,
    Submodule.mkQ_apply, nilradicalQuotientSplit_mk, nilradicalQuotientSplit_mk,
    nilradicalQuotientSplit_mk, nilradicalQuotientSplit_mk, X.lieAction_splitPart_comm P]

/-- **An irreducible quotient of `X ⧸ 𝔫_ℂ X` with a character of `𝔞`.** For a minimal pair and
a finite-dimensional nonzero `X ⧸ 𝔫_ℂ X`, there is a proper `M`-invariant subspace `U` maximal
among proper `M`-invariant subspaces, and a real-linear `μ : 𝔞 → ℂ` such that `H ∈ 𝔞` acts on the
quotient by `U` as the scalar `μ(H)`. -/
theorem exists_maximal_nilradicalQuotient
    [FiniteDimensional ℂ (X.Space ⧸ X.nilradicalPower P 1)]
    (hN : X.nilradicalPower P 1 ≠ ⊤) :
    ∃ (U : Submodule ℂ (X.Space ⧸ X.nilradicalPower P 1)) (μ : P.splitPart →ₗ[ℝ] ℂ),
      U ≠ ⊤ ∧ (∀ m, ∀ q ∈ U, X.nilradicalQuotientZeroLevi P hP m q ∈ U) ∧
      (∀ W : Submodule ℂ (X.Space ⧸ X.nilradicalPower P 1), U ≤ W →
        (∀ m, ∀ q ∈ W, X.nilradicalQuotientZeroLevi P hP m q ∈ W) → W = U ∨ W = ⊤) ∧
      ∀ H q, X.nilradicalQuotientSplit P H q - μ H • q ∈ U := by
  classical
  have : Nontrivial (X.Space ⧸ X.nilradicalPower P 1) :=
    Submodule.Quotient.nontrivial_iff.mpr hN
  let S : Set (Module.End ℂ (X.Space ⧸ X.nilradicalPower P 1)) :=
    Set.range (X.nilradicalQuotientZeroLevi P hP) ∪ Set.range (X.nilradicalQuotientSplit P)
  obtain ⟨U, hU, hUinv, hUmax⟩ := exists_maximal_invariant_submodule S
  have hcomm : ∀ H, ∀ T ∈ S, Commute (X.nilradicalQuotientSplit P H) T := by
    rintro H T (⟨m, rfl⟩ | ⟨H', rfl⟩)
    · exact X.commute_nilradicalQuotientSplit_zeroLevi P hP H m
    · exact X.commute_nilradicalQuotientSplit P H H'
  have hscalar : ∀ H, ∃ c : ℂ, ∀ q, X.nilradicalQuotientSplit P H q - c • q ∈ U := fun H =>
    exists_smul_sub_mem_of_maximal_invariant S U hU hUinv hUmax _
      (hUinv _ (Or.inr ⟨H, rfl⟩)) (hcomm H)
  choose c hc using hscalar
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, q₀ ∉ U := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hU (eq_top_iff.mpr fun q _ => h q)
  have hzero : ∀ a : ℂ, a • q₀ ∈ U → a = 0 := fun a ha => by
    by_contra h
    exact hq₀ ((Submodule.smul_mem_iff U h).mp ha)
  have hadd : ∀ H H' : P.splitPart, c (H + H') = c H + c H' := by
    intro H H'
    have h := U.sub_mem (U.sub_mem (hc (H + H') q₀) (hc H q₀)) (hc H' q₀)
    rw [X.nilradicalQuotientSplit_add P, LinearMap.add_apply] at h
    have h' : (c H + c H' - c (H + H')) • q₀ ∈ U := by
      convert h using 1
      rw [sub_smul, add_smul]
      abel
    exact (sub_eq_zero.mp (hzero _ h')).symm
  have hsmul : ∀ (r : ℝ) (H : P.splitPart), c (r • H) = (r : ℂ) * c H := by
    intro r H
    have h := U.sub_mem (hc (r • H) q₀) (U.smul_mem (r : ℂ) (hc H q₀))
    rw [X.nilradicalQuotientSplit_smul P, LinearMap.smul_apply] at h
    have h' : ((r : ℂ) * c H - c (r • H)) • q₀ ∈ U := by
      convert h using 1
      rw [sub_smul, mul_smul, smul_sub]
      abel
    exact (sub_eq_zero.mp (hzero _ h')).symm
  let μ : P.splitPart →ₗ[ℝ] ℂ :=
    { toFun := c
      map_add' := hadd
      map_smul' := fun r H => by
        rw [hsmul, RingHom.id_apply, Complex.real_smul] }
  refine ⟨U, μ, hU, fun m q hq => hUinv _ (Or.inl ⟨m, rfl⟩) q hq,
    fun W hUW hW => hUmax W hUW ?_, hc⟩
  rintro T (⟨m, rfl⟩ | ⟨H, rfl⟩) q hq
  · exact hW m q hq
  · rw [← sub_add_cancel (X.nilradicalQuotientSplit P H q) (c H • q)]
    exact W.add_mem (hUW (hc H q)) (W.smul_mem _ hq)

/-- **The embedding from an irreducible quotient of `X ⧸ 𝔫_ℂ X`.** Given `U` and `μ` as in
`exists_maximal_nilradicalQuotient`, the quotient of `X ⧸ 𝔫_ℂ X` by `U` is a unitarizable
irreducible representation `σ` of `M`; with `ν = μ - ρ`, Frobenius reciprocity applied to the
projection `X → σ` gives an intertwiner into the Harish-Chandra module of the principal series of
`(σ, ν)` that is nonzero, hence injective when `X` is irreducible. -/
theorem exists_injective_intertwiner_of_maximal
    (hFrob : MinimalPrincipalSeriesFrobeniusStatement.{u, v, w, w'}) (hX : X.IsIrreducible)
    [FiniteDimensional ℂ (X.Space ⧸ X.nilradicalPower P 1)]
    (U : Submodule ℂ (X.Space ⧸ X.nilradicalPower P 1)) (μ : P.splitPart →ₗ[ℝ] ℂ)
    (hU : U ≠ ⊤) (hUinv : ∀ m, ∀ q ∈ U, X.nilradicalQuotientZeroLevi P hP m q ∈ U)
    (hUmax : ∀ W : Submodule ℂ (X.Space ⧸ X.nilradicalPower P 1), U ≤ W →
      (∀ m, ∀ q ∈ W, X.nilradicalQuotientZeroLevi P hP m q ∈ W) → W = U ∨ W = ⊤)
    (hμ : ∀ H q, X.nilradicalQuotientSplit P H q - μ H • q ∈ U) :
    ∃ (d : MinimalPrincipalSeriesData.{u, v, w'} P) (Y : d.HarishChandraModule)
      (f : X.Space →ₗ[ℂ] Y.toGKModule.Space),
      X.IsIntertwiner Y.toGKModule f ∧ Function.Injective f := by
  classical
  have : CompactSpace P.zeroLeviSubgroup := P.compactSpace_zeroLeviSubgroup hP
  have : Nontrivial ((X.Space ⧸ X.nilradicalPower P 1) ⧸ U) :=
    Submodule.Quotient.nontrivial_iff.mpr hU
  let A : P.zeroLeviSubgroup →* Module.End ℂ ((X.Space ⧸ X.nilradicalPower P 1) ⧸ U) :=
    quotientEndHom (X.nilradicalQuotientZeroLevi P hP) U hUinv
  let π₀ : X.Space →ₗ[ℂ] (X.Space ⧸ X.nilradicalPower P 1) ⧸ U :=
    U.mkQ ∘ₗ (X.nilradicalPower P 1).mkQ
  have hπ₀ : Function.Surjective π₀ :=
    (Submodule.mkQ_surjective U).comp (Submodule.mkQ_surjective _)
  have hAπ : ∀ m x, A m (π₀ x) = π₀ (X.compactAction (P.zeroLeviToCompact hP m) x) :=
    fun _ _ => rfl
  have hAc : ∀ (v : (X.Space ⧸ X.nilradicalPower P 1) ⧸ U)
      (ℓ : ((X.Space ⧸ X.nilradicalPower P 1) ⧸ U) →ₗ[ℂ] ℂ), Continuous fun m => ℓ (A m v) := by
    intro v ℓ
    obtain ⟨x, rfl⟩ := hπ₀ v
    simp only [hAπ]
    exact (X.compatible.2.1 x (ℓ ∘ₗ π₀)).comp (P.continuous_zeroLeviToCompact hP)
  obtain ⟨σ, e, hfd, hunit, hσ⟩ :=
    exists_unitary_hilbertRepresentation_of_compact.{v, w, w'} A hAc
  have hirr : σ.IsIrreducible := by
    refine ⟨e.symm.surjective.nontrivial, fun W _ hW => ?_⟩
    let W' : Submodule ℂ (X.Space ⧸ X.nilradicalPower P 1) :=
      (W.comap e.toLinearMap).comap U.mkQ
    have hmemW' : ∀ q, q ∈ W' ↔ e (U.mkQ q) ∈ W := fun _ => Iff.rfl
    have hUW : U ≤ W' := fun q hq => by
      rw [hmemW', Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hq, map_zero]
      exact W.zero_mem
    have hW' : ∀ m, ∀ q ∈ W', X.nilradicalQuotientZeroLevi P hP m q ∈ W' := by
      intro m q hq
      rw [hmemW'] at hq ⊢
      have h : U.mkQ (X.nilradicalQuotientZeroLevi P hP m q) = A m (U.mkQ q) := rfl
      rw [h, ← hσ]
      exact hW m _ hq
    rcases hUmax W' hUW hW' with h | h
    · left
      rw [eq_bot_iff]
      intro s hs
      obtain ⟨v, rfl⟩ := e.surjective s
      obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective U v
      have hq : q ∈ U := h ▸ (hmemW' q).mpr hs
      rw [(Submodule.mkQ_apply U q), (Submodule.Quotient.mk_eq_zero U).mpr hq, map_zero]
      exact Submodule.zero_mem _
    · right
      rw [eq_top_iff]
      intro s _
      obtain ⟨v, rfl⟩ := e.surjective s
      obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective U v
      exact (hmemW' q).mp (h ▸ Submodule.mem_top)
  let ν : P.ComplexDual := μ - (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).toLinearMap ∘ₗ P.rho
  let d : MinimalPrincipalSeriesData.{u, v, w'} P := ⟨σ, ν, hirr, hunit, hfd⟩
  let Y : d.HarishChandraModule :=
    ⟨harishChandraKAction R _, harishChandraLieAction R _, isHarishChandraModuleOf_harishChandra R _⟩
  let S : X.Space →ₗ[ℂ] σ.Space := e.toLinearMap ∘ₗ π₀
  have hS : Function.Surjective S := e.surjective.comp hπ₀
  have h1 : ∀ Y' : R.lieAlgebra, (Y' : 𝔸) ∈ P.nilradical →
      ∀ x, S (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Y') x) = 0 := by
    intro Y' hY' x
    have hmem := X.lieAction_mem_nilradicalPower_one P (P.one_tmul_mem_complexNilradical hY') x
    show e (U.mkQ ((X.nilradicalPower P 1).mkQ _)) = 0
    rw [Submodule.mkQ_apply (X.nilradicalPower P 1),
      (Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero, map_zero]
  have h2 : ∀ (m : P.zeroLeviSubgroup) (hm : (m : G) ∈ R.maximalCompact) (x : X.Space),
      S (X.compactAction ⟨m, hm⟩ x) = d.inducing.action m (S x) := by
    intro m hm x
    show e (π₀ (X.compactAction (P.zeroLeviToCompact hP m) x)) = σ.action m (e (π₀ x))
    rw [hσ, hAπ]
  have h3 : ∀ (H : P.splitPart) (x : X.Space),
      S (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (⟨(H : 𝔸), P.splitPart_le H.2⟩ : R.lieAlgebra)) x) =
        (d.exponent H + (P.rho H : ℂ)) • S x := by
    intro H x
    have hν : d.exponent H + (P.rho H : ℂ) = μ H := by
      show (μ - (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).toLinearMap ∘ₗ P.rho) H + (P.rho H : ℂ) = μ H
      rw [LinearMap.sub_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
        Complex.ofRealCLM_apply, sub_add_cancel]
    rw [hν]
    show e (U.mkQ ((X.nilradicalPower P 1).mkQ _)) =
      μ H • e (U.mkQ ((X.nilradicalPower P 1).mkQ x))
    rw [← map_smul, ← map_smul]
    congr 1
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply U, Submodule.Quotient.mk_eq_zero]
    exact hμ H _
  obtain ⟨T, hT, hTae⟩ := hFrob 𝔸 G R P hP d X S h1 h2 h3 Y
  refine ⟨d, Y, T, hT, ?_⟩
  have hker : LinearMap.ker T = ⊥ ∨ LinearMap.ker T = ⊤ := by
    refine hX.2 (LinearMap.ker T) (fun k z hz => ?_) (fun Z z hz => ?_)
    · rw [LinearMap.mem_ker] at hz ⊢
      rw [hT.1, hz, map_zero]
    · rw [LinearMap.mem_ker] at hz ⊢
      rw [hT.2, hz, map_zero]
  rcases hker with h | h
  · exact LinearMap.ker_eq_bot.mp h
  · exfalso
    have : Nontrivial σ.Space := hirr.1
    obtain ⟨s, hs⟩ := exists_ne (0 : σ.Space)
    obtain ⟨x, rfl⟩ := hS s
    have hTx : T x = 0 := LinearMap.mem_ker.mp (h ▸ Submodule.mem_top)
    have hae := hTae x
    rw [hTx] at hae
    have h0 : (((0 : Y.toGKModule.Space).1.1 : Lp d.inducing.Space 2 R.maximalCompactHaar) :
        R.maximalCompact → d.inducing.Space) =ᵐ[R.maximalCompactHaar] 0 :=
      Lp.coeFn_zero _ _ _
    have hf : (fun k : R.maximalCompact => S (X.compactAction k⁻¹ x)) =ᵐ[R.maximalCompactHaar]
        fun _ => 0 := hae.symm.trans h0
    have hcont : Continuous fun k : R.maximalCompact => S (X.compactAction k⁻¹ x) :=
      continuous_of_forall_linearMap_comp fun ℓ =>
        (X.compatible.2.1 x (ℓ ∘ₗ S)).comp continuous_inv
    have h1' := congrFun ((hcont.ae_eq_iff_eq R.maximalCompactHaar continuous_const).mp hf) 1
    simp only [inv_one, map_one, Module.End.one_apply] at h1'
    exact hs h1'

end GKModule

/-- **The reduction of the algebraic subrepresentation theorem.** An irreducible `(𝔤_ℂ, K)`-module
`X` with an infinitesimal character is finitely generated, hence admissible; for a minimal pair in
inner type, `X ⧸ 𝔫_ℂ X` is finite-dimensional and nonzero, and an irreducible quotient of it with
Frobenius reciprocity embeds `X` into a minimal principal series. -/
theorem algebraicMinimalPrincipalSeriesSubrepresentationReduction :
    AlgebraicMinimalPrincipalSeriesSubrepresentationReductionStatement.{u, v, w, w'} := by
  intro hCas hAdm hFrob 𝔸 _ _ _ _ _ G _ _ _ R hR P hP X hX χ hχ
  have hfg := X.isFinitelyGenerated_of_isIrreducible hX
  have hadm := hAdm 𝔸 G R X hfg χ hχ
  have hnt : Nontrivial X.Space := hX.1
  obtain ⟨hfin, hN⟩ := hCas 𝔸 G R hR P hP X hadm hfg hnt
  obtain ⟨U, μ, hU, hUinv, hUmax, hμ⟩ := X.exists_maximal_nilradicalQuotient P hP hN
  exact X.exists_injective_intertwiner_of_maximal P hP hFrob hX U μ hU hUinv hUmax hμ

end Langlands.RealReductive

end
