import Langlands.Automorphic.Unramified.RestrictedCyclicWeakBaseChangeSupercuspidalStatement
import Langlands.Automorphic.Unramified.CyclicInductionSupercuspidalReduction
import Langlands.Automorphic.CuspidalAllLocalIrreduciblePresentationProof
import Langlands.Automorphic.CuspidalPresentationUniverse
import Langlands.Global.AdelicFunctoriality.UniquePlaceTensor
import Langlands.TraceFormula.CyclicBaseChangeEllipticTraceIdentityUniverse
import Langlands.BaseChange.EllipticTraceIdentityLocalDescent

/-!
# Restricted supercuspidal descent from the elliptic twisted trace identity

The restricted supercuspidal descent `RestrictedCyclicWeakBaseChangeSupercuspidalStatement`
and its totally complex form follow from two statements taken as hypotheses.

* the elliptic twisted trace identity at a non-split place,
  `TraceFormula.CyclicBaseChangeEllipticTraceIdentityStatement`.
* the local descent of σ-stable supercuspidal representations,
  `BaseChange.CuspidalSigmaLiftExistenceStatement` (Henniart–Lemaire 2011, II.4.12, Remarque).

The proof transports the global identity to the completion `E_w` through the isomorphism
`F_v ⊗_F E ≃ E_w` given by the Library's `finiteTensorMap` at the unique place `w` above `v`
(`uniquePlaceTensorEquiv`), and the local step is
`BaseChange.isSupercuspidal_of_ellipticTwistedTraceIdentity`. See the paired Markdown.
-/

noncomputable section

universe uF uE uV uW

set_option autoImplicit false

namespace Langlands.Automorphic.Unramified

open NumberField IsDedekindDomain
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic.CuspidalOperatorRealization
open Langlands.BaseChange
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

local instance restrictedRationalAddCommGroup (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (Langlands.Automorphic.RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
local instance restrictedContinuousAddCommGroup (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (Langlands.Automorphic.ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance restrictedSmoothAddCommGroup (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (Langlands.Automorphic.FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance restrictedFormsAddCommGroup (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (Langlands.Automorphic.AutomorphicForms F n) :=
  Submodule.addCommGroup _
local instance restrictedLocalSpaceAddCommGroup {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {v : Langlands.Global.FinitePlace F} (A : LocalRealization F n v) :
    AddCommGroup A.Space :=
  Submodule.addCommGroup _

set_option maxHeartbeats 1600000 in
/-- B5r from the elliptic twisted trace identity at a non-split place
(`TraceFormula.CyclicBaseChangeEllipticTraceIdentityStatement`), the local descent of
σ-stable supercuspidal representations (Henniart–Lemaire II.4.12, Remarque), and the
Library's elliptic trace rigidity theorem. -/
theorem restrictedCyclicWeakBaseChangeSupercuspidal_of_ellipticTraceIdentity
    (hIdentity : TraceFormula.CyclicBaseChangeEllipticTraceIdentityStatement.{uF, uE, uV, uW})
    (hExist : CuspidalSigmaLiftExistenceStatement.{uF, uE, uF, uE}) :
    RestrictedCyclicWeakBaseChangeSupercuspidalStatement.{uF, uE, uV, uW} := by
  intro F E _ _ _ _ _ _ _ _ _ hprime v w hw v' w' hvv' hw' r S T P hunit hPw hPw' hBC
  -- A generator of the Galois group of prime order.
  have hcard : Nat.card (E ≃ₐ[F] E) = Module.finrank F E := IsGalois.card_aut_eq_finrank F E
  have : Fact (Module.finrank F E).Prime := ⟨hprime⟩
  have : Nontrivial (E ≃ₐ[F] E) := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcard]
    exact hprime.one_lt
  obtain ⟨σ, hσ⟩ := exists_ne (1 : E ≃ₐ[F] E)
  have hgen : ∀ τ : E ≃ₐ[F] E, τ ∈ Subgroup.zpowers σ := fun τ =>
    mem_zpowers_of_prime_card hcard hσ
  have hcyc : BaseChange.IsCyclicAlgebra σ (Module.finrank F E) :=
    BaseChange.isCyclicAlgebra_of_galois_generator σ hgen
  -- A presentation of `S` with irreducible admissible local components, at universe `uV`.
  obtain ⟨s, t, hs, -, -⟩ := id hBC
  obtain ⟨PS, -⟩ := (IsoClass.hasSpectralSystem_iff S s).mp hs
  obtain ⟨Q₀, hQ₀⟩ := cuspidalAllLocalIrreduciblePresentationExistence F r S PS
  obtain ⟨D, hD⟩ : ∃ D : CuspidalSpectralPresentation.{uF, uV} S,
      ∀ q, (D.localComponent q).IsIrreducible ∧ (D.localComponent q).IsAdmissible :=
    Q₀.exists_small hQ₀
  -- The elliptic twisted trace identity at `v`.
  have hGlobal := hIdentity F E σ (Module.finrank F E) hprime hcyc v w hw v' w' hvv' hw' r S T P
    hunit hPw hPw' hBC D (hD v).1 (hD v).2
  obtain ⟨hπ, htrace⟩ := hGlobal
  -- Local data at `v`.
  let : ValuativeRel (v.adicCompletion F) := (CompletionPadic.topologicalData v).valuativeRel
  have : IsNonarchimedeanLocalField (v.adicCompletion F) :=
    (CompletionPadic.topologicalData v).localField
  have : CharZero (v.adicCompletion F) :=
    charZero_of_injective_algebraMap (algebraMap F (v.adicCompletion F)).injective
  have := isModuleTopology_adicCompletion w
  let : TopologicalSpace (v.adicCompletion F ⊗[F] E) :=
    moduleTopology (v.adicCompletion F) (v.adicCompletion F ⊗[F] E)
  have : IsModuleTopology (v.adicCompletion F) (v.adicCompletion F ⊗[F] E) := ⟨rfl⟩
  have : IsTopologicalRing (v.adicCompletion F ⊗[F] E) :=
    IsModuleTopology.isTopologicalRing (v.adicCompletion F) _
  have := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion F) (r + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion F) (r + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion F) (r + 1)
  have := generalLinear_t2Space_of_finite (v.adicCompletion F)
    (v.adicCompletion F ⊗[F] E) (r + 1)
  have := generalLinear_locallyCompactSpace_of_finite (v.adicCompletion F)
    (v.adicCompletion F ⊗[F] E) (r + 1)
  have := generalLinear_totallyDisconnectedSpace_of_finite (v.adicCompletion F)
    (v.adicCompletion F ⊗[F] E) (r + 1)
  let σw := uniquePlaceCompletionAutEquiv w hw σ
  have hcycw : IsCyclicAlgebra σw (Module.finrank F E) :=
    Unramified.isCyclicAlgebra_uniquePlace w hw σ hgen
  have : Module.Finite (v.adicCompletion F) (w.1.adicCompletion E) := hcycw.1
  have := generalLinear_t2Space_of_finite (v.adicCompletion F) (w.1.adicCompletion E) (r + 1)
  have := generalLinear_locallyCompactSpace_of_finite (v.adicCompletion F)
    (w.1.adicCompletion E) (r + 1)
  have := generalLinear_totallyDisconnectedSpace_of_finite (v.adicCompletion F)
    (w.1.adicCompletion E) (r + 1)
  -- Move the trace identity from the completed tensor product to the completion at `w`.
  let σv : (v.adicCompletion F ⊗[F] E) ≃ₐ[v.adicCompletion F] (v.adicCompletion F ⊗[F] E) :=
    Algebra.TensorProduct.congr AlgEquiv.refl σ
  let ε := uniquePlaceTensorEquiv w hw
  have hε : Continuous ε := continuous_uniquePlaceTensorEquiv w hw
  have hε' : Continuous ε.symm := continuous_uniquePlaceTensorEquiv_symm w hw
  have hσ : ∀ x, ε.symm (σw x) = σv (ε.symm x) := by
    intro x
    apply ε.injective
    change ε (ε.symm (σw x)) = ε (σv (ε.symm x))
    rw [uniquePlaceTensorEquiv_congr w hw σ (ε.symm x), ε.apply_symm_apply, ε.apply_symm_apply]
  let π := (D.localComponent v).representation
  let τ := (P.localComponent w.1).representation
  let ψ := TraceFormula.tensorComponentMap (r + 1) v w
  let κ := generalLinearRingEquiv (n := r + 1) ε.symm.toRingEquiv hε' hε
  have hψ (g : GeneralLinear (r + 1) (w.1.adicCompletion E)) : ψ (κ g) = g := by
    exact Matrix.GeneralLinearGroup.ext fun i j => ε.apply_symm_apply (g i j)
  let B : τ.Equiv ((τ.comp ψ).comp κ.toMonoidHom) :=
    Representation.Equiv.mk (LinearEquiv.refl ℂ _) (fun g => by
      apply LinearMap.ext
      intro x
      change τ g x = τ (ψ (κ g)) x
      rw [hψ g])
  have hid : HasEllipticTraceIdentity σv (Module.finrank F E) π hπ (τ.comp ψ) := htrace
  have hidw : HasEllipticTraceIdentity σw (Module.finrank F E) π hπ τ :=
    ellipticTraceIdentity_transport ε.symm hε' hε hσ
      (continuous_algebraMap _ _) (continuous_algebraMap _ _) π hπ τ (τ.comp ψ) B hid
  have hτ := (LocalRealization.isSupercuspidal_iff_representation (P.localComponent w.1)).mp hPw
  have hsc : GeneralLinear.IsSupercuspidal π :=
    isSupercuspidal_of_ellipticTwistedTraceIdentity hExist σw (Module.finrank F E) hcycw
      (Nat.succ_pos r) π hπ (hD v).1 τ hτ.2 hτ.1 hidw
  exact (IsoClass.hasSupercuspidalComponent_iff S v).mpr
    ⟨D, (LocalRealization.isSupercuspidal_iff_representation (D.localComponent v)).mpr
      ⟨(hD v).1, hsc⟩⟩

/-- The totally complex form of B5r from the same two hypotheses. -/
theorem restrictedCyclicWeakBaseChangeSupercuspidalTC_of_ellipticTraceIdentity
    (hIdentity : TraceFormula.CyclicBaseChangeEllipticTraceIdentityStatement.{uF, uE, uV, uW})
    (hExist : CuspidalSigmaLiftExistenceStatement.{uF, uE, uF, uE}) :
    RestrictedCyclicWeakBaseChangeSupercuspidalTCStatement.{uF, uE, uV, uW} := by
  intro F E _ _ _ _ _ _ _ _ _
  have : IsUnramifiedAtInfinitePlaces F E :=
    ⟨fun _ => NumberField.InfinitePlace.isUnramified_iff.mpr
      (Or.inr (NumberField.IsTotallyComplex.isComplex _))⟩
  exact restrictedCyclicWeakBaseChangeSupercuspidal_of_ellipticTraceIdentity hIdentity hExist F E

end Langlands.Automorphic.Unramified
