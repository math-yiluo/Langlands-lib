import Langlands.Representation.Archimedean.CompactHilbertAdmissibility
import Mathlib.RepresentationTheory.Continuous.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-! # Finite vectors of compact continuous coinduction -/

set_option autoImplicit false

namespace Langlands.Archimedean

open ContRepresentation
open scoped Matrix

variable {M K V : Type*} [Group M] [TopologicalSpace M] [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  (σ : ContRepresentation ℂ M V) (φ : M →ₜ* K)

local notation "Sections" => σ.coindV φ
local notation "κ" => ContRepresentation.toMonoidHom (σ.coind φ)

omit [IsTopologicalGroup K] [CompactSpace K] in
private theorem isClosed_coindV : IsClosed (Sections : Set C(K, V)) := by
  have heq : (Sections : Set C(K, V)) =
      ⋂ (m : M) (k : K), {w : C(K, V) | w (φ m * k) = σ m (w k)} := by
    ext w
    simp
  rw [heq]
  refine isClosed_iInter fun m => isClosed_iInter fun k => isClosed_eq ?_ ?_
  · exact (ContinuousMap.evalCLM ℂ (M := V) _).continuous
  · exact (σ m).continuous.comp (ContinuousMap.evalCLM ℂ (M := V) k).continuous

/-- Right translation of continuous sections is jointly continuous. -/
theorem isContinuousRepresentation_coind : IsContinuousRepresentation κ := by
  apply continuous_induced_rng.2
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun x : (K × Sections) × K => x.1.2.val (x.2 * x.1.1))
  exact continuous_eval.comp
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
      (continuous_snd.mul (continuous_fst.comp continuous_fst)))

/-- Evaluation at the identity embeds finite-dimensional matrix intertwiners
into the space of linear maps to the inducing space. -/
theorem isAdmissibleGKModule_coind [FiniteDimensional ℂ V] :
    IsAdmissibleGKModule (linearRepresentation κ) := by
  intro d τ _
  let ev : Sections →ₗ[ℂ] V :=
    (ContinuousMap.evalCLM ℂ (M := V) 1).toLinearMap.comp (Sections).subtype
  let evalIntertwiner : gkIntertwiners (linearRepresentation κ) d τ →ₗ[ℂ]
      ((Fin d → ℂ) →ₗ[ℂ] V) := {
    toFun T := ev.comp T.val
    map_add' T U := by
      exact LinearMap.ext fun x => ev.map_add (T.val x) (U.val x)
    map_smul' c T := by
      exact LinearMap.ext fun x => ev.map_smul c (T.val x) }
  apply FiniteDimensional.of_injective evalIntertwiner
  intro T U h
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  ext k
  have atIdentity (L : gkIntertwiners (linearRepresentation κ) d τ) :
      (L.val (τ k *ᵥ x)).val 1 = (L.val x).val k := by
    have hL := congrArg (fun s : Sections => s.val 1) (L.property k x)
    change (L.val (τ k *ᵥ x)).val 1 = (L.val x).val (1 * k) at hL
    simpa only [one_mul] using hL
  exact (atIdentity T).symm.trans ((LinearMap.congr_fun h _).trans (atIdentity U))

/-- A dense continuous equivariant injection from compact coinduction with a
finite-dimensional inducing space identifies the compact-finite parts. -/
noncomputable def compactCoinducedFiniteEquiv [FiniteDimensional ℂ V]
    [MeasurableSpace K] [BorelSpace K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (β : K →* (E →L[ℂ] E)) (hβ : IsContinuousRepresentation β)
    (J : Sections →L[ℂ] E) (hJ : ∀ k s, J (κ k s) = β k (J s))
    (hinj : Function.Injective J) (hdense : DenseRange J) :
    (FiniteVectors.representation (linearRepresentation κ)).Equiv
      (FiniteVectors.representation (linearRepresentation β)) := by
  let : CompleteSpace V := FiniteDimensional.complete ℂ V
  let : CompleteSpace Sections := (isClosed_coindV σ φ).completeSpace_coe
  exact compactFiniteEquiv_of_dense κ β (isContinuousRepresentation_coind σ φ) hβ
    J hJ hinj hdense (isAdmissibleGKModule_coind σ φ)

end Langlands.Archimedean
