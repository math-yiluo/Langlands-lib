import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCompactPolynomial
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanHomAdjoint
import Langlands.Representation.Archimedean.RealGKSubmodule
import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.UnitaryAdmissibility

/-! # Annihilators on the Hom space of an irreducible unitary representation -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean Langlands.FiniteVectors Module
  _root_.Polynomial
open Langlands.Representation (HasContinuousFiniteOrbits)

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)
  (π : HilbertRepresentation.{v,b} G)

local notation "V" => HilbertSmooth R π
local notation "ι" => HilbertSmooth.derivative R π []
local notation "A" => HilbertSmooth.action R π
local notation "K" => R.maximalCompact

/-- The maximal compact action on all smooth Hilbert vectors. -/
def smoothCompactAction : Representation ℂ K (V) :=
  (A).comp (K).subtype

theorem smoothCompactAction_admissible (hadm : Langlands.Archimedean.IsAdmissible π.action K) :
    IsAdmissibleGKModule (smoothCompactAction R π) := by
  let ρ : Representation ℂ K π.Space := π.toFrechet.linearRepresentation.comp (K).subtype
  have hρ : IsAdmissibleGKModule ρ := hadm
  let L := LinearMap.intertwiningMap_of_isIntertwiningMap (smoothCompactAction R π) ρ
    (ι).toLinearMap (fun _ _ => rfl)
  exact IsAdmissibleGKModule.of_injective hρ L fun _ _ h =>
    (HilbertSmooth.toSmooth R π).injective (Subtype.ext h)

private theorem exists_nonzero_compact_finite (hirr : π.IsIrreducible) :
    ∃ u : π.Space, u ∈ kFiniteVectors π.toFrechet.linearRepresentation K ∧ u ≠ 0 := by
  have : Nontrivial π.toFrechet.Space := hirr.1
  refine Submodule.exists_mem_ne_zero_of_ne_bot
    (p := kFiniteVectors π.toFrechet.linearRepresentation K) ?_
  intro h
  have hd := topologicalClosure_inf_kFiniteVectors R π.toFrechet ⊤ isClosed_univ
    fun _ _ _ => trivial
  have hb : (⊥ : Submodule ℂ π.toFrechet.Space).topologicalClosure = ⊥ :=
    le_bot_iff.mp (Submodule.topologicalClosure_minimal _ le_rfl
      (by rw [Submodule.bot_coe]; exact isClosed_singleton))
  rw [top_inf_eq, h, hb] at hd
  exact bot_ne_top hd

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

local notation "H" => E →ₗ[ℂ] V

/-- On an irreducible unitary representation the compact polynomial theorem
applies on the maps into some nonzero smooth line. -/
theorem exists_monic_on_smooth_line (hirr : π.IsIrreducible) (hπ : π.IsUnitary)
    (ε : Representation ℂ G E)
    (hε : ∀ (e : E) (l : E →ₗ[ℂ] ℂ), Continuous fun g => l (ε g e))
    (T : End ℂ (H)) (hcomm : ∀ g f, T (ε.linHom (A) g f) = ε.linHom (A) g (T f)) :
    ∃ (p : ℂ[X]) (x : V), p.Monic ∧ ι x ≠ 0 ∧
      ∀ φ : E →ₗ[ℂ] ℂ, aeval T p (φ.smulRight x) = 0 := by
  have hadm := R.isAdmissible_of_isIrreducible_isUnitary π hirr hπ
  obtain ⟨u, hu, hne⟩ := exists_nonzero_compact_finite R π hirr
  let ρ : Representation ℂ K π.Space := π.toFrechet.linearRepresentation.comp (K).subtype
  let S := orbitSubrepresentation ρ u
  have : FiniteDimensional ℂ S.toSubmodule := hu
  have hS : HasContinuousFiniteOrbits S.toRepresentation := by
    constructor
    · intro x
      unfold IsFiniteVector
      infer_instance
    · intro x l
      apply l.continuous_of_finiteDimensional.comp
      have hc : Continuous fun k : K => π.action k x.val :=
        π.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)
      exact hc.subtype_mk fun k => S.apply_mem_toSubmodule k x.2
  have hs : S.toSubmodule ≤ smoothVectorsFrechet R π.toFrechet := by
    apply le_trans _ (kFiniteVectors_le_smoothVectorsFrechet R π.toFrechet hadm)
    exact orbitSpan_le ρ u (subrepresentation ρ) hu
  let L : S.toSubmodule →ₗ[ℂ] V :=
    (HilbertSmooth.toSmooth R π).symm.toLinearMap.comp (Submodule.inclusion hs)
  have hL (k : K) (x : S.toSubmodule) : L (S.toRepresentation k x) = smoothCompactAction R π k (L x) :=
    (HilbertSmooth.toSmooth R π).injective (Subtype.ext rfl)
  have hεK : HasContinuousFiniteOrbits (ε.comp (K).subtype) := by
    refine ⟨fun e => ?_, fun e l => (hε e l).comp continuous_subtype_val⟩
    unfold IsFiniteVector
    infer_instance
  obtain ⟨p, hp, hpL⟩ := exists_monic_on_linHom S.toRepresentation (ε.comp (K).subtype)
    (smoothCompactAction R π) hS hεK (smoothCompactAction_admissible R π hadm)
    L hL T (fun k => hcomm k)
  let u' : S.toSubmodule := ⟨u, self_mem_orbitSpan ρ u⟩
  refine ⟨p, L u', hp, hne, fun φ => ?_⟩
  have he : φ.smulRight (L u') = L.comp (φ.smulRight u') := by ext; simp
  rw [he]
  exact hpL _

/-- Equivariance and formal adjoints for the powers turn a polynomial identity
on one compact type into an identity on the entire smooth Hom space. -/
theorem exists_monic_of_smoothAdjointTests (hirr : π.IsIrreducible) (hπ : π.IsUnitary)
    (ε : Representation ℂ G E)
    (hε : ∀ (e : E) (l : E →ₗ[ℂ] ℂ), Continuous fun g => l (ε g e))
    (T : End ℂ (H)) (hcomm : ∀ g f, T (ε.linHom (A) g f) = ε.linHom (A) g (T f))
    (htest : ∀ p : ℂ[X], aeval T p ∈ smoothAdjointTests R π E) :
    ∃ p : ℂ[X], p.Monic ∧ aeval T p = 0 := by
  obtain ⟨p, x, hp, hx, h⟩ := exists_monic_on_smooth_line R π hirr hπ ε hε T hcomm
  refine ⟨p, hp, eq_zero_of_smoothAdjointTests R π hirr ε _ (htest p) ?_ x hx h⟩
  intro g f
  exact (map_aeval_apply_of_intertwines (ε.linHom (A) g) T T
    (fun f => (hcomm g f).symm) p f).symm

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
