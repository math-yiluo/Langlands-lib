import Langlands.Representation.Compact.SmoothMaschkeStatement
import Langlands.Representation.Compact.CharZeroAverage
import Langlands.Representation.Category.SubrepresentationRange
import Langlands.Representation.FiniteVectors
import Langlands.Representation.OrbitSpan
import Mathlib.RepresentationTheory.Maschke

/-! # Complete reducibility by finite orbit spans -/

namespace Langlands.Compact.SmoothMaschke

open _root_.Representation FiniteVectors
open scoped MonoidAlgebra

universe uk uP uV uW

variable {k : Type uk} [Field k] {P : Type uP} [Group P] [TopologicalSpace P]
  [IsTopologicalGroup P] [CompactSpace P] {V : Type uV} [AddCommGroup V] [Module k V]
  {W : Type uW} [AddCommGroup W] [Module k W]

section Finite

variable (ρ : Representation k P V) (hs : IsSmooth ρ)

include hs

/-- Smoothness and compactness make the span of each orbit finite-dimensional. -/
theorem isFiniteVector (x : V) : IsFiniteVector ρ x := by
  have h : (Set.range fun g : (⊤ : OpenSubgroup P) => ρ g.val x).Finite :=
    Set.finite_coe_iff.mp (Compact.CharZero.finite_orbit_of_smooth ρ hs ⊤ isCompact_univ x)
  have h' : (Set.range fun g : P => ρ g x).Finite :=
    h.subset (by rintro _ ⟨g, rfl⟩; exact ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩)
  exact FiniteDimensional.span_of_finite k h'

theorem finiteDimensional_of_irreducible (hi : ρ.IsIrreducible) : FiniteDimensional k V := by
  let : Nontrivial V := IsSimpleModule.nontrivial k[P] ρ.asModule
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have hf : FiniteDimensional k (Submodule.span k (Set.range fun g : P => ρ g x)) :=
    isFiniteVector ρ hs x
  rw [span_range_orbit_eq_top hi hx] at hf
  exact Module.Finite.equiv (Submodule.topEquiv : (⊤ : Submodule k V) ≃ₗ[k] V)

omit [CompactSpace P] in
/-- The action kernel contains the common open fixer of a finite basis. -/
theorem isOpen_ker [FiniteDimensional k V] : IsOpen (ρ.asGroupHom.ker : Set P) := by
  classical
  let b := Module.finBasis k V
  choose U hU using fun i => hs (b i)
  apply ρ.asGroupHom.ker.isOpen_of_openSubgroup (U := OpenSubgroup.iInfOfFinite U)
  intro g hg
  apply Units.ext
  change ρ g = 1
  apply b.ext
  intro i
  exact hU i ⟨g, (OpenSubgroup.iInfOfFinite_le U i) hg⟩

/-- Descend the action through the canonical finite continuous quotient by its kernel. -/
theorem exists_finiteQuotient [FiniteDimensional k V] :
    ∃ N : OpenNormalSubgroup P,
      Finite (P ⧸ N.toSubgroup) ∧ DiscreteTopology (P ⧸ N.toSubgroup) ∧
      Continuous (QuotientGroup.mk' N.toSubgroup) ∧
      ∃ τ : Representation k (P ⧸ N.toSubgroup) V, ρ = τ.comp (QuotientGroup.mk' N.toSubgroup) := by
  let N : OpenNormalSubgroup P := ⟨⟨ρ.asGroupHom.ker, isOpen_ker ρ hs⟩, inferInstance⟩
  have hN : N.toSubgroup ≤ ρ.ker := by
    intro g hg
    exact MonoidHom.mem_ker.mpr (congrArg Units.val hg)
  exact ⟨N, Subgroup.quotient_finite_of_isOpen _ N.isOpen,
    QuotientGroup.discreteTopology N.isOpen, QuotientGroup.continuous_mk,
    QuotientGroup.lift N.toSubgroup ρ hN, rfl⟩

end Finite

variable (h : InvertibleProOrder k P)

include h

/-- Maschke on a finite quotient gives a complement in the original action. -/
theorem isSemisimpleRepresentation_of_finiteDimensional (ρ : Representation k P V)
    (hs : IsSmooth ρ) [FiniteDimensional k V] : ρ.IsSemisimpleRepresentation := by
  obtain ⟨N, hf, _, _, τ, rfl⟩ := exists_finiteQuotient ρ hs
  have : NeZero (Nat.card (P ⧸ N.toSubgroup) : k) :=
    ⟨(h.isUnit_card_quotient N.toSubgroup N.isOpen).ne_zero⟩
  apply (Weil.FiniteIndexRestrictionSemisimplicity.isSemisimpleRepresentation_iff_of_range_eq
    _ τ ((QuotientGroup.mk'_surjective N.toSubgroup).range_comp τ)).mpr
  infer_instance

/-- Smooth Maschke for the actual group algebra, with no dimension bound on `V`. -/
theorem isSemisimpleModule (ρ : Representation k P V) (hs : IsSmooth ρ) :
    IsSemisimpleModule k[P] ρ.asModule := by
  let S := orbitSubrepresentation ρ
  let i (x : V) : (S x).toRepresentation.IntertwiningMap ρ :=
    (S x).toSubmodule.subtype.intertwiningMap_of_isIntertwiningMap _ _ (fun _ _ => rfl)
  let j (x : V) := IntertwiningMap.equivLinearMapAsModule _ _ (i x)
  refine isSemisimpleModule_of_isSemisimpleModule_submodule' (p := fun x => (j x).range) ?_ ?_
  · intro x
    have hf : FiniteDimensional k (S x).toSubmodule := isFiniteVector ρ hs x
    have hs' : IsSmooth (S x).toRepresentation := by
      intro v
      obtain ⟨U, hU⟩ := hs v
      exact ⟨U, fun g => Subtype.ext (hU g)⟩
    have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp
      (isSemisimpleRepresentation_of_finiteDimensional h (S x).toRepresentation hs')
    exact IsSemisimpleModule.range (j x)
  · apply top_unique
    intro x _
    exact Submodule.mem_iSup_of_mem (ρ.asModuleEquiv x)
      ⟨⟨ρ.asModuleEquiv x, self_mem_orbitSpan ρ _⟩, rfl⟩

variable {ρ : Representation k P V} {σ : Representation k P W}

/-- Split an equivariant injection into a smooth representation. -/
theorem exists_retraction (hs : IsSmooth ρ) (i : σ.IntertwiningMap ρ)
    (hi : Function.Injective i) : ∃ r : ρ.IntertwiningMap σ, Function.LeftInverse r i := by
  have := isSemisimpleModule h ρ hs
  obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property
    (IntertwiningMap.equivLinearMapAsModule _ _ i) hi (LinearMap.id : Module.End k[P] σ.asModule)
  exact ⟨(IntertwiningMap.equivLinearMapAsModule _ _).symm r, fun x => LinearMap.congr_fun hr x⟩

theorem exists_subrepresentation_retraction (hs : IsSmooth ρ) (S : Subrepresentation ρ) :
    ∃ r : ρ.IntertwiningMap S.toRepresentation, ∀ x : S.toSubmodule, r x = x := by
  let i : S.toRepresentation.IntertwiningMap ρ :=
    S.toSubmodule.subtype.intertwiningMap_of_isIntertwiningMap _ _ (fun _ _ => rfl)
  exact exists_retraction h hs i S.toSubmodule.injective_subtype

/-- Split an equivariant surjection out of a smooth representation. -/
theorem exists_section (hs : IsSmooth ρ) (q : ρ.IntertwiningMap σ)
    (hq : Function.Surjective q) : ∃ s : σ.IntertwiningMap ρ, Function.RightInverse s q := by
  have := isSemisimpleModule h ρ hs
  obtain ⟨s, hs'⟩ := IsSemisimpleModule.lifting_property
    (IntertwiningMap.equivLinearMapAsModule _ _ q) hq (LinearMap.id : Module.End k[P] σ.asModule)
  exact ⟨(IntertwiningMap.equivLinearMapAsModule _ _).symm s, fun x => LinearMap.congr_fun hs' x⟩

omit h in
theorem smoothMaschke : SmoothMaschkeStatement.{uk, uP, uV, uW} := by
  intro k _ P _ _ _ _ V _ _ ρ hs
  refine ⟨finiteDimensional_of_irreducible ρ hs, fun _ => exists_finiteQuotient ρ hs, fun hu => ?_⟩
  exact ⟨isSemisimpleModule hu ρ hs, exists_subrepresentation_retraction hu hs,
    fun _ _ _ _ q => exists_section hu hs q⟩

end Langlands.Compact.SmoothMaschke
