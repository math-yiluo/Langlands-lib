import Langlands.Stabilization.Ordinary.Spectral.DiscreteRestriction
import Langlands.Stabilization.Ordinary.TransferGluing

/-! Transfer on projected discrete tests modulo the images of stable orbital kernels. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1000000

open Langlands.Global Langlands.Endoscopy.Global Langlands.TraceFormula.Ordinary
open Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction

open ProjectedTransfer AdelicDiscrete

universe w
variable {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
  {R : Realization d} {D : DiscreteSystem.{w} S.G} {T : TransferSetup R D.ζ}
  {H : GlobalKGroup F} {D' : DiscreteSystem.{w} H}

/-- Transport the prescribed target coordinates along the identification of groups. -/
def targetCoordinates (T : TransferSetup R D.ζ) (e : H = T.aux.H) : Coordinates.Target T.target H :=
  e.symm ▸ Coordinates.target T

/-- Restrictions to discrete levels on the two sides of one endoscopic transfer.
The selected rows are required to factor through source restriction. -/
structure Restrictions (P : TransferData T) (D' : DiscreteSystem.{w} H) where
  group : H = T.aux.H
  torus : HEq D'.Z T.central.torus
  character : HEq D'.ζ T.targetCharacter
  I : Type
  places : I → Finset (Place F)
  outside : ∀ i, P.exceptional ⊆ places i
  sourceLevel : I → D.Level
  targetLevel : I → D'.Level
  source : ∀ i, (Coordinates.source T).Fits (sourceLevel i) (places i)
  target : ∀ i, (targetCoordinates T group).Fits (targetLevel i) (places i)
  rows : ∀ i, Set (Row P (places i))
  factors : ∀ i f, (source i).adelic f = 0 → ∀ j ∈ rows i, sourceRow P (places i) j f = 0

namespace Restrictions

variable {P : TransferData T} (A : Restrictions P D')

/-- Nullity on the selected strongly regular stable rows at one level. -/
def Null (i : A.I) (g : T.target.At (A.places i)) : Prop :=
  ∀ j ∈ A.rows i, targetRow P (A.places i) j g = 0

/-- Span of all images of these kernels in the auxiliary projected space. -/
def kernel : Submodule ℂ (Tests D') :=
  Submodule.span ℂ {x | ∃ i g, (A.target i).adelic g = x ∧ A.Null i g}

theorem kernel_le_iff (s : Tests D' →ₗ[ℂ] ℂ) :
    A.kernel ≤ LinearMap.ker s ↔ ∀ i g, A.Null i g → s ((A.target i).adelic g) = 0 := by
  unfold kernel
  rw [Submodule.span_le]
  constructor
  · exact fun h i g hg => h ⟨i, g, rfl, hg⟩
  · rintro h _ ⟨i, g, rfl, hg⟩
    exact h i g hg

/-- Transfer into the quotient can be formed before evaluating a distribution. -/
def family : Family P A.I (Tests D) (Tests D' ⧸ A.kernel) where
  places := A.places
  outside := A.outside
  realize i := (A.source i).adelic
  evaluate i := A.kernel.mkQ.comp (A.target i).adelic
  rows := A.rows
  compatible i := {
    source := A.factors i
    target := fun g hg => Submodule.Quotient.mk_eq_zero _ |>.mpr
      (Submodule.subset_span (show (A.target i).adelic g ∈
        {x | ∃ i g, (A.target i).adelic g = x ∧ A.Null i g} from ⟨i, g, rfl, hg⟩)) }

/-- Local matching, the fundamental lemma, compatibility of unit extension,
and coverage of all the projected source tuples. -/
structure Valid (A : Restrictions P D') : Prop where
  transfer : P.Hypotheses
  directed : A.family.Directed
  covers : A.family.Covers

variable {A}

namespace Valid

variable (h : A.Valid)

def transferMap (h : A.Valid) : Tests D →ₗ[ℂ] (Tests D' ⧸ A.kernel) :=
  A.family.glue h.transfer h.directed h.covers

theorem transferMap_match {i : A.I} {f : T.source.At (A.places i)} {g : T.target.At (A.places i)}
    (m : IsTransferAt P (A.places i) f g) :
    h.transferMap ((A.source i).adelic f) = A.kernel.mkQ ((A.target i).adelic g) :=
  A.family.glue_match h.transfer h.directed h.covers (i := i) m

/-- A linear representative of the transfer, for recursive evaluation. -/
def representative (h : A.Valid) : Tests D →ₗ[ℂ] Tests D' :=
  (A.kernel.mkQ.exists_rightInverse_of_surjective A.kernel.range_mkQ).choose.comp h.transferMap

theorem project_representative (x : Tests D) :
    A.kernel.mkQ (h.representative x) = h.transferMap x :=
  DFunLike.congr_fun
    (A.kernel.mkQ.exists_rightInverse_of_surjective A.kernel.range_mkQ).choose_spec
      (h.transferMap x)

theorem representative_zero {x : Tests D} (hx : h.transferMap x = 0) : h.representative x = 0 := by
  unfold representative
  rw [LinearMap.comp_apply, hx, map_zero]

/-- Evaluate a form annihilating the indicated kernels on any matched target. -/
theorem eval_match (s : Tests D' →ₗ[ℂ] ℂ) (hs : A.kernel ≤ LinearMap.ker s)
    {i : A.I} {f : T.source.At (A.places i)} {g : T.target.At (A.places i)}
    (m : IsTransferAt P (A.places i) f g) :
    s (h.representative ((A.source i).adelic f)) = s ((A.target i).adelic g) :=
  congrArg (A.kernel.liftQ s hs)
    ((h.project_representative _).trans (h.transferMap_match (i := i) m))

/-- Such evaluations are characterized by matching on the finite levels. -/
theorem eval_eq_iff (s : Tests D' →ₗ[ℂ] ℂ) (hs : A.kernel ≤ LinearMap.ker s)
    (v : Tests D →ₗ[ℂ] ℂ) :
    v = s.comp h.representative ↔ ∀ i f g, IsTransferAt P (A.places i) f g →
      v ((A.source i).adelic f) = s ((A.target i).adelic g) := by
  constructor
  · rintro rfl i f g m
    exact h.eval_match s hs (i := i) m
  · intro hv
    apply LinearMap.ext
    intro x
    obtain ⟨i, f, rfl⟩ := h.covers x
    obtain ⟨g, m⟩ := P.existsAt h.transfer (A.outside i) f
    exact (hv i f g m).trans (h.eval_match s hs (i := i) m).symm

end Valid
end Restrictions
end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
