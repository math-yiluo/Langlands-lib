import Langlands.Stabilization.Ordinary.Spectral.InvariantTuple
import Langlands.Stabilization.Ordinary.Spectral.DiscreteOrbital
import Langlands.Stabilization.Ordinary.Spectral.DiscreteIndices

/-! Transfer on common component levels for the full invariant expansions. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 3500

open scoped Classical NNReal
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.InvariantInduction

open DiscreteInduction ProjectedTransfer

universe w u v
variable {F : Type} [Field F] [NumberField F]

/-- Both the invariant recursion and the stable orbital kernel are realized
on the level tests at the specified set of places. -/
structure Site (F : Type) [Field F] [NumberField F] where
  S : Setting F
  data : DiscreteSystem.{w} S.G
  level : data.Level
  formulas : InvariantTuple.{w,u,v} level
  model : DiscreteDomain.Model level
  admissible : S.IsAdmissible level.V
  dense : DenseInertiaOutside S level.V

namespace Site

variable (X : Site.{w,u,v} F)

abbrev Test := X.level.Tests

abbrev Proper := {c : X.S.EellOutside X.level.V // ¬ IsSelf X.S c.toEell}

def datum (c : X.Proper) : ProperClass X.S := ⟨c.val.toEell, c.property⟩

def weight (c : X.Proper) : ℂ := X.S.iota c.val.toEell

def classes (hf : EllipticFinitenessStatement) : Finset X.Proper := by
  letI := hf F X.S X.level.V X.admissible X.dense
  letI := Fintype.ofFinite X.Proper
  exact Finset.univ

@[simp] theorem mem_classes (hf : EllipticFinitenessStatement) (c : X.Proper) :
    c ∈ X.classes hf := by
  let := hf F X.S X.level.V X.admissible X.dense
  let := Fintype.ofFinite X.Proper
  exact Finset.mem_univ _

end Site

/-- A fixed-level realization of a proper elliptic datum. Coverage refers
to the actual restriction of the source tensor space to the level. -/
structure Link (X : Site.{w,u,v} F) (c : X.Proper) (Y : Site.{w,u,v} F) where
  rep : X.S.RealizedRepresentative c.val.toEell
  setup : TransferSetup rep.realization X.data.ζ
  group : Y.S.G = setup.aux.H
  torus : HEq Y.data.Z setup.central.torus
  character : HEq Y.data.ζ setup.targetCharacter
  quasi : IsQuasiSplit (setup.aux.H.component setup.aux.index).G
  transfer : TransferData setup
  inputs : transfer.Hypotheses
  outside : transfer.exceptional ⊆ X.level.V
  source : (Coordinates.source setup).Fits X.level X.level.V
  target : (targetCoordinates setup group).Fits Y.level X.level.V
  covers : source.atLevel.range = ⊤
  shift : ℝ≥0

namespace Link

variable {X Y : Site.{w,u,v} F} {c : X.Proper} (E : Link X c Y)

include E in
theorem decrease (h : DimensionBounds F) :
    Descent.inductionRank Y.S.G < Descent.inductionRank X.S.G := by
  rw [E.group]
  exact rank_lt h (X.datum c) E.rep E.setup.aux E.quasi

include E in
theorem target_quasi : Y.S.G.toMultipleGroup.IsQuasiSplit := by
  rw [E.group]
  exact ⟨E.setup.aux.index, E.quasi⟩

include E in
theorem places : Y.level.V = X.level.V := E.target.places

def lift : X.Test →ₗ[ℂ] E.setup.source.At X.level.V :=
  (E.source.atLevel.exists_rightInverse_of_surjective E.covers).choose

theorem lift_spec (x : X.Test) : E.source.atLevel (E.lift x) = x :=
  DFunLike.congr_fun (E.source.atLevel.exists_rightInverse_of_surjective E.covers).choose_spec x

private def sectionAt :
    E.transfer.stable.family.AtQ (blocks X.level.V) →ₗ[ℂ] E.setup.target.At X.level.V :=
  ((E.transfer.stable.family.classAt (blocks X.level.V)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (E.transfer.stable.family.classAt_surjective _))).choose

/-- Transfer on the orbital quotients followed by a linear choice of tensor. -/
def tensor : X.Test →ₗ[ℂ] E.setup.target.At X.level.V :=
  E.sectionAt.comp ((E.transfer.transferAt E.inputs X.level.V).comp
    ((E.transfer.ordinary.family.classAt (blocks X.level.V)).comp E.lift))

theorem tensor_spec (x : X.Test) :
    IsTransferAt E.transfer X.level.V (E.lift x) (E.tensor x) := by
  apply (E.transfer.graphAt E.inputs E.outside _ _).mpr
  exact DFunLike.congr_fun
    ((E.transfer.stable.family.classAt (blocks X.level.V)).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (E.transfer.stable.family.classAt_surjective _))).choose_spec
        (E.transfer.transferAt E.inputs X.level.V
          (E.transfer.ordinary.family.classAt (blocks X.level.V) (E.lift x)))

def representative : X.Test →ₗ[ℂ] Y.Test := E.target.atLevel.comp E.tensor

/-- Rows on which restriction of the source test determines the transfer
factor sum, sufficient on the target to detect the stable quotient. -/
structure Rows where
  selected : Set (Row E.transfer X.level.V)
  source : ∀ f, E.source.atLevel f = 0 → ∀ j ∈ selected, sourceRow E.transfer X.level.V j f = 0
  target : ∀ g, (∀ j ∈ selected, targetRow E.transfer X.level.V j g = 0) →
    E.target.atLevel g ∈ Y.model.unstable

theorem eval_match (R : E.Rows) (s : Y.Test →ₗ[ℂ] ℂ)
    (hs : Y.model.unstable ≤ LinearMap.ker s)
    {f : E.setup.source.At X.level.V} {g : E.setup.target.At X.level.V}
    (h : IsTransferAt E.transfer X.level.V f g) :
    s (E.representative (E.source.atLevel f)) = s (E.target.atLevel g) := by
  have hc : Compatible R.selected E.source.atLevel (s.comp E.target.atLevel) :=
    ⟨R.source, fun g hg => hs (R.target g hg)⟩
  exact hc.eq_of_match (E.lift_spec _) (E.tensor_spec _) h

end Link
end Langlands.Stabilization.Ordinary.Spectral.InvariantInduction
