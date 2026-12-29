import Langlands.Stabilization.Global.HeckeDeterminant
import Langlands.Stabilization.StandardModel.FamilyTraces
import Langlands.Stabilization.StandardModel.SiteParity

/-! # The finite set of simple sites at the critical Hecke class -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Stabilization.Global Langlands.Stabilization.StandardModel

namespace Langlands.Endoscopy.Tempered

universe u i w v
namespace CriticalTrace
variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
    {W : Type w} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {B : HeckeSystem Z E} {P : HeckeParameter Z K A N} {C' : ℝ → B.Classes}
    (J : B.SimpleFamily P C' L a) (φ : LinearParameters A N)
    {Ω : Type v} [AddCommGroup Ω] (χ : SiteParity.Data A J.simple Ω) (e : J.simple)

/-- Either the site characters are constant, or the site and parameter
labels are readings of the determinants of the transfers and of `φ`. -/
def ReadsCharacters : Prop :=
  (∀ j, χ.character j = χ.character e) ∨
  ∃ (D : J.Determinants) (η : HeckeCharacter F) (read : HeckeCharacter F → Ω),
    P.HasDeterminant φ η ∧ read η = χ.det φ.val.val ∧
    ∀ j, read (D.η j) = χ.character j

/-- The same set works at every radius. A pair of distinct selected sites
of the distinguished character exhausts it in either order. -/
structure Cover (U : Finset J.simple) : Prop where
  mem : ∀ j, j ∈ U ↔ χ.character j = χ.character e
  here : e ∈ U
  bound : U.card ≤ 2
  excluded : ∀ j, j ∉ U → J.Excluded φ j
  covers : ∀ t, FamilyTraces.Covers J t (P.c φ) U
  pair : ∀ b d : J.simple, b.val ≠ d.val → χ.character b = χ.character e →
    χ.character d = χ.character e → U = {b, d}

end CriticalTrace

/-- Construct the cover for the parameter used in the trace expansion. -/
def CriticalCoverStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
    {W : Type w} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {B : HeckeSystem Z E} {P : HeckeParameter Z K A N} {C' : ℝ → B.Classes}
    (J : B.SimpleFamily P C' L a) (φ : LinearParameters A N)
    {Ω : Type v} [AddCommGroup Ω] (χ : SiteParity.Data A J.simple Ω) (e : J.simple),
    χ.det φ.val.val = χ.character e → CriticalTrace.ReadsCharacters J φ χ e →
    ∃ U : Finset J.simple, CriticalTrace.Cover J φ χ e U

end Langlands.Endoscopy.Tempered
