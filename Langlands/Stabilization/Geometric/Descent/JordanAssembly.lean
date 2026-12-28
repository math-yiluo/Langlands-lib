import Langlands.Stabilization.Geometric.Descent.InvariantBlockBasis
import Langlands.Stabilization.Geometric.Descent.TransportedBasis
import Langlands.Stabilization.Geometric.Descent.JordanLabels

/-! # An ordinary Jordan block in an ambient distribution basis -/

noncomputable section

open Langlands.Global
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {W : GlobalCentralTorus G} {ω : W.Character}
    {V : GeometricTests ω S} {B : DistributionBasis ω S V}

namespace DistributionBasis.Block

variable (L : ∀ p c, B.Block p c)

/-- Use the same lifts and quotient measures in the assembled basis. -/
def normalization (N : B.RegularNormalization) : (assemble L).RegularNormalization where
  lifts := N.lifts
  integrable := N.integrable
  null := N.null
  ratio δ k hk δ' e h₁ h₂ h₃ := by
    obtain ⟨a, ha⟩ := N.ratio δ k hk δ' e h₁ h₂ h₃
    refine ⟨a, fun c f => ?_⟩
    rw [assemble_orbital]
    exact ha c f

variable {p : ω.Part S} {c : ω.SS S}

/-- Install a single chosen block and use the old vectors everywhere else. -/
def install (b : B.Block p c) (p' : ω.Part S) (c' : ω.SS S) : B.Block p' c' :=
  if hp : p = p' then
    if hc : c = c' then hp ▸ hc ▸ b else B.originalBlock p' c'
  else B.originalBlock p' c'

theorem install_self (b : B.Block p c) : b.install p c = b := by simp [install]

theorem install_other (b : B.Block p c) (p' : ω.Part S) (c' : ω.SS S)
    (h : p ≠ p' ∨ c ≠ c') : b.install p' c' = B.originalBlock p' c' := by
  unfold install
  split <;> [split; skip] <;> first | rfl | tauto

end DistributionBasis.Block

namespace Descent

open DistributionBasis.Block

theorem RegularPoint.assemble_form {y : G.Points S} (a : RegularPoint ω y)
    (L : ∀ p c, B.Block p c) (kind : OrbitalKind) :
    a.form (assemble L) kind = a.form B kind := by
  cases kind with
  | ordinary => exact assemble_orbital L _
  | stable =>
    unfold form DistributionBasis.regularStableSum
    exact Finset.sum_congr rfl fun _ _ => assemble_orbital L _

namespace JordanSlice

variable {j : G.Indices S} {k : H.Indices S} {q : GlobalCentralExtension G Q}
    {x : Q.ComponentPoints S (q.indicesAt S j)} {Z : GlobalCentralTorus H}
    {ζ : Z.Character} {χ : q.globalKernel.Character} {T : GeometricTests χ S}
    {U : GeometricTests ζ S} {d : LocalDescendant q x k} {J : JordanSlice d χ ζ}
    {A : DistributionBasis χ S T} {D : DistributionBasis ζ S U} {kind : OrbitalKind}
    (L : ∀ p c, A.Block p c)

theorem assemble_germ (f : T.space) :
    J.ambientGerm (assemble L) kind f = J.ambientGerm A kind f := by
  apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun a =>
    LinearMap.congr_fun (a.ambient.assemble_form L kind) f

theorem assemble_matches (f : T.space) (t : U.space) :
    J.Matches (assemble L) D kind f t ↔ J.Matches A D kind f t := by
  unfold Matches
  rw [assemble_germ]

namespace GermTransport

variable (P : J.GermTransport A D kind)

/-- Carry regular germ transport across an assembly of ordinary blocks. -/
def onBlocks : J.GermTransport (assemble L) D kind where
  sampled := P.sampled
  ambient := normalization L P.ambient
  descendant := P.descendant
  detects := P.detects
  descend f := by
    obtain ⟨t, ht⟩ := P.descend f
    exact ⟨t, (assemble_matches L f t).mpr ht⟩
  lift t := by
    obtain ⟨f, hf⟩ := P.lift t
    exact ⟨f, (assemble_matches L f t).mpr hf⟩

theorem onBlocks_transport {E : U.space →ₗ[ℂ] ℂ} (hE : E ∈ coordinates D kind k) :
    (P.onBlocks L).transport hE = P.transport hE := by
  apply LinearMap.ext
  intro f
  obtain ⟨t, ht⟩ := P.exists_test f
  exact ((P.onBlocks L).transport_eval hE ((assemble_germ L f).trans ht)).trans
    (P.transport_eval hE ht).symm

theorem onBlocks_transported : (P.onBlocks L).transported = P.transported := by
  unfold transported
  exact congrArg Set.range (funext fun E => P.onBlocks_transport L E.property)

theorem basisOn_of_range {I : Type*} {v : I → T.space →ₗ[ℂ] ℂ}
    (hv : Set.range v = P.transported) : P.BasisOn v where
  normalized := hv.ge
  unipotent i := by
    have hi : v i ∈ P.transported := hv ▸ Set.mem_range_self _
    obtain ⟨E, he⟩ := hi
    refine ⟨E.val, Submodule.subset_span E.property, fun f t ht => ?_⟩
    rw [← he]
    exact P.transport_eval _ ht

variable {p : χ.Part S} {c : χ.SS S} (R : J.GermTransport A D .ordinary)

/-- Inputs on spaces and orbital normalizations for a single ordinary slice.
No indexing of the nonorbital vectors is specified. -/
structure BlockInput (R : J.GermTransport A D .ordinary) (p : χ.Part S) (c : χ.SS S) : Prop where
  orbit : c.val = q.globalKernel.orbit (q.globalKernel.domain S) j J.s.val
  compatible : ConjugationCompatible (d.testValues U) (D.invariantUnipAt k)
  extend : ∀ b : ↥(D.ΓunipAt k), ∃ v ∈ A.blockSpace p c,
    AgreesOn (fun f t => J.ambientGerm A .ordinary f = J.descendantGerm D .ordinary t)
      v (D.invariant b.val)
  descend : ∀ i ∈ A.blockLabels p c, ∃ E ∈ Submodule.span ℂ (coordinates D .ordinary k),
    AgreesOn (fun f t => J.ambientGerm A .ordinary f = J.descendantGerm D .ordinary t)
      (A.partForm p i) E
  orbital : ∀ a, (A.orbital a).1 = p → A.semisimple (A.orbital a) = c →
    ∃ b : ↥(D.ΓunipAt k),
      AgreesOn (fun f t => J.ambientGerm A .ordinary f = J.descendantGerm D .ordinary t)
        (A.invariant (A.orbital a)) (D.invariant b.val)

namespace BlockInput

variable {R} (X : R.BlockInput p c)

private theorem ordinary_agrees_germ (b : ↥(D.ΓunipAt k)) :
    AgreesOn (fun f t => J.ambientGerm A .ordinary f = J.descendantGerm D .ordinary t)
      (R.ordinary b) (D.invariant b.val) :=
  fun _ _ ht => R.transport_eval _ ht

include X in
theorem span : Submodule.span ℂ R.transported = A.blockSpace p c := by
  apply le_antisymm
  · rw [R.transported_ordinary]
    apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    obtain ⟨v, hv, he⟩ := X.extend b
    rw [(ordinary_agrees_germ b).unique_ambient he R.exists_test]
    exact hv
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨E, hE, he⟩ := X.descend i hi
    obtain ⟨v, hv, ht⟩ := R.span_transport E hE
    rw [he.unique_ambient ht R.exists_test]
    exact hv

/-- Choose all of the transported vectors, one per distinct local orbit. -/
def block (X : R.BlockInput p c) : A.Block p c where
  index := ↥(Set.range (d.invariantOrbit D))
  form := orbitVector (d.invariantOrbit D) R.ordinary
  independent := R.independent_ordinary X.compatible
  span := by rw [R.ordinary_range X.compatible, X.span]
  orbital a hp hc := by
    obtain ⟨b, hb⟩ := X.orbital a hp hc
    rw [R.ordinary_range X.compatible, R.transported_ordinary]
    exact ⟨b, (ordinary_agrees_germ b).unique_ambient hb R.exists_test⟩

include X in
theorem ordinary_range_of_blocks (hL : L p c = X.block) :
    Set.range (J.ordinaryFamily (assemble L) p) = R.transported := by
  have hl : J.OrdinaryLabels (assemble L) p = (assemble L).blockLabels p c := by
    ext i
    change ((assemble L).semisimple ⟨p,i⟩).val = _ ↔ (assemble L).semisimple ⟨p,i⟩ = c
    rw [← X.orbit, Subtype.val_inj]
  have h' : Set.range (J.ordinaryFamily (assemble L) p) =
      (assemble L).partForm p '' J.OrdinaryLabels (assemble L) p := by
    rw [Set.image_eq_range]
    rfl
  rw [h', hl, assemble_range, hL]
  exact R.ordinary_range X.compatible

include X in
theorem basisOn (hL : L p c = X.block) :
    (R.onBlocks L).BasisOn (J.ordinaryFamily (assemble L) p) :=
  (R.onBlocks L).basisOn_of_range
    ((X.ordinary_range_of_blocks L hL).trans (R.onBlocks_transported L).symm)

theorem installed :
    (R.onBlocks X.block.install).BasisOn (J.ordinaryFamily (assemble X.block.install) p) :=
  X.basisOn _ (install_self X.block)

end BlockInput
end GermTransport
end JordanSlice
end Descent
end Langlands.Stabilization.Geometric
