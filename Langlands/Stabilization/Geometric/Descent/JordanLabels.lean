import Langlands.Stabilization.Geometric.Descent.JordanBasis

/-! # Distribution labels on a fixed semisimple slice -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent.JordanSlice

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {U : GeometricTests ζ S}
    {d : LocalDescendant q x k} (J : JordanSlice d χ ζ)
    (A : DistributionBasis χ S T) {D : DistributionBasis ζ S U} (p : χ.Part S)

/-- Ordinary labels in one basis block with the specified semisimple orbit. -/
def OrdinaryLabels : Set (A.gamma p) :=
  {i | (A.semisimple ⟨p, i⟩).val = q.globalKernel.orbit (q.globalKernel.domain S) j J.s.val}

/-- Stable labels in a block containing the chosen quasi-split representative,
localized by dependence on the stable germ on this slice. -/
def StableLabels : Set (A.delta p) :=
  {i | (⟨p, i⟩ : A.ΔE) ∈ A.Δ ∧
    (∀ v : S, IsQuasiSplit ((H.localGroup v.val).component (k v)).G) ∧
    (∃ c ∈ p.val, c.val = q.globalKernel.orbit (q.globalKernel.domain S) j J.s.val) ∧
    LinearMap.ker (J.ambientGerm A .stable) ≤ LinearMap.ker (A.endoscopic ⟨p, i⟩)}

/-- The linear forms corresponding to the ordinary labels on this slice. -/
def ordinaryFamily (i : ↥(J.OrdinaryLabels A p)) : T.space →ₗ[ℂ] ℂ := A.invariant ⟨p, i.val⟩

/-- The linear forms corresponding to the stable labels on this slice. -/
def stableFamily (i : ↥(J.StableLabels A p)) : T.space →ₗ[ℂ] ℂ := A.endoscopic ⟨p, i.val⟩

theorem independent_ordinaryFamily : LinearIndependent ℂ (J.ordinaryFamily A p) :=
  ((A.A p).linearIndependent.comp Subtype.val (Subtype.val_injective (p := (· ∈ J.OrdinaryLabels A p)))).map'
    (A.U p).subtype (Submodule.ker_subtype _)

theorem independent_stableFamily : LinearIndependent ℂ (J.stableFamily A p) :=
  ((A.B p).linearIndependent.comp Subtype.val (Subtype.val_injective (p := (· ∈ J.StableLabels A p)))).map'
    (A.U p).subtype (Submodule.ker_subtype _)

theorem ordinary_quotientClass (i : ↥(J.OrdinaryLabels A p)) :
    quotientClass q (A.semisimple ⟨p, i.val⟩) = ⟨q.indicesAt S j, ConjClasses.mk x⟩ := by
  have hm : (⟨j, J.s.val⟩ : G.Points S) ∈ (A.semisimple ⟨p, i.val⟩).val := by
    rw [show (A.semisimple ⟨p, i.val⟩).val = _ from i.property]
    exact ⟨1, 1, by simp⟩
  rw [← projectClass_eq q _ _ hm]
  change (⟨q.indicesAt S j, ConjClasses.mk (q.pointsAt S j J.s.val)⟩ : LocalComponentClasses Q S) = _
  rw [J.projects]

namespace GermTransport

variable {J A p}

section Ordinary

variable (R : J.GermTransport A D .ordinary)
    (h : ConjugationCompatible (d.testValues U) (D.invariantUnipAt k))
    (hB : R.BasisOn (J.ordinaryFamily A p))

/-- The ordinary Jordan correspondence, indexed by sets of distinct translates. -/
def ordinaryLabelsEquiv : ↥(Set.range (d.invariantOrbit D)) ≃ ↥(J.OrdinaryLabels A p) :=
  orbitLabelEquiv (d.invariantOrbit D) R.ordinary (J.ordinaryFamily A p)
    (J.independent_ordinaryFamily A p).injective
    (fun a b => (d.invariantOrbit_eq_iff h a b).trans (R.ordinary_eq_iff h a b).symm)
    (R.transported_ordinary.symm.trans (hB.range_eq (J.independent_ordinaryFamily A p)))

theorem ordinaryLabelsEquiv_apply (a : ↥(D.ΓunipAt k)) :
    J.ordinaryFamily A p (R.ordinaryLabelsEquiv h hB ⟨d.invariantOrbit D a, Set.mem_range_self _⟩) =
      R.ordinary a := by
  unfold ordinaryLabelsEquiv
  exact orbitLabelEquiv_apply _ _ _ _ _ _ a

theorem ordinaryLabelsEquiv_iff (a : ↥(D.ΓunipAt k)) (i : ↥(J.OrdinaryLabels A p)) :
    R.ordinaryLabelsEquiv h hB ⟨d.invariantOrbit D a, Set.mem_range_self _⟩ = i ↔
      AgreesOn (J.Matches A D .ordinary) (A.invariant ⟨p, i.val⟩) (d.invariantAverage h a) := by
  change _ ↔ AgreesOn _ (J.ordinaryFamily A p i) _
  constructor
  · rintro rfl
    rw [R.ordinaryLabelsEquiv_apply]
    exact R.ordinary_agrees h a
  · intro hi
    apply (J.independent_ordinaryFamily A p).injective
    rw [R.ordinaryLabelsEquiv_apply]
    exact (R.ordinary_agrees h a).unique_ambient hi R.descend

end Ordinary

section Stable

variable (R : J.GermTransport A D .stable)
    (h : StableCompatible d D) (hs : Function.Surjective d.stableProjection)
    (hB : R.BasisOn (J.stableFamily A p))

/-- Stable Jordan correspondence for the specified slice and choice of block. -/
def stableLabelsEquiv : ↥(Set.range (h.localOrbit hs)) ≃ ↥(J.StableLabels A p) :=
  orbitLabelEquiv (h.localOrbit hs) R.stable (J.stableFamily A p)
    (J.independent_stableFamily A p).injective
    (fun a b => (h.localOrbit_eq_iff hs a b).trans (R.stable_eq_iff h hs a b).symm)
    (R.transported_stable.symm.trans (hB.range_eq (J.independent_stableFamily A p)))

theorem stableLabelsEquiv_apply (b : ↥D.Δunip) :
    J.stableFamily A p (R.stableLabelsEquiv h hs hB ⟨h.localOrbit hs b, Set.mem_range_self _⟩) =
      R.stable b := by
  unfold stableLabelsEquiv
  exact orbitLabelEquiv_apply _ _ _ _ _ _ b

theorem stableLabelsEquiv_iff (b : ↥D.Δunip) (i : ↥(J.StableLabels A p)) :
    R.stableLabelsEquiv h hs hB ⟨h.localOrbit hs b, Set.mem_range_self _⟩ = i ↔
      AgreesOn (J.Matches A D .stable) (A.endoscopic ⟨p, i.val⟩) (h.localAverage hs b) := by
  change _ ↔ AgreesOn _ (J.stableFamily A p i) _
  constructor
  · rintro rfl
    rw [R.stableLabelsEquiv_apply]
    exact R.stable_agrees h hs b
  · intro hi
    apply (J.independent_stableFamily A p).injective
    rw [R.stableLabelsEquiv_apply]
    exact (R.stable_agrees h hs b).unique_ambient hi R.descend

end Stable
end GermTransport
end Langlands.Stabilization.Geometric.Descent.JordanSlice
