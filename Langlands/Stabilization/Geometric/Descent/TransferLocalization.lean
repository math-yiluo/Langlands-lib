import Langlands.Stabilization.Geometric.Descent.TransferProbes
import Langlands.Stabilization.Geometric.Descent.SemisimpleBlocks

/-! # Localizing a transfer calculation at one ordinary semisimple class -/

noncomputable section

open Langlands.Global
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace Langlands.Stabilization.Geometric.Descent.Transfer

open GeometricRange

variable {F : Type} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {U : GeometricTests ζ S}
    {A : DistributionBasis χ S T} {D : DistributionBasis ζ S U}
    {d : LocalDescendant q x k} {J : JordanSlice d χ ζ} {p : χ.Part S}
    {Ω : Set (G.Points S)}

/-- Local test input. Preserve the regular orbital germ while cutting down
 to the specified region and avoiding a finite set of other ordinary classes,
 including classes in the same geometric part. -/
def Localizes (J : JordanSlice d χ ζ) (A : DistributionBasis χ S T)
    (Ω : Set (G.Points S)) : Prop :=
  ∀ f ∈ T.adm, ∀ E : Set (χ.SS S), E.Finite → ∃ g ∈ T.adm, T.support g ⊆ Ω ∧
    J.ambientGerm A .ordinary g = J.ambientGerm A .ordinary f ∧
    ∀ c ∈ E, c.val ≠ q.globalKernel.orbit (q.globalKernel.domain S) j J.s.val →
      ∀ C, q.globalKernel.HasSemisimpleClass (q.globalKernel.domain S) C c.val →
        Disjoint (T.support g) C

variable (R : J.GermTransport A D .ordinary) (hs : Subsingleton (LocalRationalComponents x))
    (hB : R.BasisOn (J.ordinaryFamily A p))

theorem range_adjoin (a : ↥(D.ΓunipAt k)) (i : A.Γ) :
    i ∈ Set.range (adjoin R hs hB) ↔ A.semisimple i = A.semisimple (adjoin R hs hB a) := by
  have ha : (A.semisimple (adjoin R hs hB a)).val = _ := (R.neutralLabels hs hB a).property
  constructor
  · rintro ⟨b, rfl⟩
    exact Subtype.ext ((show (A.semisimple (adjoin R hs hB b)).val = _ from
      (R.neutralLabels hs hB b).property).trans ha.symm)
  · obtain ⟨p', i⟩ := i
    intro hi
    have hp : p' = p := GlobalCentralTorus.Character.part_eq_of_mem (A.liesOver ⟨p', i⟩)
      (hi.symm ▸ A.liesOver (adjoin R hs hB a))
    subst p'
    let b : ↥(J.OrdinaryLabels A p) := ⟨i, (congrArg Subtype.val hi).trans ha⟩
    obtain ⟨v, hv⟩ := (R.neutralLabels hs hB).surjective b
    exact ⟨v, by unfold adjoin; rw [hv]⟩

theorem local_isolates (hl : Localizes J A Ω) (hv : A.LocalVariation elliptic)
    (a : ↥(D.ΓunipAt k)) (ha : A.admissibleΓ (adjoin R hs hB a))
    {E : Set A.Γ} (hE : E.Finite) :
    ∃ g ∈ T.adm, T.support g ⊆ Ω ∧ Isolates A (adjoin R hs hB a) E g := by
  obtain ⟨f, hf, hi⟩ := exists_isolates hv ha hE
  obtain ⟨g, hg, hΩ, hgf, hz⟩ := hl f hf _ (hE.image A.semisimple)
  refine ⟨g, hg, hΩ, fun i h => ?_⟩
  by_cases hc : A.semisimple i = A.semisimple (adjoin R hs hB a)
  · obtain ⟨b, rfl⟩ := (range_adjoin R hs hB a i).mpr hc
    obtain ⟨t, ht⟩ := R.exists_test f
    rw [← hi _ h, adjoin_eval R hs hB (hgf.trans ht), adjoin_eval R hs hB ht]
  · rw [ite_eq_right (fun he => hc (congrArg A.semisimple he))]
    obtain ⟨C, _, hsC, hC⟩ := A.supported i
    apply hC
    apply Set.disjoint_sUnion_right.mpr
    intro c hm
    refine hz _ ⟨i, h, rfl⟩ (fun he => hc (Subtype.ext ?_)) c (hsC c hm)
    exact he.trans (show (A.semisimple (adjoin R hs hB a)).val = _ from
      (R.neutralLabels hs hB a).property).symm

/-- Simultaneously read both rows on the region of regular descent. -/
theorem local_pair (hl : Localizes J A Ω) (hv : A.LocalVariation elliptic)
    (a : ↥(D.ΓunipAt k)) (ha : A.admissibleΓ (adjoin R hs hB a))
    (e : Option A.ΔE) (u : Option D.ΔE) (hu : ∀ b ∈ (row D u).support, b ∈ D.Γunip) :
    ∃ f ∈ T.adm, T.support f ⊆ Ω ∧ form A e f = row A e (adjoin R hs hB a) ∧
      ∀ t : U.space, OnComponent k t →
        J.ambientGerm A .ordinary f = J.descendantGerm D .ordinary t →
          form D u t = row D u a.val := by
  let E : Set ↥(D.ΓunipAt k) := Subtype.val ⁻¹' (↑(row D u).support : Set D.Γ)
  have hE : E.Finite := (row D u).support.finite_toSet.preimage Subtype.val_injective.injOn
  obtain ⟨f, hf, hΩ, hi⟩ := local_isolates R hs hB hl hv a ha
    ((row A e).support.finite_toSet.union (hE.image (adjoin R hs hB)))
  refine ⟨f, hf, hΩ, Isolates.eval (fun b hb => hi b (.inl hb)), fun t ht he => ?_⟩
  apply Isolates.eval
  intro b hb
  by_cases hk : b ∈ D.ΓunipAt k
  · let v : ↥(D.ΓunipAt k) := ⟨b, hk⟩
    have h := hi _ (.inr ⟨v, hb, rfl⟩)
    simp only [adjoin_eval R hs hB he, (adjoin_injective R hs hB).eq_iff, Subtype.ext_iff] at h
    exact h
  · rw [ht.zero b (hu b hb) hk, ite_eq_right (show b ≠ a.val from fun h => hk (h ▸ a.property))]

end Langlands.Stabilization.Geometric.Descent.Transfer
