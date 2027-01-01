import Langlands.Stabilization.Geometric.Descent.InnerSlice
import Langlands.Stabilization.Geometric.Descent.RawIsolation
import Langlands.Stabilization.Geometric.TransferRowsProof

/-! # Reading a pair of transfer coefficients on matching ordinary tests -/

noncomputable section

open Langlands.Global
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Geometric.Descent.Transfer

open GeometricRange

variable {F : Type} [Field F] [NumberField F] {H : GlobalKGroup F} {S : Finset (Place F)}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {U : GeometricTests ζ S}
    {D : DistributionBasis ζ S U} {k : H.Indices S}

/-- A missing image in the extended basis contributes the zero row. -/
def row (D : DistributionBasis ζ S U) (e : Option D.ΔE) : D.Γ →₀ ℂ :=
  match e with
  | none => 0
  | some d => D.transfer d

def form (D : DistributionBasis ζ S U) (e : Option D.ΔE) : U.space →ₗ[ℂ] ℂ :=
  match e with
  | none => 0
  | some d => D.endoscopic d

/-- A test isolates the ordinary coordinate on a specified finite set. -/
def Isolates (D : DistributionBasis ζ S U) (a : D.Γ) (E : Set D.Γ) (t : U.space) : Prop :=
  ∀ b ∈ E, D.invariant b t = if b = a then 1 else 0

theorem Isolates.eval {a : D.Γ} {t : U.space} {e : Option D.ΔE}
    (h : Isolates D a (row D e).support t) : form D e t = row D e a := by
  cases e with
  | none => rfl
  | some d =>
    change D.endoscopic d t = D.transfer d a
    rw [(transferRows D).2.2.1, Finset.sum_eq_single a]
    · by_cases ha : a ∈ (D.transfer d).support
      · rw [h a ha, ite_eq_left rfl, mul_one]
      · rw [Finsupp.notMem_support_iff.mp ha, zero_mul]
    · intro b hb hn
      rw [h b hb, ite_eq_right hn, mul_zero]
    · intro ha
      rw [Finsupp.notMem_support_iff.mp ha, zero_mul]

theorem exists_isolates {Q : GlobalKGroup F} {q : GlobalCentralExtension H Q}
    {χ : q.globalKernel.Character} {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    (hv : A.LocalVariation elliptic) {a : A.Γ} (ha : A.admissibleΓ a)
    {E : Set A.Γ} (he : E.Finite) : ∃ t ∈ T.adm, Isolates A a E t := by
  obtain ⟨t, ht, ho, hz⟩ := RawInvariant.separate (q := q) hv ha E
    (fun _ _ => he.subset fun _ h => h.1)
  refine ⟨t, ht, fun b hb => ?_⟩
  split
  · subst b; exact ho
  · exact hz b hb (by assumption)

/-- The test vanishes off the component of the ordinary slice. -/
def OnComponent (k : H.Indices S) (t : U.space) : Prop := ∀ y ∈ U.support t, y.1 = k

theorem OnComponent.zero {t : U.space} (h : OnComponent k t) (b : D.Γ)
    (hu : b ∈ D.Γunip) (hb : b ∉ D.ΓunipAt k) : D.invariant b t = 0 := by
  obtain ⟨l, hl⟩ := hu
  obtain ⟨C, _, hc, hz⟩ := D.supported b
  apply hz
  rw [Set.disjoint_left]
  rintro p hp ⟨c, hC, hpc⟩
  obtain ⟨j, x, s, hc', hd, _⟩ := hc c hC
  rw [hc'] at hpc
  obtain ⟨_, _, hx⟩ := hpc
  have hj : j = k := (congrArg Sigma.fst hx).symm.trans (h p hp)
  have hm : (⟨j, s.val⟩ : H.Points S) ∈ (D.semisimple b).val := by
    rw [hd]
    exact ⟨1, 1, by simp⟩
  rw [hl] at hm
  obtain ⟨_, _, he⟩ := hm
  have hkl : k = l := hj.symm.trans (congrArg Sigma.fst he)
  exact hb (hkl.symm ▸ hl)

variable {G Q : GlobalKGroup F} {q : GlobalCentralExtension G Q}
    {j : G.Indices S} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {d : LocalDescendant q x k} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {J : JordanSlice d χ ζ}
    {p : χ.Part S} (R : J.GermTransport A D .ordinary)
    (hs : Subsingleton (LocalRationalComponents x)) (hB : R.BasisOn (J.ordinaryFamily A p))

/-- The ambient index of a unipotent coordinate when the rational component
 group is trivial. -/
def adjoin (b : ↥(D.ΓunipAt k)) : A.Γ := ⟨p, (R.neutralLabels hs hB b).val⟩

theorem adjoin_injective : Function.Injective (adjoin R hs hB) := by
  intro b b' h
  exact (R.neutralLabels hs hB).injective (Subtype.ext (eq_of_heq (Sigma.mk.inj h).2))

theorem adjoin_eval {f : T.space} {t : U.space}
    (he : J.ambientGerm A .ordinary f = J.descendantGerm D .ordinary t)
    (b : ↥(D.ΓunipAt k)) : A.invariant (adjoin R hs hB b) f = D.invariant b.val t := by
  change J.ordinaryFamily A p (R.neutralLabels hs hB b) f = _
  rw [R.neutralLabels_apply]
  exact R.transport_eval _ he

/-- Separate the ambient label on both the ambient row and the Jordan
 images from the unipotent row. The same test works for any descendant
 representative with the specified ordinary germ and component support. -/
theorem simultaneous (hv : A.LocalVariation elliptic) (a : ↥(D.ΓunipAt k))
    (ha : A.admissibleΓ (adjoin R hs hB a)) (e : Option A.ΔE) (u : Option D.ΔE)
    (hu : ∀ b ∈ (row D u).support, b ∈ D.Γunip) :
    ∃ f ∈ T.adm, form A e f = row A e (adjoin R hs hB a) ∧
      ∀ t : U.space, OnComponent k t →
        J.ambientGerm A .ordinary f = J.descendantGerm D .ordinary t →
          form D u t = row D u a.val := by
  let E : Set ↥(D.ΓunipAt k) := Subtype.val ⁻¹' (↑(row D u).support : Set D.Γ)
  have hE : E.Finite := (row D u).support.finite_toSet.preimage Subtype.val_injective.injOn
  obtain ⟨f, hf, hi⟩ := exists_isolates hv ha
    ((row A e).support.finite_toSet.union (hE.image (adjoin R hs hB)))
  refine ⟨f, hf, Isolates.eval (fun b hb => hi b (.inl hb)), fun t ht he => ?_⟩
  apply Isolates.eval
  intro b hb
  by_cases hk : b ∈ D.ΓunipAt k
  · let v : ↥(D.ΓunipAt k) := ⟨b, hk⟩
    have h := hi _ (.inr ⟨v, hb, rfl⟩)
    simp only [adjoin_eval R hs hB he, (adjoin_injective R hs hB).eq_iff, Subtype.ext_iff] at h
    exact h
  · rw [ht.zero b (hu b hb) hk, ite_eq_right (show b ≠ a.val from fun h => hk (h ▸ a.property))]

end Langlands.Stabilization.Geometric.Descent.Transfer
