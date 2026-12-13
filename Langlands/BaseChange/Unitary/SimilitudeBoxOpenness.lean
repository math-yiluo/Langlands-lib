import Langlands.BaseChange.Unitary.SimilitudePatchTest

/-! # From local openness of twisted conjugation to open boxes -/

noncomputable section

set_option autoImplicit false

open Topology Filter Langlands.TraceFormula

namespace Langlands.BaseChange.Unitary

/-- The images of centralizer and conjugator neighbourhoods cover a
neighbourhood of the given point. -/
def SimilitudeConjugationOpen {X : Type} [Group X] [TopologicalSpace X] (θ : X →* X) (x : X) :
    Prop := ∀ K ∈ 𝓝 (1 : X), ∀ B : Set X,
      (fun a : twistedCentralizer θ x => a.val * x) ⁻¹' B ∈ 𝓝 1 → twistedBox θ K B ∈ 𝓝 x

variable {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] {θ : X →* X}

private theorem isOpen_twistedBox {K B : Set X} (ho : IsOpen K)
    (hl : ∀ x ∈ B, SimilitudeConjugationOpen θ x)
    (hb : ∀ x ∈ B, (fun a : twistedCentralizer θ x => a.val * x) ⁻¹' B ∈ 𝓝 1) :
    IsOpen (twistedBox θ K B) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, k, hk, rfl⟩
  have hK : (fun a => a * k) ⁻¹' K ∈ 𝓝 (1 : X) :=
    (ho.preimage (continuous_id.mul continuous_const)).mem_nhds (by simpa using hk)
  have hc : Continuous (twistedConj θ k⁻¹) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have ht := hc.continuousAt (x := twistedConj θ k x)
  unfold ContinuousAt at ht
  rw [twistedConj_mul, mul_inv_cancel, twistedConj_one] at ht
  filter_upwards [ht (hl x hx _ hK B (hb x hx))] with z hz
  obtain ⟨y, hy, a, ha, he⟩ := hz
  refine ⟨y, hy, a * k, ha, ?_⟩
  rw [← twistedConj_mul, he, twistedConj_mul, inv_mul_cancel, twistedConj_one]

variable {S : Type} [Group S] [TopologicalSpace S] [IsTopologicalGroup S] {g : S}
  {q : S → X → Prop} {R : S → Prop} {d : ℕ} {r : SimilitudeFibreRepresentatives θ (q g)}

local notation "C" => twistedCentralizer (MonoidHom.id S) g

/-- A section transported by topological group isomorphisms is relatively
open in the translate of the common stabilizer. -/
theorem SimilitudeFibrePatch.isOpen_box (P : SimilitudeFibrePatch θ d q R g r)
    {V : Set C} (hv : IsOpen V) (hr : ∀ a ∈ V, R (a.val ^ d * g))
    {K : Set X} (hk : IsOpen K)
    (hl : ∀ h, R h → ∀ x, q h x → SimilitudeConjugationOpen θ x) (i : Fin r.count) :
    IsOpen (twistedBox θ K (P.sectionSet V i)) := by
  apply isOpen_twistedBox hk
  · rintro _ ⟨a, ha, rfl⟩
    exact hl _ (hr a ha) _ (P.member a (hr a ha) i)
  · rintro _ ⟨a, ha, rfl⟩
    rw [P.stabilizer a (hr a ha) i]
    let e := P.e i
    have ho : IsOpen ((fun b => e.symm b * a) ⁻¹' V) :=
      hv.preimage (e.symm.continuous.mul continuous_const)
    have hm : 1 ∈ (fun b => e.symm b * a) ⁻¹' V := by simpa using ha
    filter_upwards [ho.mem_nhds hm] with b hb
    refine ⟨e.symm b * a, hb, ?_⟩
    change (e (e.symm b * a)).val * r.point i = b.val * ((e a).val * r.point i)
    rw [map_mul, e.apply_symm_apply, Subgroup.coe_mul, mul_assoc]

end Langlands.BaseChange.Unitary
