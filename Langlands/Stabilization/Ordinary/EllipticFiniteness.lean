import Langlands.Endoscopy.Global.EllipticData

/-! # Finiteness of the ordinary elliptic index set -/

open Langlands.Global
open Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {V V' : Finset (Place F)}

/-- The local projection sees a dense subgroup of inertia at each finite place
outside `V`. Only the restriction to the preimage of inertia is involved. -/
def DenseInertiaOutside (S : Setting F) (V : Finset (Place F)) : Prop :=
  ∀ v : FinitePlace F, Sum.inr v ∉ V →
    (inertia v : Set _) ⊆
      closure ((S.localProjection (.inr v)) '' (S.weilInertia v : Set _))

theorem DenseInertiaOutside.mono (h : DenseInertiaOutside S V) (hV : V ⊆ V') :
    DenseInertiaOutside S V' :=
  fun v hv => h v (fun hv' => hv (hV hv'))

/-- It suffices to lift every inertia element, as with the Galois projection
or a Weil projection containing the inertia subgroup. -/
theorem denseInertiaOutside_of_le_range
    (h : ∀ v : FinitePlace F, Sum.inr v ∉ V →
      inertia v ≤ (S.localProjection (.inr v)).toMonoidHom.range) :
    DenseInertiaOutside S V := by
  intro v hv σ hσ
  obtain ⟨w, hw⟩ := h v hv hσ
  apply subset_closure
  refine ⟨w, ?_, hw⟩
  change (S.localProjection (.inr v)).toMonoidHom w ∈ inertia v
  rwa [hw]

/-- A closed local condition checked on Weil inertia holds on Galois inertia. -/
theorem DenseInertiaOutside.subset_of_isClosed (h : DenseInertiaOutside S V)
    {v : FinitePlace F} (hv : Sum.inr v ∉ V)
    {C : Set (Field.absoluteGaloisGroup (AtPlace F (.inr v)))} (hc : IsClosed C)
    (hw : ∀ w ∈ S.weilInertia v, S.localProjection (.inr v) w ∈ C) :
    (inertia v : Set _) ⊆ C :=
  (h v hv).trans (closure_minimal (Set.image_subset_iff.mpr fun {w} hmem => hw w hmem) hc)

/-- Finiteness of Arthur's `E_ell(G,V)` for ordinary global endoscopy. -/
def EllipticFinitenessStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Setting F) (V : Finset (Place F)),
    S.IsAdmissible V → DenseInertiaOutside S V → Finite (S.EellOutside V)

end Langlands.Stabilization.Ordinary
