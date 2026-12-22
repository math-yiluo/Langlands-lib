import Langlands.Stabilization.Geometric.UnipotentUnitFibre
import Langlands.Stabilization.Geometric.RationalUnipotentOrbitProof

/-! # Comparing rational lifts over one unipotent orbital label -/

noncomputable section

open Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

open Descent GlobalCentralTorus

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
  {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}

/-- Read both Jordan factors from an equality of tagged representatives. -/
private theorem translate_parts {j k : G.Indices S} {x s : G.ComponentPoints S j}
    {y r : G.ComponentPoints S k} (hx : JordanPair G j x s) (hy : JordanPair G k y r)
    {t : Z.Points S} {h : G.ComponentPoints S j}
    (he : (⟨k, y⟩ : G.Points S) = ⟨j, Z.embedAt S j t * MulAut.conj h x⟩) :
    (⟨k, r⟩ : G.Points S) = ⟨j, Z.embedAt S j t * MulAut.conj h s⟩ ∧
      (⟨k, r⁻¹ * y⟩ : G.Points S) = ⟨j, MulAut.conj h (s⁻¹ * x)⟩ := by
  obtain rfl : k = j := congrArg Sigma.fst he
  have ey : y = Z.embedAt S k t * MulAut.conj h x := eq_of_heq (Sigma.mk.inj he).2
  subst y
  have er := hy.unique (hx.translate t h)
  subst r
  refine ⟨rfl, ?_⟩
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, map_mul, map_inv]

private theorem tagged_embed_injective {j k : G.Indices S} {v w : Z.Points S}
    (h : (⟨k, Z.embedAt S k v⟩ : G.Points S) = ⟨j, Z.embedAt S j w⟩) : v = w := by
  obtain rfl : k = j := congrArg Sigma.fst h
  exact Z.embedAt_injective S k (eq_of_heq (Sigma.mk.inj h).2)

theorem unipotentUnitFibre : UnipotentUnitFibreStatement.{u} := by
  intro F _ _ G Z ζ S T D K hK a b ha hab
  have hb : D.orbital b.orbitalClass ∈ D.Γunip := hab ▸ ha
  have ha' := rationalUnipotentOrbit D a (K a.i) (hK a.i)
  have hb' := rationalUnipotentOrbit D b (K b.i) (hK b.i)
  obtain ⟨p, hp, _⟩ := ha'.1.mp ha
  obtain ⟨q, hq, _⟩ := hb'.1.mp hb
  have ep := (a.unipotent_normalize_iff p.val).mp hp
  have eq := (b.unipotent_normalize_iff q.val).mp hq
  have hm := b.mem_orbitalClass
  rw [← D.orbital.injective hab] at hm
  obtain ⟨t, h, he⟩ := hm
  have hi : a.i = b.i := G.oneToOne S a.arch (congrArg Sigma.fst he).symm
  let z := q.val * p.val⁻¹
  have hz : z ∈ centralUnits S (Z.embed a.i) (K a.i) := by
    apply Subgroup.mul_mem _ _ (Subgroup.inv_mem _ p.property)
    rw [hi]
    exact q.property
  have es : (⟨b.i, b.s⟩ : Σ i, (G.component i).points) =
      ⟨a.i, rationalPoints.map (Z.embed a.i) z * a.s⟩ := by
    dsimp only [z]
    rw [map_mul, map_inv, ep, inv_mul_cancel_right, hi, eq]
  have htrans : ∀ (w : Z.Points S) (g : G.ComponentPoints S (G.indices S a.i)),
      (⟨G.indices S b.i, G.rationalAt S b.i b.x⟩ : G.Points S) =
        ⟨G.indices S a.i, Z.embedAt S (G.indices S a.i) w *
          MulAut.conj g (G.rationalAt S a.i a.x)⟩ → w = Z.rationalAt S z := by
    intro w g hw
    have hs := (translate_parts a.atPlaces b.atPlaces hw).1
    rw [← ep, ← eq, ← Z.embedAt_rationalAt, ← Z.embedAt_rationalAt, Z.conj_embedAt,
      ← map_mul] at hs
    have ew := tagged_embed_injective hs
    dsimp only [z]
    rw [map_mul, map_inv, ew, mul_inv_cancel_right]
  refine ⟨hi, ⟨z, hz⟩, ⟨es, ⟨h, ?_, ?_⟩, htrans⟩, ?_⟩
  · rw [htrans t h.val he] at he
    exact he
  · rw [map_mul, map_inv, map_mul, map_inv]
    exact (translate_parts a.atPlaces b.atPlaces he).2
  · intro u hu
    apply Subtype.ext
    apply Z.toCentralTorus.embed_injective a.i
    exact mul_right_cancel (eq_of_heq (Sigma.mk.inj (hu.1.symm.trans es)).2)

end Langlands.Stabilization.Geometric
