import Langlands.Ngo.Local.PicardComponentTransport
import Langlands.GroupScheme.Loop.NeutralCosetsProof
import Langlands.Topology.ComponentGroupProof

/-! # Naturality on both geometric Picard component groups -/

noncomputable section

open Langlands.GroupScheme.Loop Langlands.Topology Multiplicative

namespace Langlands.Ngo.Local

universe u v t

private theorem descendTransport {X Y T : Type*} [Group X] [Group Y] [Group T]
    (g : X →* Y) (hg : Function.Surjective g) (c c' : T →* X)
    (hc : Function.MulExact c g) (hc' : Function.MulExact c' g)
    (U : X →* X) (Z : T → T) (h : ∀ z, U (c z) = c' (Z z)) :
    ∃ V : Y →* Y, (∀ x, V (g x) = g (U x)) ∧
      (Function.Bijective U → Function.Surjective Z → Function.Bijective V) := by
  have hk : g.ker ≤ (g.comp U).ker := by
    intro x hx
    obtain ⟨z, rfl⟩ := (hc x).mp hx
    exact (hc' _).mpr ⟨Z z, (h z).symm⟩
  let b : {f : X →* Y // g.ker ≤ f.ker} := ⟨g.comp U, hk⟩
  let V := g.liftOfSurjective hg b
  have hV (x : X) : V (g x) = g (U x) :=
    g.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hg) b x
  refine ⟨V, hV, ?_⟩
  intro hU hZ
  constructor
  · intro y y' he
    obtain ⟨x, rfl⟩ := hg y
    obtain ⟨x', rfl⟩ := hg y'
    have hker : g (U (x / x')) = 1 := by
      rw [← hV, map_div, map_div]
      exact div_eq_one.mpr he
    obtain ⟨z, hz⟩ := (hc' _).mp hker
    obtain ⟨w, rfl⟩ := hZ z
    apply div_eq_one.mp
    rw [← map_div]
    exact (hc _).mpr ⟨w, hU.1 ((h w).trans hz)⟩
  · intro y
    obtain ⟨x, rfl⟩ := hg y
    obtain ⟨x', rfl⟩ := hU.2 x
    exact ⟨g x', hV x'⟩

theorem picardComponentTransport : PicardComponentTransportStatement.{u,v,t} := by
  intro K _ _ ht J G _ _ _ _ _ _ P Q' A H B _ _ p hp g X Y u₀ hg
    D I _ π π' j j' M M' c c' T a a' e e' hc hc' v₀ v₁ hv₀ hv₁ S m Z hv hz
  let : TopologicalSpace H := P.geometricTopology
  let : TopologicalSpace B := Q'.geometricTopology
  let U := e'.symm.toMonoidHom.comp (m.comp e.toMonoidHom)
  have hU (x : X) : e' (U x) = m (e x) := e'.apply_symm_apply _
  have hloop (x) : U (u₀ x) = u₀ (S x) := by
    apply e'.injective
    rw [hU, hv₀, hv₁, hv]
  have hcentre (z : T) : U (e.symm (c z)) = e'.symm (c' (Z z)) := by
    apply e'.injective
    rw [hU, e.apply_symm_apply, e'.apply_symm_apply, hz]
  obtain ⟨V, hV, hbij⟩ := descendTransport g hg (e.symm.toMonoidHom.comp c)
    (e'.symm.toMonoidHom.comp c') hc hc' U Z hcentre
  have hu : Function.Surjective u₀ :=
    (componentProjection_surjective H).comp (picardLoop_surjective J ht)
  have unique (U' : X →* X) (V' : Y →* Y) (hu' : ∀ x, U' (u₀ x) = u₀ (S x))
      (hv' : ∀ y, V' (g y) = g (U' y)) : U' = U ∧ V' = V := by
    have eq : U' = U := by
      apply MonoidHom.ext
      intro y
      obtain ⟨x, rfl⟩ := hu y
      exact (hu' x).trans (hloop x).symm
    refine ⟨eq, MonoidHom.ext fun y => ?_⟩
    obtain ⟨x, rfl⟩ := hg y
    rw [hv', hV, eq]
  refine ⟨U, V, hloop, hV, hU, hcentre, ?_, ?_, unique, ?_⟩
  · intro d hd y
    rw [hV, hd]
    apply congrArg g
    apply e'.injective
    rw [hU, e.apply_symm_apply, e'.apply_symm_apply]
  · intro hm hZ
    have hb : Function.Bijective U := e'.symm.bijective.comp (hm.comp e.bijective)
    exact ⟨hb, hbij hb hZ⟩
  · intro r s hr hs hrS hsp
    apply unique
    · intro x
      exact congrArg (componentProjection H) (hrS x)
    · intro y
      obtain ⟨h, rfl⟩ := componentProjection_surjective H y
      exact congrArg (componentProjection B) (hsp h)

end Langlands.Ngo.Local
