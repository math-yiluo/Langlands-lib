import Langlands.Stabilization.Geometric.Descent.BasisTransport
import Langlands.Stabilization.Geometric.Descent.StableOrbit

/-! # Transport of the global stable orbit by local pullback -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {H H' : GlobalKGroup F}
    {Z : GlobalCentralTorus H} {Z' : GlobalCentralTorus H'}
    {ζ : Z.Character} {ξ : Z'.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {U : GeometricTests ξ S}
    {D : DistributionBasis ζ S T} {E : DistributionBasis ξ S U}

namespace BasisTransport

variable (P : BasisTransport D E)
    (hp : ∀ p, ζ.IsUnipotentPart S p → ξ.IsUnipotentPart S (P.part p))

/-- Restrict the endoscopic basis map to stable indices over the identity. -/
def onUnipotents : ↥D.Δunip ↪ ↥E.Δunip where
  toFun a := ⟨P.endoscopic a.val, (E.mem_ΔEunipSupport_iff_part _).mpr
    (hp _ ((D.mem_ΔEunipSupport_iff_part _).mp a.property.1)),
    (P.stable_iff _).mpr a.property.2⟩
  inj' _ _ h := Subtype.ext (P.endoscopic.injective (congrArg Subtype.val h))

theorem onUnipotents_apply (a : ↥D.Δunip) (f : T.space) :
    E.stableUnip (P.onUnipotents hp a) (P.test f) = D.stableUnip a f :=
  P.extended a.val.1 a.val.2 f

end BasisTransport

variable {G Q G' Q' : GlobalKGroup F} {j : G.Indices S} {j' : G'.Indices S}
    {k : H.Indices S} {k' : H'.Indices S}
    {q : GlobalCentralExtension G Q} {q' : GlobalCentralExtension G' Q'}
    {x : Q.ComponentPoints S (q.indicesAt S j)} {x' : Q'.ComponentPoints S (q'.indicesAt S j')}
    {i : Q.Index} {i' : Q'.Index} {s : (Q.component i).points} {s' : (Q'.component i').points}

/-- Compare automorphisms realizing the two diagonal components on tests.
Only one pair of realizations is required for each global component. -/
structure StableOrbitTransport (P : BasisTransport D E)
    (d : LocalDescendant q x k) (d' : LocalDescendant q' x' k')
    (hx : (⟨q.indicesAt S j, x⟩ : Q.Points S) = ⟨Q.indices S i, Q.rationalAt S i s⟩)
    (hx' : (⟨q'.indicesAt S j', x'⟩ : Q'.Points S) = ⟨Q'.indices S i', Q'.rationalAt S i' s'⟩) where
  identity : ∀ p, ζ.IsUnipotentPart S p → ξ.IsUnipotentPart S (P.part p)
  components : StableComponents (Q.component i).reductive s ≃*
    StableComponents (Q'.component i').reductive s'
  compatible : ∀ c, ∃ (a : d.stablePairs) (b : d'.stablePairs),
    d.stableProjection a = stableDiagonalAt Q S i s _ hx c ∧
    d'.stableProjection b = stableDiagonalAt Q' S i' s' _ hx' (components c) ∧
    ∀ f t, StablePullback d a f t → StablePullback d' b (P.test f) (P.test t)

namespace StableOrbitTransport

variable {P : BasisTransport D E} {d : LocalDescendant q x k} {d' : LocalDescendant q' x' k'}
    {hx : (⟨q.indicesAt S j, x⟩ : Q.Points S) = ⟨Q.indices S i, Q.rationalAt S i s⟩}
    {hx' : (⟨q'.indicesAt S j', x'⟩ : Q'.Points S) = ⟨Q'.indices S i', Q'.rationalAt S i' s'⟩}
    (L : StableOrbitTransport P d d' hx hx') (h : StableCompatible d D) (h' : StableCompatible d' E)
    (hs : Function.Surjective d.stableProjection) (hs' : Function.Surjective d'.stableProjection)

/-- Equivariance on indices follows from compatibility of pullbacks. -/
theorem action (c : StableComponents (Q.component i).reductive s) (a : ↥D.Δunip) :
    P.onUnipotents L.identity (h.globalAction hs i s hx c a) =
      h'.globalAction hs' i' s' hx' (L.components c) (P.onUnipotents L.identity a) := by
  obtain ⟨g, g', hg, hg', ht⟩ := L.compatible c
  change P.onUnipotents L.identity (h.action hs (stableDiagonalAt Q S i s _ hx c) a) =
    h'.action hs' (stableDiagonalAt Q' S i' s' _ hx' (L.components c)) _
  rw [← hg, ← hg', h.action_projection, h'.action_projection]
  apply E.stableUnip.injective
  apply LinearMap.ext
  intro f'
  obtain ⟨f, rfl⟩ := P.test.surjective f'
  obtain ⟨g₀, hg₀, hn⟩ := h.represents f
  obtain ⟨t, hgt⟩ := h.tests g g₀ hg₀
  have hn' : P.test f - P.test g₀ ∈ E.stablyNull := by
    have hm : P.test (f - g₀) = P.test f - P.test g₀ := P.test.map_sub f g₀
    rw [← hm]
    exact (P.null _).mpr hn
  rw [StableCompatible.stableUnip_eq _ hn', StableCompatible.stableUnip_eq
    (h'.translate _ _) hn', h'.translate_apply _ _ (ht _ _ hgt),
    P.onUnipotents_apply, P.onUnipotents_apply, h.translate_apply _ _ hgt]

theorem orbit (a : ↥D.Δunip) :
    P.onUnipotents L.identity '' h.globalOrbit hs i s hx a =
      h'.globalOrbit hs' i' s' hx' (P.onUnipotents L.identity a) := by
  ext b
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨L.components c, (L.action h h' hs hs' c a).symm⟩
  · rintro ⟨c', rfl⟩
    obtain ⟨c, rfl⟩ := L.components.surjective c'
    exact ⟨_, ⟨c, rfl⟩, L.action h h' hs hs' c a⟩

/-- Sum over distinct labels, retaining the full order of the component group. -/
theorem normalized (C : CoefficientFamilies.{u,v,w,r} D) (C' : CoefficientFamilies.{u,v,w,r} E)
    (hH : H.toMultipleGroup.IsQuasiSplit) (hH' : H'.toMultipleGroup.IsQuasiSplit)
    (hc : ∀ b : ↥D.Δunip, C.bEll hH b.val = C'.bEll hH' (P.endoscopic b.val)) (a : ↥D.Δunip) :
    h.normalizedOrbit hs i s hx C hH a =
      h'.normalizedOrbit hs' i' s' hx' C' hH' (P.onUnipotents L.identity a) := by
  have he : (h.globalOrbit_finite hs i s hx a).toFinset.map (P.onUnipotents L.identity) =
      (h'.globalOrbit_finite hs' i' s' hx' (P.onUnipotents L.identity a)).toFinset := by
    ext b
    rw [Finset.mem_map, Set.Finite.mem_toFinset, ← L.orbit h h' hs hs' a]
    simp only [Set.Finite.mem_toFinset, Set.mem_image]
  unfold StableCompatible.normalizedOrbit
  rw [Nat.card_congr L.components.toEquiv, ← he, Finset.sum_map]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun b _ => hc b)

end StableOrbitTransport
end Langlands.Stabilization.Geometric.Descent
