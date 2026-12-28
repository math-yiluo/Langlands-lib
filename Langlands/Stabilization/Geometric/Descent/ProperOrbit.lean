import Langlands.Stabilization.Geometric.Descent.ProperMatching
import Langlands.Stabilization.Geometric.Descent.StableOrbitTransport

/-! # Local and global orbits in the auxiliary Jordan fibre -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.ProperRow.Model

variable {F : Type} [Field F] [NumberField F] {M : CoefficientSystem.{0,0,0,0} F}
    {W : M.Resolved} {A : CoefficientCase.{0,0,0,0} F} {a : A.D.Γ} {ha : A ∈ W.cases}
    {x y : ↥(properRows A a)} (X : Model ha x) (d : X.Lifts)

abbrev localSet := (X.row d).slice.compatible.localOrbit (X.row d).slice.surjective

abbrev globalSet := (X.row d).slice.compatible.globalOrbit (X.row d).slice.surjective
  ((aux x).extension.index X.B.i) (X.Y.rep d.val).image
  ((aux x).extension.quotientAt_eq A.V X.B.i (X.Y.rep d.val).s)

private theorem injective_change {S : Finset (Place F)} {J K : StableLeviLabel.{0,0,0,0} F S}
    (h : J = K) : Function.Injective (show ↥J.B.D.Δ → ↥K.B.D.Δ from h ▸ id) := by
  subst K
  exact Function.injective_id

/-- The original pair identifies exactly the local orbit. -/
theorem pair_iff (u v : X.Unipotent d) : X.pair d u = X.pair d v ↔ u ∈ X.localSet d v := by
  have h := (X.row d).slice.R.stable_eq_iff (X.row d).slice.compatible
    (X.row d).slice.surjective u v
  rw [← h, ← (X.row d).slice.stableIndex_eval, ← (X.row d).slice.stableIndex_eval]
  constructor
  · intro hp
    have hj : X.jordan d u = X.jordan d v :=
      injective_change X.identifies (eq_of_heq (Sigma.mk.inj hp).2)
    exact congrArg X.D.endoscopic (congrArg Subtype.val hj)
  · intro he
    have hi : (X.row d).slice.stableIndex u = (X.row d).slice.stableIndex v :=
      (X.D.B X.e.1).injective (Subtype.ext he)
    have hj : X.jordan d u = X.jordan d v := Subtype.ext (congrArg (Sigma.mk X.e.1) hi)
    unfold pair
    rw [hj]

private theorem self_mem {H T : Type*} [Group H] (ρ : H →* Equiv.Perm T) (u : T) :
    u ∈ Set.range (fun g => ρ g u) := by
  refine ⟨1, ?_⟩
  change ρ 1 u = u
  rw [map_one]
  rfl

theorem base_mem : (X.row d).a ∈ (X.row d).indices :=
  (Set.Finite.mem_toFinset _).mpr (self_mem _ _)

private theorem singleton_orbit {H T : Type*} [Group H] (ρ : H →* Equiv.Perm T)
    (hs : Subsingleton H) {u v : T} (h : u ∈ Set.range (fun g => ρ g v)) : u = v := by
  obtain ⟨g, rfl⟩ := h
  change ρ g v = v
  rw [hs.elim g 1, map_one]
  rfl

private theorem local_eq {G H Q : GlobalKGroup F} {S : Finset (Place F)}
    {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {D : DistributionBasis χ S T} {e : D.ΔE}
    {i : G.Index} {s : (G.component i).points} {l : H.Index} {E : GlobalDescendant q s H l}
    (Y : StableSliceData.{0,0,0,0} D e E)
    (hc : ConnectedSpace (fullCentralizer (Q.component (q.index i)).reductive
      (rationalPoints.map (q.map i) s)).group.X.left)
    {u v : ↥Y.D.Δunip} (h : u ∈ Y.compatible.localOrbit Y.surjective v) : u = v := by
  have hs := subsingleton_localStableComponents (y := q.quotientAt S i s)
    (connected_localCentralizer (q.index i) _ _ (q.quotientAt_eq S i s) hc)
  exact singleton_orbit (Y.compatible.action Y.surjective) hs h

/-- At a connected full centralizer an auxiliary pair has just one
 stable unipotent coordinate. -/
theorem pair_injective (hc : ConnectedSpace (fullCentralizer
    ((aux x).base.component ((aux x).extension.index X.B.i)).reductive
    (X.Y.rep d.val).image).group.X.left) : Function.Injective (X.pair d) := by
  intro u v he
  exact local_eq (X.row d).slice hc ((X.pair_iff d u v).mp he)

namespace Match

variable {X d} {Y : Model ha y} {e : Y.Lifts} (L : X.Match d Y e)

/-- Compatibility of the diagonal component actions via matching tests. -/
abbrev Actions := StableOrbitTransport L.transport.basis ((X.row d).E.localDescendant A.V)
  ((Y.row e).E.localDescendant A.V) ((aux x).extension.quotientAt_eq A.V X.B.i (X.Y.rep d.val).s)
  ((aux y).extension.quotientAt_eq A.V Y.B.i (Y.Y.rep e.val).s)

def baseImage := L.image ⟨(X.row d).a, X.base_mem d⟩

theorem fibre (u : Y.Unipotent e) : Y.pair e u = x.val.val.1 ↔ u ∈ Y.localSet e L.baseImage := by
  rw [← Y.pair_iff, baseImage, L.original]

/-- Matching the component actions identifies the transported orbit
 with the entire global orbit of the base image. -/
theorem range_image (O : L.Actions) : Set.range L.image = Y.globalSet e L.baseImage := by
  have he := O.orbit (X.row d).slice.compatible (Y.row e).slice.compatible
    (X.row d).slice.surjective (Y.row e).slice.surjective (X.row d).a
  refine Eq.trans ?_ he
  ext u
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v.val, (Set.Finite.mem_toFinset _).mp v.property, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v, (Set.Finite.mem_toFinset _).mpr hv⟩, rfl⟩

end Match
end Langlands.Stabilization.Geometric.Descent.ProperRow.Model
