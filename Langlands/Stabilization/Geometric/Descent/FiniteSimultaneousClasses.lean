import Langlands.Stabilization.Geometric.Descent.SimultaneousClass
import Langlands.Stabilization.Geometric.Descent.IndexedPairs
import Langlands.Stabilization.Geometric.Descent.LocalizeDescendant
import Langlands.Stabilization.Geometric.UnipotentLocalClasses

/-! # Finiteness of simultaneous classes over semisimple classes -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open CategoryTheory Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent.SimultaneousClass

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G} {i : G.Index} {s : (G.component i).points} {l : H.Index}

private theorem local_inclusion (E : GlobalDescendant q s H l) (S : Finset (Place F))
    (u : (H.component l).points) : (E.localDescendant S).inclusion (H.rationalAt S l u) =
      G.rationalAt S i (rationalPoints.map E.inclusion u) := by
  funext v
  change rationalPoints.map ((E.localDescendant S).map v) (rationalPoints.map
    ((H.localization v.val).component l).iso.hom (rationalExtend F (AtPlace F v.val) _ u)) =
    rationalPoints.map ((G.localization v.val).component i).iso.hom
      (rationalExtend F (AtPlace F v.val) _ (rationalPoints.map E.inclusion u))
  rw [rationalExtend_map]
  have h := congrArg (fun f => rationalPoints.map f (rationalExtend F (AtPlace F v.val) _ u))
    (E.isLocalization S v)
  simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using h

/-- A rational unipotent class of the descendant determines a simultaneous
class by multiplying a representative by the fixed semisimple lift. -/
def ofUnipotent (E : GlobalDescendant q s H l) (hs : (G.component i).Semisimple s)
    (K : ∀ i, Levels (G.component i).G) (b : ↥(UnipotentIndices H S l)) :
    SimultaneousClass q S K :=
  ofPair q S K ⟨i, s, E.pairEquiv rationalComponentRatio hs
    ⟨UnipotentIndices.rep b, UnipotentIndices.unipotent b⟩⟩

theorem ofUnipotent_eq (E : GlobalDescendant q s H l) (hs : (G.component i).Semisimple s)
    (K : ∀ i, Levels (G.component i).G) (b : ↥(UnipotentIndices H S l)) (p : RationalPair G i s)
    (h : IsConj (H.rationalAt S l (E.factor p)) (H.rationalAt S l (UnipotentIndices.rep b))) :
    ofPair q S K ⟨i, s, p⟩ = ofUnipotent E hs K b := by
  obtain ⟨k, hk⟩ := isConj_iff.mp h
  let d := E.localDescendant S
  apply ofPair_eq_iff.mpr
  apply sameRationalClass_iff.mpr
  refine ⟨1, Subgroup.one_mem _, 1, by simp, d.inclusion k,
    (d.inNeutral_iff rationalComponentRatio _).mpr ⟨k, rfl⟩, ?_⟩
  change MulAut.conj (d.inclusion k * G.rationalAt S i 1) (p.unipotentAt S) =
    G.rationalAt S i (s⁻¹ * (s * rationalPoints.map E.inclusion (UnipotentIndices.rep b)))
  rw [map_one, mul_one, RationalPair.unipotentAt, (E.factor_eq_iff p _).mp rfl,
    inv_mul_cancel_left, inv_mul_cancel_left, ← local_inclusion E S,
    ← local_inclusion E S]
  simpa only [MulAut.conj_apply, map_mul, map_inv] using congrArg d.inclusion hk

/-- The fibre over a bounded semisimple lift is covered by rational unipotent
classes up to conjugacy at the places of `S`. -/
theorem finite_fibre (E : GlobalDescendant q s H l) (hs : (G.component i).Semisimple s)
    (hb : BoundedOutside S s) (hK : HyperspecialOutside S (K i))
    (hu : (UnipotentIndices H S l).Finite) :
    {c ∈ atLabel q e K | c.project = ⟨q.index i, RationalSS.ofPoint
      (rationalPoints.map (q.map i) s) (hs.map (q.map i))⟩}.Finite := by
  let := hu.to_subtype
  apply (Set.finite_range (ofUnipotent (S := S) E hs K)).subset
  rintro _ ⟨⟨p, _, hm, rfl⟩, he⟩
  obtain ⟨a, _, ha⟩ := p.pair.normalize (q := q) hs p.arch hK p.boundedSS.descent hb hm he
  obtain ⟨b, hb'⟩ := UnipotentIndices.covers (S := S) (E.unipotent_factor a)
  exact ⟨b, ((ofPair_eq_iff.mpr ha).trans (ofUnipotent_eq E hs K b a hb')).symm⟩

/-- One bounded lift of each semisimple class occurring at the label,
with a descendant having finitely many rational unipotent classes at `S`. -/
def FiniteFactors (q : GlobalCentralExtension G Q) {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} (e : A.Γ)
    (K : ∀ i, Levels (G.component i).G) : Prop :=
  ∀ t ∈ project '' atLabel q e K, ∃ (i : G.Index) (s : (G.component i).points)
    (hs : (G.component i).Semisimple s), BoundedOutside S s ∧
    t = ⟨q.index i, RationalSS.ofPoint (rationalPoints.map (q.map i) s) (hs.map (q.map i))⟩ ∧
    ∃ (H : GlobalKGroup F) (l : H.Index), Nonempty (GlobalDescendant q s H l) ∧
      (UnipotentIndices H S l).Finite

theorem finiteFactors_of_orbits (h : ∀ p : RationalOrbit χ S, A.orbital p.orbitalClass = e →
    p.pair.Meets S (K p.i) → ∃ (H : GlobalKGroup F) (l : H.Index),
      Nonempty (GlobalDescendant q p.s H l) ∧ H.FiniteLocalUnipotent) : FiniteFactors q e K := by
  rintro _ ⟨_, ⟨p, he, hm, rfl⟩, rfl⟩
  obtain ⟨H, l, hE, hu⟩ := h p he hm
  exact ⟨p.i, p.s, p.jordan.1, p.boundedSS.descent, rfl, H, l, hE,
    UnipotentIndices.finite (hu.representatives S) l⟩

theorem finite_iff_project (hK : ∀ i, HyperspecialOutside S (K i)) (h : FiniteFactors q e K) :
    (atLabel q e K).Finite ↔ (project '' atLabel q e K).Finite := by
  refine ⟨fun hf => hf.image _, fun hf => ?_⟩
  have fibres (t) (ht : t ∈ project '' atLabel q e K) :
      {c ∈ atLabel q e K | c.project = t}.Finite := by
    obtain ⟨i, s, hs, hb, rfl, H, l, ⟨E⟩, hu⟩ := h t ht
    exact finite_fibre E hs hb (hK i) hu
  apply (hf.biUnion fibres).subset
  intro c hc
  exact Set.mem_iUnion₂.mpr ⟨c.project, ⟨c, hc, rfl⟩, hc, rfl⟩

end Langlands.Stabilization.Geometric.Descent.SimultaneousClass
