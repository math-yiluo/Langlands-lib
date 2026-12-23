import Langlands.Stabilization.Geometric.Descent.RationalUnipotentLift
import Langlands.Stabilization.Geometric.RationalUnipotentOrbitProof
import Langlands.Stabilization.Geometric.RationalUnipotentRatio
import Langlands.Stabilization.Geometric.UnipotentLifts

/-! # Removing central factors from the unipotent coefficient rows -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r t

namespace Langlands.Stabilization.Geometric.Descent

attribute [local instance] GeometricTests.partTopology

variable {F : Type u} [Field F] [NumberField F] {H : GlobalKGroup F}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T} {k : H.Indices S}
    {B : Type t} (P : D.UnipotentLifts B)

/-- Unipotent representatives with the same measure and coordinates as the raw rows. -/
structure NormalizedRows (P : D.UnipotentLifts B) (k : H.Indices S) where
  lift : B → UnipotentLift D k
  point : ∀ b, (⟨k, (lift b).point.val⟩ : H.Points S) =
    ⟨H.indices S (P.rep b).i, H.rationalAt S (P.rep b).i ((P.rep b).s⁻¹ * (P.rep b).x)⟩
  detects : ∀ b, (lift b).DetectsConjugacy
  orbit : ∀ b, (lift b).orbit = (P.rep b).orbitalClass
  measure : ∀ b, HEq (lift b).measure.ν (P.measure b).ν
  ratio : ∀ b, (lift b).ratio = P.ratio b

namespace RationalOrbit

variable (a : RationalOrbit ζ S)

theorem indices_eq_of_mem_unipAt (ha : D.orbital a.orbitalClass ∈ D.ΓunipAt k) :
    H.indices S a.i = k := by
  change (D.semisimple (D.orbital a.orbitalClass)).val = Z.orbit (Z.domain S) k 1 at ha
  rw [a.semisimple_orbital D] at ha
  have h := a.mem_semisimpleClass
  rw [ha] at h
  obtain ⟨_, _, he⟩ := h
  exact congrArg Sigma.fst he

variable {K : Levels (H.component a.i).G} (hK : HyperspecialOutside S K)
    (ha : D.orbital a.orbitalClass ∈ D.Γunip)

include hK ha in
theorem normalize_outside :
    (H.component a.i).Unipotent (a.s⁻¹ * a.x) ∧
    classStabilizer (Z.central a.i) a.x = ⊥ ∧
    ∀ g, ConjugatesOutside S K a.x g ↔ ConjugatesOutside S K (a.s⁻¹ * a.x) g := by
  have h := rationalUnipotentOrbit D a K hK
  obtain ⟨z, hz, _⟩ := h.1.mp ha
  have he := h.2.2 z.val hz
  rw [← he.1]
  exact ⟨hz, h.2.1 ha, he.2.2.1⟩

include hK in
theorem normalizedLift_exists (hR : RationalUnipotentRatioStatement.{u})
    (hζ : ζ.TrivialOnBoundedOutside S) (hk : D.orbital a.orbitalClass ∈ D.ΓunipAt k)
    {m : OrbitalLift.QuotientMeasure a.heightPoint} {r : ℂˣ} (hm : a.HasOrbitalRatio D m r) :
    ∃ l : UnipotentLift D k,
      (⟨k, l.point.val⟩ : H.Points S) =
        ⟨H.indices S a.i, H.rationalAt S a.i (a.s⁻¹ * a.x)⟩ ∧
      l.DetectsConjugacy ∧ l.orbit = a.orbitalClass ∧ HEq l.measure.ν m.ν ∧ l.ratio = r := by
  have hi := a.indices_eq_of_mem_unipAt hk
  subst k
  have ha := D.ΓunipAt_subset _ hk
  obtain ⟨_, y, hy, ⟨n, hn⟩, hr⟩ := hR D a hK hζ ha m
  have h := rationalUnipotentOrbit D a K hK
  obtain ⟨z, hz, _⟩ := h.1.mp ha
  have he := h.2.2 z.val hz
  have hu := he.2.2.2.2
  rw [he.1, ← hy] at hu
  let l : UnipotentLift D (H.indices S a.i) :=
    ⟨y, hu.1, a.orbitalClass, hk, n, r, ((hr n hn).2 r).mp hm⟩
  refine ⟨l, congrArg (Sigma.mk (H.indices S a.i)) hy, ?_, rfl, hn, rfl⟩
  intro x hx hx'
  obtain ⟨g, hg⟩ := (hu.2 x hx).mp hx'
  exact IsConj.symm (isConj_iff.mpr ⟨g.val, hg.symm⟩)

end RationalOrbit

namespace NormalizedRows

def ofRatios (K : ∀ i, Levels (H.component i).G) (hK : ∀ i, HyperspecialOutside S (K i))
    (hR : RationalUnipotentRatioStatement.{u}) (hζ : ζ.TrivialOnBoundedOutside S)
    (hk : ∀ b, D.orbital (P.rep b).orbitalClass ∈ D.ΓunipAt k) : NormalizedRows P k := by
  choose l hp hd ho hm hr using fun b =>
    (P.rep b).normalizedLift_exists (hK _) hR hζ (hk b) (P.realizes b)
  exact ⟨l, hp, hd, ho, hm, hr⟩

variable {P} (N : NormalizedRows P k)

theorem label_val (b : B) : (N.lift b).label.val = D.orbital (P.rep b).orbitalClass :=
  congrArg D.orbital (N.orbit b)

theorem projectsAt_iff [Fintype B] (C : CoefficientFamilies.{u,v,w,r} D) (a : B → ℂ)
    (e : ↥(D.ΓunipAt k)) : P.ProjectsAt C a e.val ↔ C.aEll e.val =
      ∑ b with (N.lift b).label = e, a b * ((N.lift b).ratio : ℂ) := by
  rw [P.projectsAt_iff]
  simp only [← Subtype.val_inj, N.label_val, N.ratio]

end NormalizedRows
end Langlands.Stabilization.Geometric.Descent
