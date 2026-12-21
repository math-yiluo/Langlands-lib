import Langlands.Stabilization.Geometric.Descent.JordanPart
import Langlands.Stabilization.Geometric.Descent.RationalOrbit

/-! # The semisimple class of an orbital distribution -/

noncomputable section

universe u

open Langlands.Global
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}

namespace GlobalCentralTorus

/-- A tuple and its semisimple part before passing to orbits. -/
def JordanPair (G : GlobalKGroup F) {S : Finset (Place F)}
    (j : G.Indices S) (x s : G.ComponentPoints S j) : Prop :=
  ∀ v : S, ((G.localGroup v.val).component (j v)).HasSemisimplePart (x v) (s v)

variable {j : G.Indices S} {x s t : G.ComponentPoints S j}
    {H : ∀ k : G.Indices S, Subgroup (G.ComponentPoints S k)} {c d e : Set (G.Points S)}

theorem JordanPair.unique (hs : JordanPair G j x s) (ht : JordanPair G j x t) : s = t :=
  funext fun v => (hs v).unique (ht v)

theorem JordanPair.translate (hs : JordanPair G j x s) (z : Z.Points S)
    (h : G.ComponentPoints S j) : JordanPair G j
      (Z.embedAt S j z * MulAut.conj h x) (Z.embedAt S j z * MulAut.conj h s) := by
  intro v
  exact (Z.localTorus v.val).hasSemisimplePart_embed (j v) (z v) ((hs v).conj (h v))

/-- Recover the whole semisimple class by taking Jordan parts of all points
of the given orbit. -/
theorem HasSemisimpleClass.mem_iff (hc : Z.HasSemisimpleClass H c d) :
    (⟨j, s⟩ : G.Points S) ∈ d ↔
      ∃ y : G.ComponentPoints S j, (⟨j, y⟩ : G.Points S) ∈ c ∧ JordanPair G j y s := by
  obtain ⟨k, x₀, s₀, rfl, rfl, hp⟩ := hc
  have h₀ : JordanPair G k x₀ s₀ := hp
  constructor
  · rintro ⟨z, h, he⟩
    obtain rfl : k = j := (congrArg Sigma.fst he).symm
    have he' := (Sigma.mk.inj he).2
    rw [eq_of_heq he']
    exact ⟨_, ⟨z, h, rfl⟩, h₀.translate z h⟩
  · rintro ⟨y, ⟨z, h, he⟩, hy⟩
    obtain rfl : k = j := (congrArg Sigma.fst he).symm
    have he' := (Sigma.mk.inj he).2
    rw [eq_of_heq he'] at hy
    exact ⟨z, h, congrArg (Sigma.mk k) (hy.unique (h₀.translate z h))⟩

theorem HasSemisimpleClass.unique (hd : Z.HasSemisimpleClass H c d)
    (he : Z.HasSemisimpleClass H c e) : d = e := by
  ext ⟨j, s⟩
  rw [hd.mem_iff, he.mem_iff]

/-- The well-defined semisimple class of an orbital class. -/
def Character.OrbitalClass.semisimpleClass (a : ζ.OrbitalClass S) : ζ.SS S :=
  a.property.choose

theorem Character.OrbitalClass.semisimpleClass_eq (a : ζ.OrbitalClass S) (b : ζ.SS S)
    (hb : Z.HasSemisimpleClass (Z.domain S) a.val b.val) : a.semisimpleClass = b :=
  Subtype.ext (HasSemisimpleClass.unique a.property.choose_spec hb)

end GlobalCentralTorus

variable {T : GeometricTests ζ S} (D : DistributionBasis ζ S T)

theorem DistributionBasis.semisimple_orbital (a : ζ.OrbitalClass S) :
    D.semisimple (D.orbital a) = a.semisimpleClass :=
  (a.semisimpleClass_eq _ (D.orbitalPart a)).symm

namespace Descent.RationalOrbit

variable (a : RationalOrbit ζ S)

theorem semisimpleClass_orbitalClass : a.orbitalClass.semisimpleClass = a.semisimpleClass :=
  a.orbitalClass.semisimpleClass_eq a.semisimpleClass
    ⟨G.indices S a.i, ⟨_, Z.rationalAt_mem_domain a.arch a.bounded⟩,
      ⟨_, Z.rationalAt_mem_domain a.arch a.boundedSS⟩, rfl, rfl, a.atPlaces⟩

theorem semisimple_orbital : D.semisimple (D.orbital a.orbitalClass) = a.semisimpleClass :=
  (D.semisimple_orbital _).trans a.semisimpleClass_orbitalClass

theorem mem_Γunip_of_one (hs : a.s = 1) : D.orbital a.orbitalClass ∈ D.Γunip := by
  change Z.IsIdentityClass (Z.domain S) (D.semisimple _).val
  rw [a.semisimple_orbital D]
  refine ⟨G.indices S a.i, ?_⟩
  change Z.orbit (Z.domain S) (G.indices S a.i) (G.rationalAt S a.i a.s) = _
  rw [hs, map_one]

end Descent.RationalOrbit
end Langlands.Stabilization.Geometric
