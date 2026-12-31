import Langlands.Endoscopy.GeometricTransfer.TwistedTraceFinite
import Langlands.Endoscopy.SimultaneousTransfer.TwistedClassZariskiClosed
import Langlands.Endoscopy.SimultaneousTransfer.GeometricClassClosedReduction

/-! # Geometric conjugacy of semisimple parts via finite trace coordinates -/

noncomputable section
open Set CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Endoscopy.GeometricTransfer.TwistedTrace
open SimultaneousTransfer Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

universe u
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} {α : G ≅ G}
local notation "K" => AlgebraicClosure F
local notation "extG" => rationalExtend F (AlgebraicClosure F) G
local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

/-- A determining family on the group over the algebraic closure. -/
structure Coordinates (α : G ≅ G) where
  traces : Family ((bc).mapIso α)

def coordinates (hG : IsConnectedReductive G) (α : G ≅ G) : Coordinates α := by
  have h := hG.baseChange_toAlgebraicClosure
  have := h.smooth
  have := h.isAffineHom
  have : IsAffine ((bc).obj G).X.left := isAffine_of_isAffineHom ((bc).obj G).X.hom
  exact ⟨family _⟩

namespace Coordinates
variable (D : Coordinates α)

abbrev size := D.traces.size

def value (x : rationalPoints G) (i : Fin D.size) : K := read (D.traces.test i) x

theorem geometric {x y : rationalPoints G} (h : geometricConjugate α x y) :
    D.value y = D.value x := funext fun i => TwistedTrace.geometric (D.traces.test i) h

theorem eq_iff_character {x y : rationalPoints G} : D.value x = D.value y ↔
    character α x = character α y := by
  exact D.traces.eq_iff.trans ⟨fun h => funext h, fun h => congrFun h⟩

variable [CharZero F] (hG : IsConnectedReductive G) (ha : FiniteGeometricOuterOrder α)

include hG in
theorem jordan : JordanParameter α D.value where
  decomposes x := by rw [overSemisimple_eq_preimage hG]; exact mem_univ _
  constant s hs g hg hu := funext fun i => (read_jordan (D.traces.test i) hG).constant s hs g hg hu

include hG ha in
theorem closed {p : rationalPoints G} (hp : TwistedSemisimple α p) :
    ClosedOrbit ((bc).mapIso α) (extG p) := by
  have h := hG.baseChange_toAlgebraicClosure
  have := h.smooth
  have := h.isAffineHom
  have : IsAffine ((bc).obj G).X.left := isAffine_of_isAffineHom ((bc).obj G).X.hom
  have hadj : ((bc).mapIso (adjointAt α p)).hom =
      (adjointAt ((bc).mapIso α) (extG p)).hom := by
    simp only [adjointAt, Functor.mapIso_hom, Iso.trans_hom, Functor.map_comp]
    rw [baseChange_innerIso_hom, rationalExtend_eq_baseChangeBasePoint]
  apply twistedClassZariskiClosed K ((bc).obj G) h ((bc).mapIso α) ha (extG p)
  obtain ⟨B, T, i, j, hij, e, d, h1, h2⟩ := hp
  exact ⟨B, T, i, j, hij, e, d, hadj ▸ h1, hadj ▸ h2⟩

include hG ha

theorem eq_iff {x y : rationalPoints G} (hx : TwistedSemisimple α x) (hy : TwistedSemisimple α y) :
    D.value x = D.value y ↔ geometricConjugate α x y := by
  have h := hG.baseChange_toAlgebraicClosure
  have := h.smooth
  have := h.isAffineHom
  have : IsAffine ((bc).obj G).X.left := isAffine_of_isAffineHom ((bc).obj G).X.hom
  exact (D.traces.eq_iff_conj h (closed hG ha hx) (closed hG ha hy)).trans
    (StableRepresentatives.geometricConjugate_iff α x y).symm

theorem eq_iff_jordan (x y : rationalPoints G) : D.value x = D.value y ↔
    geometricConjugate α (jordanBase hG α x) (jordanBase hG α y) := by
  have h := (jordanParameter_iff hG α _).mp (D.jordan hG)
  rw [h x, h y]
  exact D.eq_iff hG ha (jordanBase_spec hG α x).1 (jordanBase_spec hG α y).1

theorem mem_class {p x : rationalPoints G} (hp : TwistedSemisimple α p)
    (hx : TwistedSemisimple α x) :
    x ∈ geometricClass α p ↔ D.value x = D.value p := by
  rw [eq_comm, D.eq_iff hG ha hp hx, StableRepresentatives.geometricConjugate_iff]
  exact exists_congr fun _ => eq_comm

theorem fiber {p : rationalPoints G} (hp : TwistedSemisimple α p) :
    D.value ⁻¹' {D.value p} = overSemisimple α (geometricClass α p) :=
  (D.jordan hG).preimage fun _ hx => D.mem_class hG ha hp hx

theorem preimage {O : Set (rationalPoints G)} (hO : ∀ p ∈ O, TwistedSemisimple α p) :
    D.value ⁻¹' (D.value '' O) = overSemisimple α (⋃ p ∈ O, geometricClass α p) := by
  apply (D.jordan hG).preimage
  intro x hx
  simp only [mem_iUnion, mem_image]
  refine exists_congr fun p => ?_
  rw [← exists_prop]
  exact exists_congr fun hp => (D.mem_class hG ha (hO p hp) hx).trans eq_comm

end Coordinates
end Langlands.Endoscopy.GeometricTransfer.TwistedTrace
