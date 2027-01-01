import Langlands.Endoscopy.Classification.OrderedPinning
import Langlands.Endoscopy.Classification.OrderedCoefficientsProof
import Langlands.Endoscopy.Classification.LocalPrincipalAdaptedNormProof
import Langlands.Endoscopy.SimultaneousTransfer.LeviBifactorProof

/-! # Comparing based words and restricting to the common graph -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Orbital
open SimultaneousTransfer Langlands.Endoscopy.Principal PrincipalCuts Weighted
universe b

namespace Pinning
section
variable {Γ U V U' V' : Type b} [Group Γ] [CommGroup U] [CommGroup V]
  [CommGroup U'] [CommGroup V'] {C : TorusComplex Γ U V} {C' : TorusComplex Γ U' V'}
  {x : (Γ → U) × V} {y : (Γ → U') × V'} {f : C.Map C'}
  {A : Words C x} {B : Words C' y}

/-- Shifting the transporter multiplies the pushed representative by a total boundary. -/
theorem Comparison.boundary (H : Comparison f A B) : y = f.push x * C'.boundary H.shift := by
  refine Prod.ext (funext fun σ => B.injective ?_) H.point
  have hm : normalizerRatio σ (B.first σ) (B.second σ) (H.map A.g) = B.j (f.f₀ (x.1 σ)) := by
    rw [← H.torus, ← A.formula]
    simp only [normalizerRatio, map_mul, map_inv, H.first, H.second, H.equivariant]
  rw [← B.formula, H.transporter]
  exact normalizerRatio_boundary _ _ _ _ _ _ _ _ hm (B.act σ H.shift)

end

variable {F : Type b} [Field F]

/-- Equality of pinned coordinates descends along the splitting-field embedding. -/
theorem SameRoot.transport {L : RootLine F} {α : L.D.X} {r s : RootTerm F}
    (h : SameRoot L α r s) : Bifactor.Transport r s := by
  obtain ⟨e, j, hr, hs, dr, ds, nr, ns, ar, as', cr, cs⟩ := h
  refine ⟨e, hr.trans hs.symm, dr.trans ds.symm, j.injective (nr.trans ns.symm),
    j.injective (ar.trans as'.symm), fun v w hv => ?_⟩
  have he : Units.map e.toMonoidHom v = w := Units.ext hv
  rw [cr, he, cs]

section
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Push the geometric representative forward and the dual representative back. -/
theorem Projection.restriction {p q : PairingTerm F} (H : Projection p q) :
    Bifactor.PairingRestriction p q :=
  ⟨H.forward, H.back, H.natural, ⟨_, H.geometric.boundary⟩, ⟨_, H.dual.boundary⟩⟩

end

variable {l r : RootProduct F} (A : Roots l r)

/-- Use the ambient terms on the zero-weight orbits as the common root product. -/
def Roots.common : RootProduct F := A.line.zeroProduct r A.ambient

theorem Roots.left : Bifactor.RootRestriction A.common l := by
  exact ⟨A.levi.toEmbedding, fun O => (A.coordinates O).transport, id, fun _ => rfl,
    fun j _ => False.elim (j.property (A.levi.surjective j.val)), fun _ h => (h rfl).elim⟩

theorem Roots.right [CharZero F] : Bifactor.RootRestriction A.common r :=
  (A.line.zero_restriction 1 r A.ambient A.display).1

end Pinning

namespace Datum

/-- A common bifactor on the matching graph suffices for one absolute normalization. -/
theorem orderedPinning : OrderedPinningStatement.{b} := by
  intro F _ _ _ _ _ m n R H
  let a := m.calibration n R
  let d := n.adjust a
  let B : Bifactor F (m.Graph n R) :=
    ⟨fun x => (H.roots x).common, fun x y => (H.cycles x y).lift⟩
  -- Pull the adjusted Levi factor back along the first projection.
  have hl := (Bifactor.leviBifactor B n.A.relative (fun z x => z.val.1 = x)
    (by rintro z _ rfl; exact (H.roots z).left)
    (by rintro z _ rfl w _ rfl; exact (H.cycles z w).left.restriction)).1
  have hf : B.IsFactor (fun z => d.reduced z.val.1) := by
    intro z w
    exact ((orderedCoefficients.{b, 0} d).1 z.val.1 w.val.1).trans (hl z _ rfl w _ rfl).symm
  refine ⟨⟨B, fun z => (H.roots z).left, fun z => (H.roots z).right,
    fun z w => (H.cycles z w).left.restriction, fun z w => (H.cycles z w).right.restriction,
    hf, ?_⟩⟩
  intro z
  -- Now that the graph is inhabited, recover the point used by calibration.
  have h : ∃ x y, R x y := ⟨z.val.1, z.val.2, z.property⟩
  let t : m.Graph n R := ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec⟩
  have ht : d.reduced t.val.1 = 1 * m.reduced t.val.2 := by
    refine ((orderedCoefficients.{b, 0} n).2.1 a _).trans ?_
    dsimp [a, calibration, t]
    rw [dite_eq_left h, div_mul_cancel, one_mul]
  -- Propagate the equality at t along the second projection.
  have he := (Bifactor.leviBifactor B m.A.relative (fun v y => v.val.2 = y)
    (by rintro v _ rfl; exact (H.roots v).right)
    (by rintro v _ rfl w _ rfl; exact (H.cycles v w).right.restriction)).2
      _ _ 1 hf (orderedCoefficients.{b, 0} m).1 ⟨t, _, rfl, ht⟩ z _ rfl
  exact he.trans (one_mul _)

end Datum
end Langlands.Endoscopy.Classification.PacketTable.Orbital
