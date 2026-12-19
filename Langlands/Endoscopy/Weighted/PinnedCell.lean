import Langlands.Endoscopy.Weighted.KostantPinning
import Langlands.Endoscopy.Weighted.KostantBigCell

/-! # A pinned unipotent orbit in the regular semisimple locus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Ngo
open Langlands.GroupScheme.Lie Langlands.GroupScheme.LocalSplitCell
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} {c : p.base.support → ℤ}

local instance : IsAffineHom (Ga k).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of k) 1

/-- The sum of the negative simple tangents for the chosen rank-one pairs. -/
def KostantRootMaps.lowering (r : KostantRootMaps p c) : Additive (lieKernel G k) :=
  ∑ a : p.base.support, targetMapLinear (r.neg a) k (gaEpsilon k)

/-- The positive unipotent orbit of the shifted Cartan element. -/
def InPinnedCell (p : SplitPinning G) (f H Y : Additive (lieKernel G k)) : Prop :=
  ∃ u ∈ kostantUPlus p, adjoint G k u (H + f) = Y

/-- With Weyl order invertible, the shifted elements for a regular Weyl orbit
lie in one free positive unipotent orbit. Each shifted element is also a
negative unipotent translate of its Cartan element. -/
def PinnedCellStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G),
    IsUnit (Nat.card p.rootDatum.weylGroup : k) →
    ∀ c : p.base.support → ℤ, (∀ a, IsUnit (c a : k)) →
      Nonempty (KostantRootMaps p c) ∧
      ∀ (r : KostantRootMaps p c) (z : RegularCartan p),
        let H := z.vector
        let f := r.lowering
        (∃ v ∈ kostantUMinus p, adjoint G k v H = H + f) ∧
        ∀ z' : RegularCartan p, (∃ w, z'.x = z.x.comp (toralAction k p.rootDatum w)) →
          ∃! u, u ∈ kostantUPlus p ∧ adjoint G k u (H + f) = z'.vector + f

variable {f H H' Y : Additive (lieKernel G k)}

/-- A single positive unipotent transition identifies the two orbits. -/
theorem InPinnedCell.iff_of_transition (h : InPinnedCell p f H (H' + f)) :
    InPinnedCell p f H Y ↔ InPinnedCell p f H' Y := by
  obtain ⟨v, hv, he⟩ := h
  constructor
  · rintro ⟨u, hu, huY⟩
    refine ⟨u * v⁻¹, (kostantUPlus p).mul_mem hu ((kostantUPlus p).inv_mem hv), ?_⟩
    rw [← he, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, huY]
  · rintro ⟨u, hu, huY⟩
    refine ⟨u * v, (kostantUPlus p).mul_mem hu hv, ?_⟩
    rw [map_mul, Module.End.mul_apply, he, huY]

/-- Weyl invariance of the orbit, using the transition assertion. -/
theorem PinnedCellStatement.translate (h : PinnedCellStatement.{u})
    (hw : IsUnit (Nat.card p.rootDatum.weylGroup : k)) (hc : ∀ a, IsUnit (c a : k))
    (r : KostantRootMaps p c) (z z' : RegularCartan p)
    (hzz' : ∃ w, z'.x = z.x.comp (toralAction k p.rootDatum w)) :
    InPinnedCell p r.lowering z.vector Y ↔ InPinnedCell p r.lowering z'.vector Y := by
  obtain ⟨u, ⟨hu, he⟩, _⟩ := ((h k G p hw c hc).2 r z).2 z' hzz'
  exact InPinnedCell.iff_of_transition ⟨u, hu, he⟩

/-- The positive unipotent group acts simply transitively on this orbit. -/
theorem PinnedCellStatement.unique_between (h : PinnedCellStatement.{u})
    (hw : IsUnit (Nat.card p.rootDatum.weylGroup : k)) (hc : ∀ a, IsUnit (c a : k))
    (r : KostantRootMaps p c) (z : RegularCartan p) {Y' : Additive (lieKernel G k)}
    (hY : InPinnedCell p r.lowering z.vector Y)
    (hY' : InPinnedCell p r.lowering z.vector Y') :
    ∃! g, g ∈ kostantUPlus p ∧ adjoint G k g Y = Y' := by
  obtain ⟨u, hu, huY⟩ := hY
  obtain ⟨v, hv, hvY⟩ := hY'
  have hself := ((h k G p hw c hc).2 r z).2 z ⟨1, by rw [map_one]; rfl⟩
  refine ⟨v * u⁻¹, ⟨(kostantUPlus p).mul_mem hv ((kostantUPlus p).inv_mem hu), ?_⟩, ?_⟩
  · rw [← huY, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, hvY]
  · rintro g ⟨hg, he⟩
    have hfix : v⁻¹ * (g * u) = 1 := by
      apply hself.unique
      · refine ⟨(kostantUPlus p).mul_mem ((kostantUPlus p).inv_mem hv)
          ((kostantUPlus p).mul_mem hg hu), ?_⟩
        rw [map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply, huY, he,
          ← hvY, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
        rfl
      · exact ⟨(kostantUPlus p).one_mem, by rw [map_one]; rfl⟩
    exact eq_mul_inv_of_mul_eq (inv_mul_eq_one.mp hfix).symm

/-- The positive and negative steps give a normalized lift whose inverse
sends the orbit point back to the Cartan element. -/
theorem PinnedCellStatement.transport (h : PinnedCellStatement.{u})
    (hw : IsUnit (Nat.card p.rootDatum.weylGroup : k)) (hc : ∀ a, IsUnit (c a : k))
    (r : KostantRootMaps p c) (z : RegularCartan p)
    (hY : InPinnedCell p r.lowering z.vector Y) :
    ∃ g, IsNormalizedKostantLift p z.vector Y g ∧ adjoint G k g⁻¹ Y = z.vector := by
  obtain ⟨u, hu, huY⟩ := hY
  obtain ⟨v, hv, he⟩ := ((h k G p hw c hc).2 r z).1
  have hmul : adjoint G k (u * v) z.vector = Y := by
    rw [map_mul, Module.End.mul_apply, he, huY]
  refine ⟨u * v, ⟨hmul, u, hu, v, hv, rfl⟩, ?_⟩
  rw [← hmul, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
  rfl

/-- Under the principal grading bound the usual Kostant value belongs to
this orbit for the principal scaling of the rank-one pairs. -/
theorem IsKostantValue.inPinnedCell (hpin : KostantPinningStatement.{u})
    (hbig : KostantBigCellStatement.{u}) (hk : GoodCharacteristic k p.base)
    (hc : IsPrincipalExpansion p c) (r : KostantRootMaps p c) (z : RegularCartan p)
    (hY : IsKostantValue p z.vector Y) : InPinnedCell p r.lowering z.vector Y := by
  have hf : r.lowering = principalMinus p := ((hpin k G p hk).2 c hc).2.2 r
  rw [hf]
  exact ((hbig k G p hk z).2 Y hY).1

end Langlands.Endoscopy.Weighted
