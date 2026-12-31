import Langlands.Stabilization.Geometric.Descent.SimultaneousClass
import Langlands.Stabilization.Geometric.Descent.RationalPairLabels

/-! # Simultaneous classes over one rational semisimple class -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G}

namespace SimultaneousClass

/-- Record the localization constraint in the semisimple projection. -/
def index (c : ↥(atLabel q e K)) : RationalFibre q (A.semisimple e) := by
  refine ⟨c.val.project, ?_⟩
  obtain ⟨p, he, _, hc⟩ := c.property
  rw [← hc]
  exact (p.fibre q he).property

/-- The inner sum of contributions on simultaneous classes. -/
def fibreSum (m : ↥(atLabel q e K) → ℂ) (d : RationalFibre q (A.semisimple e)) : ℂ :=
  ∑ᶠ c : {c : ↥(atLabel q e K) // index c = d}, m c.val

end SimultaneousClass

open SimultaneousClass

namespace InvariantTerm.Rows.Selection

variable {A' : DistributionBasis χ S T} {a : χ.OrbitalClass S}
    {X : InvariantTerm.{u,v,w,r} A' (A'.orbital a)} {W : X.Rows K} {L : Finset W.B}
    (h : W.Selection L) (d : RationalFibre q (A.semisimple (A.orbital a)))
    (hd : X.fibre.val = d.val)

/-- Read a selected row in another basis on the same test space. Only its
orbital class is used, so the orbital normalizations may differ. -/
def classOf (b : ↥L) : {c : ↥(atLabel q (A.orbital a) K) // index c = d} := by
  have hb := h.mem b b.property
  refine ⟨⟨ofPair q S K (W.row b).key, (W.row b).rep,
    congrArg A.orbital (A'.orbital.injective hb.1), ?_, rfl⟩, ?_⟩
  · change (W.row b).key.2.2.Meets S (K (W.row b).key.1)
    rw [(W.raw b).fixed]
    exact hb.2
  · apply Subtype.ext
    change RationalPairs.project q (W.row b).key = d.val
    rw [(W.raw b).fixed]
    exact hd

theorem injective : Function.Injective (h.classOf d hd) := by
  intro b c he
  have eq : ofPair q S K (W.row b).key = ofPair q S K (W.row c).key :=
    congrArg (fun t => t.val.val) he
  rw [(W.raw b).fixed, (W.raw c).fixed] at eq
  obtain ⟨z, hz, hu⟩ := sameRationalClass_iff.mp (ofPair_eq_iff.mp eq)
  exact Subtype.ext (h.unique _ b.property _ c.property z hz hu)

variable (hK : HyperspecialOutside S (K X.i)) (hs : BoundedOutside S X.s) (hw : W.Complete)

include hK hs hw in
theorem surjective : Function.Surjective (h.classOf d hd) := by
  intro c
  obtain ⟨p, he, hm, hp⟩ := c.val.property
  have ht : RationalPairs.project q ⟨p.i, p.s, p.pair⟩ = X.fibre.val :=
    (congrArg project hp).trans ((congrArg Subtype.val c.property).trans hd.symm)
  obtain ⟨t, hm', ht'⟩ := p.pair.normalize (q := q) (K := K) X.semisimple p.arch hK
    p.boundedSS.descent hs hm ht
  obtain ⟨b, hb⟩ := hw t hm'
  have hr : SameRationalClass q S K ⟨p.i, p.s, p.pair⟩ (W.row b).key := by
    rw [(W.raw b).fixed]
    exact ht'.trans (sameRationalClass_iff.mpr ⟨1, Subgroup.one_mem _, 1, by simp, hb⟩)
      rationalComponentRatio
  have hl : (W.row b).label = A'.orbital a := congrArg A'.orbital
    ((hr.orbitalClass_eq (a := p) (b := (W.row b).rep)).symm.trans (A.orbital.injective he))
  obtain ⟨m, hmL, z, hz, hmb⟩ := h.covers b hl (W.pair_meets rationalComponentRatio p.arch hK hs b)
  have hmb' : SameRationalClass q S K (W.row m).key (W.row b).key := by
    rw [(W.raw m).fixed, (W.raw b).fixed]
    exact sameRationalClass_iff.mpr ⟨z, hz, hmb⟩
  exact ⟨⟨m, hmL⟩, Subtype.ext (Subtype.ext ((ofPair_eq_iff.mpr hmb').trans
    ((ofPair_eq_iff.mpr hr).symm.trans hp)))⟩

/-- An enumeration of precisely one fibre, independent of any expansion on
other rational semisimple classes. -/
def classEquiv (hK : HyperspecialOutside S (K X.i)) (hs : BoundedOutside S X.s)
    (hw : W.Complete) : ↥L ≃ {c : ↥(atLabel q (A.orbital a) K) // index c = d} :=
  Equiv.ofBijective (h.classOf d hd) ⟨h.injective d hd, h.surjective d hd hK hs hw⟩

include hK hs hw in
theorem fibreSum_eq (m : ↥(atLabel q (A.orbital a) K) → ℂ) (z : ℂ)
    (hm : ∀ b : ↥L, m (h.classOf d hd b).val = z * (W.row b).mass K) :
    fibreSum m d = z * ∑ b ∈ L, (W.row b).mass K := by
  let E := h.classEquiv d hd hK hs hw
  let := Fintype.ofEquiv ↥L E
  rw [fibreSum, finsum_eq_sum_of_fintype, ← Finset.sum_attach L, Finset.mul_sum]
  exact (Fintype.sum_equiv E (fun b => z * (W.row b).mass K) (fun c => m c.val)
    (fun b => (hm b).symm)).symm

end InvariantTerm.Rows.Selection
end Langlands.Stabilization.Geometric.Descent
