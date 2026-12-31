import Langlands.Stabilization.Geometric.Descent.SelectionClasses
import Langlands.Stabilization.Geometric.Descent.ClassFactors
import Langlands.Stabilization.Geometric.Descent.MeasuredOrbit
import Langlands.Stabilization.Geometric.Descent.OrbitSelection

/-! # Class masses without measured representatives at weight zero -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

open SimultaneousClass DistributionBasis.Block

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G} {f : RawInvariant χ S} {m : ↥(atLabel q e K) → ℂ}

namespace SimultaneousClass

theorem support_fibreSum (hf : (Function.support m).Finite) :
    (Function.support (fibreSum m)).Finite := by
  apply (hf.image index).subset
  intro d hd
  by_contra hn
  apply hd
  exact finsum_eq_zero_of_forall_eq_zero fun c => by_contra fun h => hn ⟨c.val, h, c.property⟩

theorem sum_fibreSum (hf : (Function.support m).Finite) :
    (∑ᶠ c, m c) = ∑ᶠ d, fibreSum m d := by
  have hs := (summable_of_hasFiniteSupport hf).hasSum.tsum_fiberwise index
  rw [← tsum_eq_finsum (L := SummationFilter.unconditional _) hf, ← hs.tsum_eq,
    ← tsum_eq_finsum (L := SummationFilter.unconditional _) (support_fibreSum hf)]
  apply tsum_congr
  intro d
  have h : (Function.support fun c : {c : ↥(atLabel q e K) // index c = d} => m c.val).Finite :=
    hf.preimage Subtype.val_injective.injOn
  exact tsum_eq_finsum h

theorem boundedRep_of_weight {c : ↥(atLabel q e K)} (hw : c.val.weight ≠ 0) :
    Nonempty (RationalFibre.BoundedRep K (index c)) := by
  obtain ⟨p, _, _, hp⟩ := c.property
  rw [← hp] at hw
  obtain ⟨hell, g, hg⟩ := (invariantWeight_ne_zero_iff (G.component p.i).reductive S (K p.i) p.s).mp hw
  exact ⟨⟨p.i, p.s, p.jordan.1, congrArg project hp.symm, p.boundedSS.descent, hell, g, hg⟩⟩

end SimultaneousClass

namespace RawInvariant

/-- Terms in the sum of simultaneous classes. At zero weight we prescribe
only the term, with no demand on the existence or value of measured rows. -/
structure ClassMass (f : RawInvariant χ S) (m : ↥(atLabel q e K) → ℂ) : Prop where
  zero : ∀ c, c.val.weight = 0 → m c = 0
  value : ∀ (y : InvariantRow A) (he : y.label = e) (hm : y.rep.pair.Meets S (K y.rep.i)),
    f.Realized y → (ofRow (q := q) y he hm).val.weight ≠ 0 → m (ofRow y he hm) = y.mass K

theorem ClassFactors.classMass {b : ↥(atLabel q e K) → ℂ} (hb : f.ClassFactors b) :
    f.ClassMass (fun c : ↥(atLabel q e K) => c.val.term (b c)) := by
  refine ⟨fun c hw => by rw [term, hw, zero_mul, zero_div], ?_⟩
  intro y he hm hy _
  unfold Realized at hy
  rw [SimultaneousClass.term_eq, ← hb y he hm, InvariantRow.mass, hy, mul_assoc]
  rfl

namespace ClassMass

variable (H : f.ClassMass m)

include H in
theorem zero_of_no_lift (d : RationalFibre q (A.semisimple e))
    (hn : ¬ Nonempty (RationalFibre.BoundedRep K d)) : fibreSum m d = 0 := by
  apply finsum_eq_zero_of_forall_eq_zero
  intro c
  apply H.zero
  exact by_contra fun h => hn (c.property ▸ boundedRep_of_weight h)

include H in
theorem rationalSum (hf : (Function.support m).Finite)
    (hl : ∀ d, fibreWeight q (A.semisimple e) (q.imageLevels K) (fun a => a.val.2.rep) d ≠ 0 →
      Nonempty (RationalFibre.BoundedRep K d))
    {g : RationalFibre q (A.semisimple e) → ℂ}
    (hg : ∀ d, Nonempty (RationalFibre.BoundedRep K d) → fibreSum m d = g d) :
    HasRationalSum K (A.semisimple e) g (∑ᶠ c, m c) := by
  intro b hb
  have he : (fun d => fibreWeight q (A.semisimple e) (q.imageLevels K) b d * g d) =
      fibreSum m := by
    funext d
    rw [RationalFibre.fibreWeight_eq b hb]
    by_cases hd : Nonempty (RationalFibre.BoundedRep K d)
    · obtain ⟨p⟩ := hd
      have hw := p.weight_ne_zero rationalComponentRatio
      have ho : fibreWeight q (A.semisimple e) (q.imageLevels K) (fun a => a.val.2.rep) d = 1 :=
        ite_eq_left ((invariantWeight_ne_zero_iff _ _ _ _).mp hw)
      rw [ho, one_mul, hg d ⟨p⟩]
    · rw [not_ne_iff.mp (mt (hl d) hd), zero_mul, H.zero_of_no_lift d hd]
  exact ⟨he.symm ▸ support_fibreSum hf, (sum_fibreSum hf).trans (congrArg finsum he.symm)⟩

end ClassMass
end RawInvariant

namespace MeasuredOrbit

variable {a : χ.OrbitalClass S} {d : RationalFibre q (A.semisimple (A.orbital a))}
    {p : RationalFibre.BoundedRep K d} (X : MeasuredOrbit.{u,v,w,r} p)
    {s : X.D.Γ → ℂˣ} {w : A.Γ → ℂˣ}
    (hs : X.D.FixesRegular s) (hw : A.FixesRegular w)
    (I : ((X.R.rescaleDescendant hs).rescale hw).BlockInput
      (A.orbital a).1 (A.semisimple (A.orbital a)))

set_option maxHeartbeats 950000 in
theorem fibreSum_eq {m : ↥(atLabel q (A.orbital a) K) → ℂ} (H : f.ClassMass m)
    (W : (X.block hs hw I).Rows f) (hK : HyperspecialOutside S (K p.i))
    (hint : ∀ᶠ v in cofinite, G.integralLevels p.i v ≤ K p.i v) : fibreSum m d = X.value := by
  let Y := X.block hs hw I
  obtain ⟨b, hb⟩ := Y.exists_matches
  rw [(X.values hs hw I hb).1, ← Y.value_eq hb]
  obtain ⟨L, hL⟩ := W.rows.exists_selection rationalComponentRatio T.arch hK p.bounded
  have hd : Y.data.term.fibre.val = d.val := congrArg Subtype.val Y.data.fibre
  have hz := q.localSection_mem_quotientLevels (i := p.i) hint Y.data.term.image
  have hq := q.toCentralExtension.componentQuotient p.i
  have he := W.rows.selection_sum rationalComponentRatio T.arch hK p.bounded hz
    (hq.isElliptic_iff rationalComponentRatio p.s) hL
  have ho : invariantWeight (Q.component (q.index p.i)).reductive S
      (quotientLevels (q.map p.i) (K p.i)) Y.data.term.image = 1 :=
    (hq.invariantWeight_eq_of_bounded rationalComponentRatio T.arch hK p.bounded hz).symm.trans
      (ite_eq_left ⟨p.elliptic, p.g, p.conjugates⟩)
  have he' : (∑ j ∈ L, (W.rows.row j).mass K) = Y.data.term.value :=
    he.trans ((congrArg (· * Y.data.term.value) ho).trans (one_mul _))
  rw [← he']
  apply hL.fibreSum_eq d hd hK p.bounded W.complete
  intro j
  let y := (W.rows.row j).relabel (fun c => assemble_orbital I.block.install c)
  have hy : y.label = (A.rescale w).orbital a := congrArg (A.rescale w).orbital
    ((assemble I.block.install).orbital.injective (hL.mem j j.property).1)
  have hm : y.rep.pair.Meets S (K y.rep.i) := by
    change (W.rows.row j).key.2.2.Meets S (K (W.rows.row j).key.1)
    rw [(W.rows.raw j).fixed]
    exact (hL.mem j j.property).2
  have hn : (ofPair q S K (W.rows.row j).key).weight ≠ 0 := by
    rw [(W.rows.raw j).fixed]
    exact (invariantWeight_ne_zero_iff _ _ _ _).mpr ⟨p.elliptic, p.g, p.conjugates⟩
  exact (H.value (InvariantRow.restore w y) hy hm (W.raw j) hn).trans
    (InvariantRow.restore_mass w y hy)

end MeasuredOrbit
end Langlands.Stabilization.Geometric.Descent
