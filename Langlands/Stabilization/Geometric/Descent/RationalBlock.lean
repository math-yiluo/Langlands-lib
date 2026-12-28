import Langlands.Stabilization.Geometric.Descent.RawFibreValue
import Langlands.Stabilization.Geometric.Descent.BlockProjection
import Langlands.Stabilization.Geometric.Descent.JordanAssembly

/-! # Computing a rational fibre in a basis adapted to one lift -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

open DistributionBasis.Block

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {a : χ.OrbitalClass S}
    {K : ∀ i, Levels (G.component i).G} {C : CoefficientFamilies.{u,v,w,r} A}
    {d : RationalFibre q (A.semisimple (A.orbital a))} {p : RationalFibre.BoundedRep K d}
    {f : RawInvariant χ S}

/-- A descendant and test data at one rational lift of the semisimple part.
The orbital form belongs to the original ambient basis. -/
structure RationalBlock (p : RationalFibre.BoundedRep K d) where
  H : GlobalKGroup F
  l : H.Index
  E : GlobalDescendant q p.s H l
  U : GeometricTests (E.character χ) S
  D : DistributionBasis (E.character χ) S U
  C : CoefficientFamilies.{u,v,w,r} D
  R : (p.descendantSlice T.arch E).GermTransport A D .ordinary
  input : R.BlockInput (A.orbital a).1 (A.semisimple (A.orbital a))

namespace RationalBlock

variable (X : RationalBlock.{u,v,w,r} p)

abbrev Unip := ↥(X.D.ΓunipAt (X.H.indices S X.l))

/-- Agreement with the given orbital form before changing bases. -/
def Matches (b : X.Unip) : Prop :=
  AgreesOn (fun g t => (p.descendantSlice T.arch X.E).ambientGerm A .ordinary g =
    (p.descendantSlice T.arch X.E).descendantGerm X.D .ordinary t)
    (A.invariant (A.orbital a)) (X.D.invariant b.val)

theorem exists_matches : ∃ b, X.Matches b := X.input.orbital a rfl rfl

/-- The local component orbit divided by the rational component order. -/
def value (b : X.Unip) : ℂ :=
  (X.E.localDescendant S).normalizedRationalOrbit (q.index p.i)
    (rationalPoints.map (q.map p.i) p.s) X.input.compatible X.C.aEll b

/-- Install the block for this lift alone. -/
def data : InvariantSliceData.{u,v,w,r} (A := assemble X.input.block.install)
    (e := (assemble X.input.block.install).orbital a) T.arch p X.E where
  U := X.U
  D := X.D
  C := X.C
  compatible := X.input.compatible
  R := X.R.onBlocks X.input.block.install
  basis := X.input.installed

theorem value_eq {b : X.Unip} (hb : X.Matches b) : X.data.term.value = X.value b := by
  apply X.data.term.value_eq b
  have h : A.invariant (A.orbital a) = X.R.ordinary b :=
    AgreesOn.unique_ambient hb (fun _ _ ht => X.R.transport_eval _ ht) X.R.exists_test
  refine ((assemble_orbital X.input.block.install a).trans h).trans ?_
  exact (X.R.onBlocks_transport X.input.block.install _).symm

/-- Complete measured rational rows for the adapted basis at this lift. -/
structure Rows (X : RationalBlock.{u,v,w,r} p) (f : RawInvariant χ S) where
  rows : X.data.term.Rows K
  complete : rows.Complete
  raw : ∀ i, f.Realized (rows.row i)

def Rows.slice {X : RationalBlock.{u,v,w,r} p} (W : X.Rows f) :
    InvariantSliceRows.{u,v,w,r} (A := assemble X.input.block.install)
      (e := (assemble X.input.block.install).orbital a) f T.arch p :=
  ⟨X.H, X.l, X.E, X.data, W.rows, W.complete, W.raw⟩

end RationalBlock

namespace RawInvariant

variable (hp : A.orbital a ∈ A.Γell → f.Projection (q := q) C (A.orbital a) K)

theorem onBlocks_fibreValue (L : ∀ p c, A.Block p c)
    (hp' : (assemble L).orbital a ∈ (assemble L).Γell →
      f.Projection (q := q) (C.onBlocks L) ((assemble L).orbital a) K) :
    fibreValue hp' = fibreValue hp := by
  have he : (assemble L).orbital a ∈ (assemble L).Γell ↔ A.orbital a ∈ A.Γell := by
    simp only [DistributionBasis.Γell, Set.mem_image, Function.Embedding.apply_eq_iff_eq,
      exists_eq_right]
  by_cases h : A.orbital a ∈ A.Γell
  · obtain ⟨Y, hy⟩ := (hp h).finite
    let Y' := Y.relabel (fun c => (assemble_orbital L c).symm)
    exact (fibreValue_eq hp' (he.mpr h) Y' hy).trans (fibreValue_eq hp h Y hy).symm
  · exact (fibreValue_zero hp' (mt he.mp h)).trans (fibreValue_zero hp h).symm

theorem fibreValue_of_block (hi : C.EllipticInputs) (X : RationalBlock.{u,v,w,r} p)
    (W : X.Rows f) (hK : HyperspecialOutside S (K p.i))
    (hint : ∀ᶠ v in cofinite, G.integralLevels p.i v ≤ K p.i v)
    {b : X.Unip} (hb : X.Matches b) :
    fibreValue hp d = X.value b := by
  let L := X.input.block.install
  have hp' : (assemble L).orbital a ∈ (assemble L).Γell →
      f.Projection (q := q) (C.onBlocks L) ((assemble L).orbital a) K := by
    rintro ⟨c, hc, e⟩
    exact (onBlocks_projection L hi).mpr
      (hp ⟨c, hc, congrArg A.orbital ((assemble L).orbital.injective e)⟩)
  exact (congrFun (onBlocks_fibreValue hp L hp').symm d).trans
    ((fibreValue_of_rows hp' W.slice hK hint).trans (X.value_eq hb))

end RawInvariant

namespace RationalBlock

/-- Choose the block and a matching coordinate independently at every class
with nonzero outer weight. No values are prescribed at the other classes. -/
def Selection (A : DistributionBasis χ S T) (a : χ.OrbitalClass S)
    (K : ∀ i, Levels (G.component i).G) (f : RawInvariant χ S)
    (g : RationalFibre q (A.semisimple (A.orbital a)) → ℂ) : Prop :=
  ∀ d, fibreWeight q (A.semisimple (A.orbital a)) (q.imageLevels K) (fun u => u.val.2.rep) d ≠ 0 →
    ∃ (p : RationalFibre.BoundedRep K d) (X : RationalBlock.{u,v,w,r} p) (b : X.Unip),
      Nonempty (X.Rows f) ∧ X.Matches b ∧ X.value b = g d

variable {g : RationalFibre q (A.semisimple (A.orbital a)) → ℂ}
    (hg : Selection.{u,v,w,r} A a K f g)
    (hp : A.orbital a ∈ A.Γell → f.Projection (q := q) C (A.orbital a) K)
    (hi : C.EllipticInputs) (hK : ∀ i, HyperspecialOutside S (K i))
    (hint : ∀ i, ∀ᶠ v in cofinite, G.integralLevels i v ≤ K i v)
    (z : ∀ d : RationalFibre q (A.semisimple (A.orbital a)), (Q.component d.val.1).points)
    (hz : ∀ d, ConjClasses.mk (z d) = d.val.2.val)

include hg hi hK hint hz in
theorem Selection.weighted_eq :
    (fun d => fibreWeight q (A.semisimple (A.orbital a)) (q.imageLevels K) z d * g d) =
      RawInvariant.fibreValue hp := by
  refine Eq.trans ?_ (RawInvariant.weight_mul_fibreValue hp z hz)
  funext d
  by_cases h : fibreWeight q (A.semisimple (A.orbital a)) (q.imageLevels K) z d = 0
  · simp only [h, zero_mul]
  rw [RationalFibre.fibreWeight_eq z hz] at h
  obtain ⟨p, X, b, ⟨W⟩, hb, he⟩ := hg d h
  exact congrArg (_ * ·)
    (he.symm.trans (RawInvariant.fibreValue_of_block hp hi X W (hK _) (hint _) hb).symm)

include hg hp hi hK hint hz in
theorem Selection.descent :
    (Function.support (fun d =>
      fibreWeight q (A.semisimple (A.orbital a)) (q.imageLevels K) z d * g d)).Finite ∧
    C.aEll (A.orbital a) =
      rationalDescentSum q (A.semisimple (A.orbital a)) (q.imageLevels K) z g := by
  have hw := hg.weighted_eq hp hi hK hint z hz
  refine ⟨hw.symm ▸ RawInvariant.support_fibreValue hp, ?_⟩
  exact (RawInvariant.sum_fibreValue hp hi z hz).trans
    (congrArg finsum ((RawInvariant.weight_mul_fibreValue hp z hz).trans hw.symm))

end RationalBlock
end Langlands.Stabilization.Geometric.Descent
