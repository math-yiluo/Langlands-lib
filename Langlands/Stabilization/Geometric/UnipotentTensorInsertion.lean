import Langlands.Stabilization.Geometric.UnipotentHeightWindow
import Langlands.Stabilization.Geometric.UnipotentTransferEnlargement

/-! # Inserting arbitrary finite factors before unipotent evaluation -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.RestrictedTensor
open Langlands.Stabilization.Geometric
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Ordinary.RealizedTests

variable {F : Type} [Field F] [NumberField F] {V W : Finset (Place F)}

namespace LocalLabels

variable {G : GlobalKGroup F} {B : PlaceTests F} (c : LocalLabels B G)

/-- Value of one inserted finite factor. Infinite places already belong to
the original joint test and contribute one. -/
def insertedValue (a : ∀ i, B.Local i) : ∀ (v : Place F) (j : (G.localGroup v).Index),
    ((G.localGroup v).component j).points → ℂ
  | .inl _, _, _ => 1
  | .inr p, j, x => (B (.inr p)).eval (c.label _ j) (c.point _ j x) (a (some p))

def inserted (a : ∀ i, B.Local i) (S : Finset (Place F)) (x : G.Points S) : ℂ :=
  ∏ v : ↥S, c.insertedValue a v.val (x.1 v) (x.2 v)

private def finiteValue (x : G.Points V) (f : ∀ i : ↥(blocks V), B.Local i.val) : ↥V → ℂ
  | ⟨.inl _,_⟩ => 1
  | ⟨.inr p,hp⟩ => (B (.inr p)).eval (c.label _ (x.1 ⟨_,hp⟩)) (c.point _ _ (x.2 ⟨_,hp⟩))
      (f ⟨some p,(some_mem_blocks V p).mpr hp⟩)

private theorem eval_pure (hv : ∀ w, Sum.inl w ∈ V) (x : G.Points V)
    (f : ∀ i : ↥(blocks V), B.Local i.val) :
    c.points hv (PiTensorProduct.tprod ℂ f) x =
      c.joint hv x.1 x.2 (f ⟨none,none_mem_blocks V⟩) * ∏ v, c.finiteValue x f v := by
  change c.pointEval hv x.1 x.2 (PiTensorProduct.tprod ℂ f) = _
  rw [pointEval_tprod,prod_blocks,prod_places hv (c.finiteValue x f)]
  simp only [finiteValue,Finset.prod_const_one,one_mul]
  rfl

variable [DecidableEq (Place F)]

theorem points_insert (h : V ⊆ W) (hv : ∀ w, Sum.inl w ∈ V)
    (a : ∀ i, B.Local i) (f : B.At V) (x : G.Points W) :
    c.points (fun w => h (hv w)) (transition a (blocks_mono h) f) x =
      c.points hv f (G.restrictPoints h x) * c.inserted a (W \ V) (G.restrictPoints Finset.sdiff_subset x) := by
  induction f using PiTensorProduct.induction_on with
  | smul_tprod r g =>
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,transition_tprod,eval_pure]
    rw [GlobalCentralTorus.prod_restrict h,mul_comm (∏ v : ↥(W \ V), _)]
    have old (v : ↥V) : c.finiteValue x (extend a g) ⟨v.val,h v.property⟩ =
        c.finiteValue (G.restrictPoints h x) g v := by
      rcases v with ⟨_ | p,hp⟩
      · rfl
      · simp only [finiteValue,extend,dite_eq_left ((some_mem_blocks V p).mpr hp)]
        rfl
    have added (v : ↥(W \ V)) : c.finiteValue x (extend a g) ⟨v.val,Finset.sdiff_subset v.property⟩ =
        c.insertedValue a v.val (x.1 ⟨v.val,Finset.sdiff_subset v.property⟩)
          (x.2 ⟨v.val,Finset.sdiff_subset v.property⟩) := by
      rcases v with ⟨_ | p,hp⟩
      · rfl
      · have hn : some p ∉ blocks V := fun hb => (Finset.mem_sdiff.mp hp).2 ((some_mem_blocks V p).mp hb)
        simp only [finiteValue,extend,dite_eq_right hn]
        rfl
    simp only [old,added,extend,dite_eq_left (none_mem_blocks V),mul_assoc]
    rfl
  | add x y hx hy => simp only [map_add,Pi.add_apply,hx,hy,add_mul]

variable {Z : GlobalCentralTorus G} {ζ : Z.Character} {T : GeometricTests ζ V}
    {U : GeometricTests ζ W} {D : DistributionBasis ζ V T} {E : DistributionBasis ζ W U}

theorem eval_insert (P : GlobalCentralTorus.UnramifiedProduct D E) (I : P.Indexed)
    (d : D.ΔE) (l : I.Stable) (hp : ζ.IsUnipotentPart W (I.productE d l).1)
    (a : ∀ i, B.Local i) (f : B.At V) (u : P.tests) (hu : u.val = c.inserted a (W \ V))
    (g : T.space) (hg : g.val = c.geometric T.arch Z f)
    (t : U.space) (ht : t.val = c.geometric U.arch Z (transition a (blocks_mono P.subset) f)) :
    E.endoscopic (I.productE d l) t = D.endoscopic d g * I.stableOrbital l u := by
  apply DistributionBasis.endoscopic_tensor_of_restriction P I d l hp g u t
  intro x hx
  rw [P.tensor_apply,ht,hg,hu,geometric_apply]
  change (G.restrictPoints P.subset (GeometricTests.forgetHeight Z W x)).2 ∈
    Z.domain V (G.restrictPoints P.subset (GeometricTests.forgetHeight Z W x)).1 at hx
  rw [dite_eq_left hx]
  exact c.points_insert P.subset T.arch a f _

end LocalLabels

namespace TargetLevels

variable {S : Setting F} {d : S.Datum} {Z : GlobalCentralTorus S.G}
    {R : Realization d} {ζ : Z.Character} (T : TransferSetup R ζ)

theorem toLevels_insert (h : V ⊆ W) (a : ∀ i, T.target.Local i) (g : T.target.At V) :
    toLevels T W (transition a (blocks_mono h) g) =
      transition (fun i => block T i (a i)) (blocks_mono h) (toLevels T V g) := by
  induction g using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    simp only [map_smul,toLevels,PiTensorProduct.map_tprod,transition_tprod]
    congr 2
    funext b
    simp only [RestrictedTensor.extend]
    split_ifs <;> rfl
  | add x y hx hy => simp only [map_add,hx,hy]

end TargetLevels
end Langlands.Stabilization.Ordinary.RealizedTests
