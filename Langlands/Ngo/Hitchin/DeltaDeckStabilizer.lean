import Langlands.Ngo.Hitchin.Delta
import Langlands.Ngo.Hitchin.SplitCameralPairProof

/-! # Stabilizers of geometric points of the split cameral family -/

noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.GroupScheme
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Ngo.Hitchin
open SplitCameralPairProof

variable {B : Scheme.{u}} (X : Over B) [Smooth X.hom] {A : Over B} {T C : Over X.left}
  (rs : C.left.Opens) (a : Parameter X C A)
  {H : GroupScheme X.left} (ρ : SchemeAction H T) (π : T ⟶ C) (hπ : ρ.IsInvariant π)
  {W : Type v} [Group W] {D : Type w} [Group D] {φ : D →* MulAut W}
  (P : Over X.left) (F : DeckSections P H φ)

/-- A stabilizer on a geometric fibre maps to the stabilizer of the frame,
so it has trivial deck projection when the deck action is free. -/
lemma splitCameralFamilyAction_stabilizer
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (p : Spec (.of K) ⟶ P.left) (d : D),
      p ≫ (F.deck d).asIso.hom.left = p → d = 1)
    (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ (regularBase X rs a).left) :
    let y := (splitCameralFamily X rs a π P).hom
    let σ := splitCameralFamilyAction X rs a ρ π hπ P F
    ∀ (q : Spec (.of K) ⟶ pullback y b) (g : SemidirectProduct W D φ),
      q ≫ (fibreAction y σ K b g).asIso.hom = q → g.right = 1 := by
  intro y σ q g hg
  let r := frame X P π (regularParameter X rs a)
  have hf : (σ g).asIso.hom.left ≫ r = r ≫ (F.deck g.right).asIso.hom.left :=
    act_frame X π F ρ hπ (regularParameter X rs a) g
  apply h K (q ≫ pullback.fst y b ≫ r) g.right
  rw [Category.assoc, Category.assoc, ← hf]
  exact (congrArg (q ≫ ·) (fibreAction_fst_assoc y σ K b g r).symm).trans
    (by rw [← Category.assoc, hg])

end Langlands.Ngo.Hitchin
