import Langlands.Ngo.Nonstandard.StableMass
import Langlands.Ngo.Counting.DegreeTwistsProof
import Langlands.Ngo.Counting.DegreeNeutralProof
import Langlands.Ngo.Counting.LatticeAction

/-! # Stable counts after finite scalar extension and transport of the action -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard
open Counting GroupScheme GaloisPoint AlgebraicGeometry.PointTopology

universe u

theorem stableCard_equivalence {C D : Type*} [Category C] [Category D] (e : C ≌ D)
    (hc : GroupoidCardinality.IsFinite C) (hd : GroupoidCardinality.IsFinite D) :
    stableCard hc = stableCard hd :=
  GroupoidCardinality.weightedCard_pullback e hd (K := ℂ) ⟨fun _ => 1, fun _ => rfl⟩

variable (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (.of k)))
  {X : Over (Spec (.of k))} (a : SchemeAction G.toGrp X)

/-- Equivariant isomorphisms over the finite field transport twists with all arrows. -/
def schemeTwistsOfIso (H : CommGroupScheme (Spec (.of k))) {Y : Over (Spec (.of k))}
    (b : SchemeAction H.toGrp Y) (q : G.toGrp ≅ H.toGrp) (f : X ≅ Y)
    (eqv : IsActionMap a b q.hom f.hom) : SchemeTwists k G a ≌ SchemeTwists k H b := by
  letI := geometricAction k G a
  letI := geometricAction k H b
  let F := ringTestMap k (FiniteField.geometricFrobenius k (AlgebraicClosure k)).toAlgHom
  have hq : Function.Bijective (geometricHom k G H q.hom) := by
    have hi : Function.LeftInverse (geometricHom k H G q.inv) (geometricHom k G H q.hom) := by
      intro x
      change (x ≫ q.hom.hom.hom) ≫ q.inv.hom.hom = x
      rw [Category.assoc]
      change x ≫ (q.hom ≫ q.inv).hom.hom = x
      rw [q.hom_inv_id]
      exact Category.comp_id _
    have hj : Function.RightInverse (geometricHom k H G q.inv) (geometricHom k G H q.hom) := by
      intro x
      change (x ≫ q.inv.hom.hom) ≫ q.hom.hom.hom = x
      rw [Category.assoc]
      change x ≫ (q.inv ≫ q.hom).hom.hom = x
      rw [q.inv_hom_id]
      exact Category.comp_id _
    exact ⟨hi.injective, hj.surjective⟩
  have hf : Function.Bijective (geometricMap k f.hom) := by
    refine ⟨fun _ _ h => (cancel_mono f.hom).mp h, fun y => ⟨y ≫ f.inv, ?_⟩⟩
    change (y ≫ f.inv) ≫ f.hom = y
    exact (Category.assoc y f.inv f.hom).trans
      ((congrArg (fun a => y ≫ a) f.inv_hom_id).trans (Category.comp_id y))
  refine Classical.choose (freeQuotient.{u,u,u,u,0} _ _ _ _ (geometricAction_frobenius k G a)
    _ _ _ _ (geometricAction_frobenius k H b) (geometricHom k G H q.hom) (geometricMap k f.hom)
    hq.2 hf.2 (fun g => Category.assoc F g q.hom.hom.hom) (fun x => Category.assoc F x f.hom)
    (fun g x => eqv _ g x) ?_)
  intro x y hxy
  obtain rfl := hf.1 hxy
  exact ⟨1, ⟨map_one _, one_smul _ _⟩, fun p hp => hq.1 (hp.1.trans (map_one _).symm)⟩

variable (E : Type u) [Field E] [Algebra k E] [Finite E]

/-- The twist groupoid of the scalar extension of the action itself. -/
abbrev ExtensionTwists := SchemeTwists E ((CommGroupScheme.baseChange (Spec.algebraMap k E)).obj G)
  (Lie.pullAction (Spec.algebraMap k E) a)

variable [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType X.hom]

/-- The comparison with the Frobenius power works for the canonical pullback action. -/
def extensionTwistsEquiv : ExtensionTwists k G a E ≌ DegreeTwists k G a (Module.finrank k E) := by
  apply Classical.choice
  obtain ⟨s, aE, f, r, _, ha, _, _, _, _, _, _, e, _⟩ := degreeTwists k G X a E
  have he : aE = Lie.pullAction (Spec.algebraMap k E) a := ModObj.ext _ _ ha
  subst aE
  exact ⟨e⟩

/-- Order of the neutral component over the extension. -/
def neutralOrder : ℕ := Nat.card (affinePoints (finiteTypeIdentityComponent G.toGrp) (CommAlgCat.of k E))

omit [LocallyOfFiniteType X.hom] in
theorem neutralOrder_eq (n : ℕ) (hn : 0 < n) (hd : Module.finrank k E = n) :
    neutralOrder k G E = Nat.card (FixedKernel (componentProjection k G)
      (geometricFrobeniusOnPoints k G.toGrp ^ n)) := by
  obtain ⟨e, _⟩ := (degreeNeutral k G n hn).2.2 E hd IsAlgClosed.lift
  exact Nat.card_congr e

theorem stableDegreeMass_eq (hf : GroupoidCardinality.IsFinite (DegreeTwists k G a (Module.finrank k E)))
    (he : GroupoidCardinality.IsFinite (ExtensionTwists k G a E)) :
    degreeMass k G a (1 : geometricPoints k G →* ℂˣ) (fun _ => rfl) (Module.finrank k E) hf =
      (neutralOrder k G E : ℂ) * stableCard he := by
  rw [neutralOrder_eq k G E _ (Module.finrank_pos) rfl,
    stableCard_equivalence (extensionTwistsEquiv k G a E) he hf]
  rfl

omit [LocallyOfFiniteType X.hom] in
theorem neutralOrder_pos : 0 < neutralOrder k G E := by
  have hn : 0 < Module.finrank k E := Module.finrank_pos
  rw [neutralOrder_eq k G E _ hn rfl]
  have := (degreeNeutral k G _ hn).2.1
  have : Nonempty (FixedKernel (componentProjection k G)
      (geometricFrobeniusOnPoints k G.toGrp ^ Module.finrank k E)) := ⟨⟨1, map_one _, map_one _⟩⟩
  exact Nat.card_pos

/-- Evaluate the stable product using a different action over the extension,
given equivariant isomorphisms from the two pullbacks. -/
theorem stableDegreeMass_eq_of_iso (H : CommGroupScheme (Spec (.of E)))
    {Y : Over (Spec (.of E))} (b : SchemeAction H.toGrp Y)
    (q : ((GroupScheme.baseChange (Spec.algebraMap k E)).obj G.toGrp) ≅ H.toGrp)
    (f : (Over.pullback (Spec.algebraMap k E)).obj X ≅ Y)
    (eqv : IsActionMap (Lie.pullAction (Spec.algebraMap k E) a) b q.hom f.hom)
    (hf : GroupoidCardinality.IsFinite (DegreeTwists k G a (Module.finrank k E)))
    (hb : GroupoidCardinality.IsFinite (SchemeTwists E H b)) :
    degreeMass k G a (1 : geometricPoints k G →* ℂˣ) (fun _ => rfl) (Module.finrank k E) hf =
      (neutralOrder k G E : ℂ) * stableCard hb := by
  let e := schemeTwistsOfIso E ((CommGroupScheme.baseChange (Spec.algebraMap k E)).obj G)
    (Lie.pullAction (Spec.algebraMap k E) a) H b q f eqv
  exact (stableDegreeMass_eq k G a E hf (hb.of_equivalence e)).trans
    (congrArg ((neutralOrder k G E : ℂ) * ·) (stableCard_equivalence e _ hb))

end Langlands.Ngo.Nonstandard
