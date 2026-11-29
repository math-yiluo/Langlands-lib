import Langlands.AlgebraicGeometry.LocallyNoetherianComponentCoproduct
import Langlands.GroupScheme.Descent.DisjointPullbackCoherence
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! # Čech data from compatible isomorphisms on connected tests -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.Descent

open Langlands.AlgebraicGeometry

/-- Isomorphisms over pairs of liftings from connected locally Noetherian tests,
with restriction and composition over all such tests. -/
structure ConnectedTestIsos {B U : Scheme.{u}} (p : U ⟶ B) (G : GroupScheme U) where
  iso (T : Scheme.{u}) [IsLocallyNoetherian T] [ConnectedSpace T]
      (a b : T ⟶ U) (h : a ≫ p = b ≫ p) : (baseChange a).obj G ≅ (baseChange b).obj G
  restrict {T Z : Scheme.{u}} [IsLocallyNoetherian T] [ConnectedSpace T]
      [IsLocallyNoetherian Z] [ConnectedSpace Z]
      (r : Z ⟶ T) (a b : T ⟶ U) (h : a ≫ p = b ≫ p) :
      pullIso r rfl rfl (iso T a b h) = iso Z (r ≫ a) (r ≫ b) (by simp only [Category.assoc, h])
  trans {T : Scheme.{u}} [IsLocallyNoetherian T] [ConnectedSpace T]
      (a b c : T ⟶ U) (hab : a ≫ p = b ≫ p) (hbc : b ≫ p = c ≫ p) :
      iso T a b hab ≪≫ iso T b c hbc = iso T a c (hab.trans hbc)

namespace ConnectedTestIsos

variable {B U : Scheme.{u}} {p : U ⟶ B} {G : GroupScheme U} (F : ConnectedTestIsos p G)

private theorem restrict_eq {T Z : Scheme.{u}} [IsLocallyNoetherian T] [ConnectedSpace T]
    [IsLocallyNoetherian Z] [ConnectedSpace Z] (r : Z ⟶ T) (a b : T ⟶ U) (hab : a ≫ p = b ≫ p)
    {a' b' : Z ⟶ U} (ha : r ≫ a = a') (hb : r ≫ b = b') (hab' : a' ≫ p = b' ≫ p) :
    pullIso r ha hb (F.iso T a b hab) = F.iso Z a' b' hab' := by
  subst a'
  subst b'
  exact F.restrict r a b hab

private theorem overlapSquare {T : Scheme.{u}} (z : T ⟶ Overlap p) :
    (z ≫ fst p) ≫ p = (z ≫ snd p) ≫ p := by
  simp only [Category.assoc, pullback.condition]

variable [IsLocallyNoetherian U] [Etale p]

private abbrev q (c : _root_.ConnectedComponents (Overlap p)) := componentι (Overlap p) c

/-- Glue the isomorphisms on the open connected components of the double overlap. -/
def overlap : OverlapIso p G :=
  DisjointComponents.pullbackIsoAlong (q (p := p)) (fun _ => rfl) (fun _ => rfl)
    (fun c => F.iso _ (q c ≫ fst p) (q c ≫ snd p) (overlapSquare (q c)))

/-- The glued overlap restricts to the specified isomorphism on every connected test. -/
theorem overlap_onTest {T : Scheme.{u}} [IsLocallyNoetherian T] [ConnectedSpace T]
    (z : T ⟶ Overlap p) {a b : T ⟶ U} (ha : z ≫ fst p = a) (hb : z ≫ snd p = b)
    (hab : a ≫ p = b ≫ p) : pullIso z ha hb F.overlap = F.iso T a b hab := by
  let c := _root_.ConnectedComponents.mk (Classical.arbitrary T)
  let j := (componentInclusionIso T c).inv ≫ componentHom z c
  have hj : j ≫ q (componentMap z c) = z := by
    simp only [j, q, Category.assoc, componentHom_ι, ← componentInclusionIso_hom,
      Iso.inv_hom_id_assoc]
  have h := DisjointComponents.pullIso_pullbackIsoAlong_factor (q (p := p))
    (fun _ => rfl) (fun _ => rfl)
    (fun d => F.iso _ (q d ≫ fst p) (q d ≫ snd p) (overlapSquare (q d)))
    (componentMap z c) j hj ha hb
  exact h.trans (F.restrict_eq j _ _ _ _ _ hab)

private theorem overlap_cocycle : Cocycle F.overlap := by
  change (iso12 F.overlap ≪≫ iso23 F.overlap).hom = (iso13 F.overlap).hom
  refine congrArg Iso.hom ?_
  let t := componentι (Triple p)
  apply DisjointComponents.pullIso_ext_along t (fun _ => rfl) (fun _ => rfl)
  intro j
  let k := t j
  let a := k ≫ p1 p
  let b := k ≫ p2 p
  let c := k ≫ p3 p
  have h12a : (k ≫ p12 p) ≫ fst p = a := Category.assoc _ _ _
  have h12b : (k ≫ p12 p) ≫ snd p = b := Category.assoc _ _ _
  have h23b : (k ≫ p23 p) ≫ fst p = b := by simp only [Category.assoc, p23_fst, b]
  have h23c : (k ≫ p23 p) ≫ snd p = c := Category.assoc _ _ _
  have h13a : (k ≫ p13 p) ≫ fst p = a := by simp only [Category.assoc, p13_fst, a]
  have h13c : (k ≫ p13 p) ≫ snd p = c := by simp only [Category.assoc, p13_snd, c]
  have hab : a ≫ p = b ≫ p := by rw [← h12a, ← h12b]; exact overlapSquare _
  have hbc : b ≫ p = c ≫ p := by rw [← h23b, ← h23c]; exact overlapSquare _
  have e12 : pullIso k rfl rfl (iso12 F.overlap) = F.iso _ a b hab :=
    (pullIso_pullIso (p12 p) k rfl rfl rfl rfl F.overlap).trans
      (F.overlap_onTest _ h12a h12b hab)
  have e23 : pullIso k rfl rfl (iso23 F.overlap) = F.iso _ b c hbc :=
    (pullIso_pullIso (p23 p) k (p23_fst p) rfl rfl rfl F.overlap).trans
      (F.overlap_onTest _ h23b h23c hbc)
  have e13 : pullIso k rfl rfl (iso13 F.overlap) = F.iso _ a c (hab.trans hbc) :=
    (pullIso_pullIso (p13 p) k (p13_fst p) (p13_snd p) rfl rfl F.overlap).trans
      (F.overlap_onTest _ h13a h13c (hab.trans hbc))
  calc
    pullIso k rfl rfl (iso12 F.overlap ≪≫ iso23 F.overlap) =
        pullIso k rfl rfl (iso12 F.overlap) ≪≫ pullIso k rfl rfl (iso23 F.overlap) :=
      pullIso_trans k rfl rfl rfl _ _
    _ = F.iso _ a b hab ≪≫ F.iso _ b c hbc := congrArg₂ (· ≪≫ ·) e12 e23
    _ = F.iso _ a c (hab.trans hbc) := F.trans a b c hab hbc
    _ = pullIso k rfl rfl (iso13 F.overlap) := e13.symm

/-- The overlap isomorphism has the Čech cocycle by the composition law on
each connected component of the triple overlap. -/
def datum : Datum p G := ⟨F.overlap, F.overlap_cocycle⟩

end ConnectedTestIsos

end Langlands.GroupScheme.Descent
