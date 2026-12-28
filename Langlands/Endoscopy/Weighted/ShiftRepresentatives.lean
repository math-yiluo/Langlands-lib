import Langlands.Endoscopy.Weighted.PinnedFolding
import Langlands.GroupScheme.Dynamic.Functoriality

/-! # Central shifts for prescribed representatives -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Filter Topology
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted
open OrbitalTranslation

universe u v
variable {K : Type v} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  {A : CommGroupScheme (Spec (CommRingCat.of K))} {θ : G ≅ G}

/-- A change of representative intertwining ambient actions while fixing
all points of the central torus functorially. -/
structure TorusIntertwiner (i : A.toGrp ⟶ G) (x y : G ≅ G) where
  e : G ≅ G
  fixed : i ≫ e.hom = i
  action : x.hom ≫ e.hom = e.hom ≫ y.hom

namespace TorusIntertwiner
variable {i : A.toGrp ⟶ G} {x y z : G ≅ G} (h : TorusIntertwiner i x y)

def symm (h : TorusIntertwiner i x y) : TorusIntertwiner i y x where
  e := h.e.symm
  fixed := by rw [Iso.symm_hom, ← cancel_mono h.e.hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, h.fixed]
  action := by rw [Iso.symm_hom, ← cancel_mono h.e.hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Category.assoc, h.action, Iso.inv_hom_id_assoc]

def trans (h : TorusIntertwiner i x y) (g : TorusIntertwiner i y z) : TorusIntertwiner i x z where
  e := h.e ≪≫ g.e
  fixed := by rw [Iso.trans_hom, ← Category.assoc, h.fixed, g.fixed]
  action := by rw [Iso.trans_hom, ← Category.assoc, h.action, Category.assoc,
    g.action, Category.assoc]

theorem centralizer : (torusCentralizer i).comap h.e.hom = torusCentralizer i := by
  have e := torusCentralizer_eq_comap_of_iso i h.e
  rw [h.fixed] at e
  exact e.symm

theorem commute (t : rationalPoints A.toGrp) :
    (G.innerIso (rationalPoints.map i t)).hom ≫ h.e.hom =
      h.e.hom ≫ (G.innerIso (rationalPoints.map i t)).hom := by
  rw [innerIso_hom_comp, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, h.fixed]

theorem fixes (hy : i ≫ y.hom = i) (h : TorusIntertwiner i x y) : i ≫ x.hom = i := by
  rw [← cancel_mono h.e.hom, Category.assoc, h.action, ← Category.assoc, h.fixed, hy]

/-- Conjugate the shift relation at its two endpoints. -/
theorem shift {x' y' : G ≅ G} (h' : TorusIntertwiner i x' y') (t : rationalPoints A.toGrp)
    (h : TorusIntertwiner i x y) (g : G ≅ G)
    (hg : (torusCentralizer i).comap g.hom = torusCentralizer i)
    (he : y'.hom ≫ g.hom = g.hom ≫ y.hom ≫ (G.innerIso (rationalPoints.map i t)).hom) :
    ∃ f : G ≅ G, (torusCentralizer i).comap f.hom = torusCentralizer i ∧
      x'.hom ≫ f.hom = f.hom ≫ x.hom ≫ (G.innerIso (rationalPoints.map i t)).hom := by
  refine ⟨h'.e ≪≫ g ≪≫ h.symm.e, ?_, ?_⟩
  · rw [Iso.trans_hom, Iso.trans_hom, SubgroupFunctor.comap_comp, SubgroupFunctor.comap_comp,
      h.symm.centralizer, hg, h'.centralizer]
  · rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, h'.action, Category.assoc,
      ← Category.assoc y'.hom, he, Category.assoc g.hom, Category.assoc y.hom,
      h.symm.commute, ← Category.assoc y.hom, h.symm.action]
    simp only [Category.assoc]

end TorusIntertwiner

namespace ClassTorus
variable {H Y : Type*} [Group H] {Q : TwistedSpace H Y} (D : ClassTorus A θ Q)

/-- A toral parameter for a given target class and a prescribed ambient action. -/
def Represents (p : Y) (x : G ≅ G) : Prop :=
  ∃ t, Q.IsConjugate ⊤ p (D.param t) ∧ Nonempty (TorusIntertwiner D.i x (D.action t))

theorem change (h : D.GeneratorLifts) {p : Y} {x : G ≅ G} (hp : D.Represents p x)
    {s : rationalPoints D.T.toGrp} (hs : Q.IsConjugate ⊤ p (D.param s)) :
    Nonempty (TorusIntertwiner D.i x (D.action s)) := by
  obtain ⟨t, ht, ⟨a⟩⟩ := hp
  obtain ⟨g, hi, hg⟩ := D.conjugator h t s
    (MatchingFibresCount.isConjugate_trans Q (MatchingFibresCount.isConjugate_symm Q ht) hs)
  refine ⟨a.trans ⟨G.innerIso g, hi, ?_⟩⟩
  rw [action, action, adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom,
    Category.assoc, ← innerIso_mul_hom, hg, innerIso_mul_hom, ← Category.assoc,
    rationalPoints.map_apply θ.hom, ← innerIso_hom_comp, Category.assoc]

end ClassTorus

variable {I J : Type} [Fintype I] [Fintype J] {B : ShiftCoordinates K I}
  {F : Type u} [Field F] [TopologicalSpace F] {C : Type*}

open Langlands.GroupScheme.RelativeRoot in
theorem CentralTorusShifts.of_intertwiners [IsAffineHom G.X.hom] (emb : F →+* K)
    {i : B.T.toGrp ⟶ G} {x y : C → (G ≅ G)} {S : Finset (I → ℤ)} {σ : Torus F I → C → C}
    (roots_mem : ∀ χ ∈ roots i, B.coord χ ∈ S) (hfix : ∀ c, i ≫ (y c).hom = i)
    (hc : ∀ c, Nonempty (TorusIntertwiner i (x c) (y c)))
    (hs : CentralTorusShifts emb (torusCentralizer i) y
      (fun a => G.innerIso (rationalPoints.map i (B.point emb a))) S σ) :
    CentralTorusShifts emb (torusCentralizer i) x
      (fun a => G.innerIso (rationalPoints.map i (B.point emb a))) S σ := by
  let h c := (hc c).some
  refine ⟨⟨B.T, i, B.coord, B.point emb, B.split, rfl, roots_mem,
    fun c => (h c).fixes (hfix c), fun _ => rfl, B.characterValue emb⟩, fun c => ?_⟩
  filter_upwards [hs.2 c] with a ha
  obtain ⟨g, hg, he⟩ := ha
  exact TorusIntertwiner.shift (h (σ a c)) (B.point emb a) (h c) g hg he

namespace PinningClasses.PinnedLevi
variable [IsAlgClosed K] [TopologicalSpace K] [T2Space K] [IsAffineHom G.X.hom]
  {H L : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom] [IsAffineHom L.X.hom]
  {Y : Type*} {Q : TwistedSpace (rationalPoints H) Y} {D : PinningClasses H Q}
  {X : Type*} [TopologicalSpace X] [TopologicalSpace C] {b : X → Y} (E : StableProjection Q b C)
  (W : D.PinnedLevi L B.T θ)

open Langlands.GroupScheme.RelativeRoot in
/-- One matching parameter per class suffices. No compatibility of the
chosen representatives across classes is required. -/
theorem geometricAction {R : Type*} [Group R] [TopologicalSpace R] {P : TwistedSpace R X}
    (f : W.Folding) (emb : F →+* K) (M : CentralMotion E P (Torus F J))
    (ss : ∀ x : E.ss, D.Semisimple (b x.val))
    (cont : ∀ u : Γ(H.X.left, ⊤), Continuous fun x =>
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom ((D.coord (b x)).left.appTop.hom u))
    (B' : ShiftCoordinates K J) (j' : B'.T.toGrp ⟶ D.pin.torus.toGrp)
    (m : J → I → ℤ) (compat : ∀ χ, B.coord (characterLattice.comapHom W.k (W.lattice χ)) =
      pullChar m (B'.coord (characterLattice.comapHom j' χ)))
    (geom : ∀ t, M.geom t = rationalPoints.map D.pin.inclusion
      (rationalPoints.map j' (B'.point emb t)))
    (S : Finset (I → ℤ)) (roots_mem : ∀ χ ∈ roots (W.k ≫ W.p.inclusion ≫ W.i), B.coord χ ∈ S)
    (y : C → (G ≅ G)) (rep : ∀ c, ∃ x : E.ss, E.π x = c ∧
      W.source.quotient.chart.Represents (b x.val) (y c)) :
    CentralTorusShifts emb (torusCentralizer (W.k ≫ W.p.inclusion ≫ W.i)) y
      (fun a => G.innerIso (rationalPoints.map (W.k ≫ W.p.inclusion ≫ W.i) (B.point emb a))) S
      (fun a => M.σ (torusMap m a)) := by
  obtain ⟨s, hs, h⟩ := W.exists_shifts E f.comparison emb M ss cont B' j' m compat geom S roots_mem
  refine CentralTorusShifts.of_intertwiners (B := B) emb roots_mem
    (fun c => W.source.quotient.chart.action_fixed (s c)) ?_ h
  intro c
  obtain ⟨x, rfl, hx⟩ := rep c
  exact W.source.quotient.chart.change (W.source.quotient.generatorLifts (W.lifts f.comparison)) hx (hs x)

end PinningClasses.PinnedLevi
end Langlands.Endoscopy.Weighted
