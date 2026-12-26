import Langlands.Endoscopy.MW.KTriplet
import Langlands.Endoscopy.MW.KPinnedProof
import Langlands.Endoscopy.MW.RealKExistenceProof

/-! # Transporting the central class of a real K-triplet -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Nonstandard LocalDuality

attribute [local instance] componentAffine componentFiniteType geometricAffine

namespace KSpace

private def centreMap {D D' : BasedDatum.{0,0,0}} (e : RootPairing.Equiv D.datum D'.datum) :
    dualCentre D →* dualCentre D' where
  toFun z := ⟨z.val.comp e.coweightMap.toAddMonoidHom.toMultiplicative, by
    intro a
    change z.val (ofAdd (e.coweightMap (D'.datum.coroot a))) = 1
    rw [RootPairing.Hom.coroot_coweightMap_apply]
    exact z.property _⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable (K : KSpace) (i j : K.family.Index)
  (p : ComponentPin (K.family.component i)) (q : ComponentPin (K.family.component j))

/-- Precomposition with the comparison on coweights, on the full center. -/
def compareCentre : dualCentre (pinningDatum p) →* dualCentre (pinningDatum q) :=
  centreMap (K.pinnedComparison j i q p)

theorem compareCentre_weil (w) (z : dualCentre (pinningDatum p)) :
    K.compareCentre i j p q (weilCentreAction p realWeilProjection w z) =
      weilCentreAction q realWeilProjection w (K.compareCentre i j p q z) := by
  have h := (kPinned_spec.2 K j i q p).2.2.2.2.2.2.1 (realWeilProjection w)
  exact congrArg (fun e => centreMap (D := pinningDatum p) (D' := pinningDatum q) e z) h

/-- Transport of continuous crossed homomorphisms. -/
def compareCocycles : WeilCocycles p realWeilProjection →* WeilCocycles q realWeilProjection where
  toFun a := ⟨fun w => K.compareCentre i j p q (a.val w),
    fun y => a.property.1 (ofAdd ((K.pinnedComparison j i q p).coweightMap y.toAdd)), by
      intro v w
      dsimp only
      rw [a.property.2, map_mul, compareCentre_weil]⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_mul' a b := Subtype.ext (funext fun w => map_mul _ (a.val w) (b.val w))

private theorem compareBoundaries :
    centralBoundaries (pinningDatum p) (weilCentreAction p realWeilProjection) ≤
      (centralBoundaries (pinningDatum q) (weilCentreAction q realWeilProjection)).comap
        (K.compareCocycles i j p q) := by
  rintro a ⟨z, hz⟩
  refine ⟨K.compareCentre i j p q z, ?_⟩
  change coboundary _ _ z = a.val at hz
  change coboundary _ _ _ = fun w => K.compareCentre i j p q (a.val w)
  rw [← hz]
  funext w
  change _ * _ = K.compareCentre i j p q (z * weilCentreAction p realWeilProjection w z⁻¹)
  rw [map_mul, compareCentre_weil, map_inv]
  rfl

/-- Transport of central classes by the comparison of a frame. -/
def compareClasses : WeilClass p realWeilProjection →* WeilClass q realWeilProjection :=
  QuotientGroup.map _ _ (K.compareCocycles i j p q) (K.compareBoundaries i j p q)

private theorem compareClasses_self (a : WeilClass p realWeilProjection) :
    K.compareClasses i i p p a = a := by
  induction a using Quotient.inductionOn with
  | _ a =>
    change centralClass _ _ (K.compareCocycles i i p p a) = centralClass _ _ a
    apply congrArg (centralClass _ _)
    apply Subtype.ext
    funext w
    change centreMap (D := pinningDatum p) (D' := pinningDatum p)
        (K.pinnedComparison i i p p) (a.val w) = a.val w
    rw [(kPinned_spec.2 K i i p p).2.2.2.2.1]
    rfl

private theorem compareClasses_comp (l) (r : ComponentPin (K.family.component l))
    (a : WeilClass p realWeilProjection) :
    K.compareClasses i l p r a = K.compareClasses j l q r (K.compareClasses i j p q a) := by
  induction a using Quotient.inductionOn with
  | _ a =>
    change centralClass _ _ (K.compareCocycles i l p r a) =
      centralClass _ _ (K.compareCocycles j l q r (K.compareCocycles i j p q a))
    apply congrArg (centralClass _ _)
    apply Subtype.ext
    funext w
    change centreMap (D := pinningDatum p) (D' := pinningDatum r)
        (K.pinnedComparison l i r p) (a.val w) = _
    rw [(kPinned_spec.2 K l j r q).2.2.2.1 i p]
    rfl

/-- The opposite comparison inverts the comparison on classes. -/
def classTransport : K.ClassTransport := fun i j p q =>
  { toFun := K.compareClasses i j p q
    invFun := K.compareClasses j i q p
    left_inv := fun a =>
      (K.compareClasses_comp i j p q i p a).symm.trans (K.compareClasses_self i p a)
    right_inv := fun a =>
      (K.compareClasses_comp j i q p j q a).symm.trans (K.compareClasses_self j q a)
    map_mul' := map_mul _ }

theorem classTransport_formula : K.TransportsClasses K.classTransport :=
  fun i j p q a => ⟨K.compareCocycles i j p q a, rfl, fun _ _ => rfl⟩

theorem classTransport_unique {E : K.ClassTransport} (hE : K.TransportsClasses E) :
    E = K.classTransport := by
  funext i j p q
  apply MulEquiv.ext
  intro c
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨b, hb, hf⟩ := hE i j p q a
  change E i j p q (centralClass _ _ a) = centralClass _ _ (K.compareCocycles i j p q a)
  rw [hb]
  apply congrArg (centralClass _ _)
  apply Subtype.ext
  funext w
  apply Subtype.ext
  exact MonoidHom.ext (fun y => hf w y.toAdd)

theorem classTransport_coherent : K.CoherentClasses K.classTransport :=
  ⟨fun i p => K.compareClasses_self i p, fun i j l p q r => K.compareClasses_comp i j p q l r⟩

end KSpace

private theorem triplet_ext {G : GroupScheme (Spec (CommRingCat.of ℝ))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {p : GaloisPinningData ℝ (AlgebraicClosure ℝ) G}
    {T T' : RealTriplet p} (hθ : T.θ = T'.θ) (ha : T.a = T'.a) : T = T' := by
  cases T
  cases T'
  cases hθ
  cases ha
  rfl

theorem kTriplet_spec : KTripletStatement := by
  refine ⟨?_, fun K => ⟨K.classTransport, K.classTransport_formula,
    fun _ h => K.classTransport_unique h⟩, ?_, ?_⟩
  · intro G hG hft p T
    obtain ⟨K, i, he, hθ⟩ := realKExistence.2.2.2 G T.reductive T.θ
    cases he
    exact ⟨⟨K, i, p, T, hθ.symm⟩, rfl, HEq.rfl, HEq.rfl⟩
  · intro K E hE
    rw [K.classTransport_unique hE]
    exact K.classTransport_coherent
  · intro A E _ j q
    obtain ⟨n, hn, h⟩ := A.T.finite
    rw [A.twist] at h
    have h' := ((kPinned_spec.2 A.space A.i j A.p q).2.2.2.2.2.2.2.2 n).mp h
    refine ⟨⟨(A.space.family.component j).reductive, A.space.θ j, ⟨n, hn, h'⟩,
      E A.i j A.p q A.T.a⟩, ⟨rfl, rfl⟩, ?_⟩
    exact fun _ hT => triplet_ext hT.1 hT.2

end Langlands.Endoscopy.MW
