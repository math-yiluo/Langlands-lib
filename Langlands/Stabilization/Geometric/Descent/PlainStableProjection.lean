import Langlands.Stabilization.Geometric.Descent.PlainStableSupport
import Langlands.Stabilization.Geometric.Descent.StableOrbitPeriod
import Langlands.Stabilization.Geometric.Descent.EllipticQuotient

/-! # Projecting bounded stable lifts to the outer and inner indices of a period -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

open TwistedElliptic (geometricPoint)

section Field

variable {k : Type} [Field k] [CharZero k] {Z : CommGroupScheme (Spec (CommRingCat.of k))}
    {G Q : GroupScheme (Spec (CommRingCat.of k))} {i : Z.toGrp ⟶ G} {q : G ⟶ Q}

/-- A stable transporter projects through an induced central quotient. -/
theorem CentralQuotient.map_stable (h : CentralQuotient i q) {x y : rationalPoints G}
    (hs : StableConjugate h.source x y) :
    StableConjugate h.target (rationalPoints.map q x) (rationalPoints.map q y) := by
  apply (h.stableTranslations_nonempty_iff rationalComponentRatio x y).mp
  refine ⟨1, ?_⟩
  change StableConjugate h.source x (rationalPoints.map i 1 * y)
  rwa [map_one, one_mul]

end Field

variable {F : Type} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {q : GlobalCentralExtension G Q} {S : Finset (Place F)}

private theorem transport_local_stable {j k : Q.Indices S} {x y : Q.ComponentPoints S j}
    {x' y' : Q.ComponentPoints S k}
    (hx : (⟨j, x⟩ : Q.Points S) = ⟨k, x'⟩) (hy : (⟨j, y⟩ : Q.Points S) = ⟨k, y'⟩)
    (h : ∀ v : S, StableConjugate ((Q.localGroup v.val).component (j v)).reductive (x v) (y v)) :
    ∀ v : S, StableConjugate ((Q.localGroup v.val).component (k v)).reductive (x' v) (y' v) := by
  cases hx
  cases hy
  exact h

/-- The diagonal image matches the projected local tuple. The hypothesis on
 tuples allows an independent central translation at every place. -/
theorem StableLiftAt.project {i : G.Index} {u : G.ComponentPoints S (G.indices S i)}
    {s : (G.component i).points} (hs : StableLiftAt G S i u s)
    (q : GlobalCentralExtension G Q) {x : Q.ComponentPoints S (Q.indices S (q.index i))}
    (hu : (⟨q.indicesAt S (G.indices S i), q.pointsAt S (G.indices S i) u⟩ : Q.Points S) =
      ⟨Q.indices S (q.index i), x⟩) :
    StableLiftAt Q S (q.index i) x (rationalPoints.map (q.map i) s) := by
  refine ⟨hs.1.map (q.map i), transport_local_stable (q.quotientAt_eq S i s) hu ?_⟩
  exact fun v => ((q.localExtension v.val).componentQuotient (G.indices S i v)).map_stable (hs.2 v)

variable {χ : q.globalKernel.Character} {T : GeometricTests χ S}
    {A : DistributionBasis χ S T} {e : A.ΔE} {B : StableBase A e}

namespace StableBase

/-- A bounded elliptic rational point whose local stable class contains a
 lift of the chosen tuple in the quotient. -/
structure PlainLift (B : StableBase A e) where
  s : (G.component B.i).points
  elliptic : IsElliptic (G.component B.i).reductive s
  bounded : BoundedOutside S s
  localizes : ∃ u, StableLiftAt G S B.i u s ∧
    q.pointsAt S (G.indices S B.i) u = q.pointsAt S (G.indices S B.i) B.y.val

namespace PlainLift

variable (L : B.PlainLift)

theorem matchesAt : StableLiftAt Q S (q.index B.i) B.x (rationalPoints.map (q.map B.i) L.s) := by
  obtain ⟨u, hs, hu⟩ := L.localizes
  apply hs.project q
  rw [hu]
  exact B.projects

/-- The outer index is the rational stable class of the image. -/
def outer : B.Fibre := ⟨_, _, L.matchesAt, rfl⟩

def representative : B.Representative L.outer :=
  ⟨L.s, L.localizes.choose_spec.1.1, L.matchesAt, rfl⟩

theorem indicator : L.representative.indicator = 1 := by
  have h₁ := (B.quotient.isElliptic_iff rationalComponentRatio L.s).mp L.elliptic
  have h₂ := (Q.boundedOutside_iff (q.index B.i)).mp
    (GlobalKGroup.BoundedOutside.map (q.map B.i) ((G.boundedOutside_iff B.i).mpr L.bounded))
  exact ite_eq_left ⟨h₁, h₂⟩

theorem image_mem : rationalPoints.map (q.map B.i) L.s ∈ L.outer.val :=
  stableConjugate_of_isConj _ (IsConj.refl _)

variable {d : B.Fibre} (p : B.Representative d) {x : (G.component B.i).points}
    (hx : q.BoundedLift S B.i p.image x) (hd : L.outer = d)

include hd hx in
theorem lies_over : StableConjugate B.quotient.target (rationalPoints.map (q.map B.i) x)
    (rationalPoints.map (q.map B.i) L.s) := by
  have h := L.image_mem
  rw [hd, p.represents] at h
  rw [hx.1]
  exact h

/-- The inner index in the period for any bounded lift of the selected
 representative. Its underlying geometric class is independent of that lift. -/
def inner (hx : q.BoundedLift S B.i p.image x) (hd : L.outer = d) :
    B.quotient.boundedClasses S x :=
  ⟨ConjClasses.mk (geometricPoint L.s), L.s, L.bounded, L.lies_over p hx hd, rfl⟩

variable (hsc : G.toMultipleGroup.SimplyConnectedDerived)

include hsc in
private theorem projected_class_eq {a b : (G.component B.i).points}
    (ha : (G.component B.i).Semisimple a) (hb : (G.component B.i).Semisimple b)
    (hab : IsConj (geometricPoint a) (geometricPoint b)) :
    {t | StableConjugate B.quotient.target (rationalPoints.map (q.map B.i) a) t} =
    {t | StableConjugate B.quotient.target (rationalPoints.map (q.map B.i) b) t} := by
  ext t
  obtain ⟨y, rfl⟩ := B.quotient.surjective t
  have hc (x : (G.component B.i).points) (hs : (G.component B.i).Semisimple x) :=
    (semisimpleCentralizer F _ B.quotient.source x
      (((G.component B.i).semisimple_iff x).mp hs)).2 (hsc B.i)
  simp only [Set.mem_ofPred_eq, ← B.quotient.stableTranslations_nonempty_iff rationalComponentRatio]
  exact exists_congr fun z => by
    change StableConjugate B.quotient.source a _ ↔ StableConjugate B.quotient.source b _
    rw [stableConjugate_iff_isConj _ _ _ (hc a ha), stableConjugate_iff_isConj _ _ _ (hc b hb)]
    exact ⟨hab.symm.trans, hab.trans⟩

include hsc in
/-- In the simply connected derived case a common outer index is exactly
 geometric conjugacy upstairs up to an outside unit. -/
theorem outer_eq_iff (L' : B.PlainLift) {K : Levels (G.component B.i).G}
    (hK : HyperspecialOutside S K) :
    L.outer = L'.outer ↔ ∃ w : centralUnits S (q.globalKernel.embed B.i) K,
      IsConj (geometricPoint L.s) (geometricPoint (rationalPoints.map (q.globalKernel.embed B.i)
        w.val * L'.s)) := by
  constructor
  · intro he
    have ht := L'.image_mem
    rw [← he] at ht
    obtain ⟨w⟩ := (B.quotient.nonempty_unitTranslations_iff T.arch hK L.bounded L'.bounded).mpr ht
    exact ⟨w.val, StableConjugate.geometric w.property⟩
  · rintro ⟨w, hw⟩
    let b := rationalPoints.map (q.globalKernel.embed B.i) w.val * L'.s
    have hb : rationalPoints.map (q.map B.i) b = rationalPoints.map (q.map B.i) L'.s := by
      have h₀ : rationalPoints.map (q.map B.i) (rationalPoints.map (q.globalKernel.embed B.i) w.val)
          = 1 := by
        rw [← MonoidHom.mem_ker, B.quotient.kernel]
        exact ⟨w.val, rfl⟩
      rw [show b = _ * L'.s from rfl, map_mul, h₀, one_mul]
    have hs := (q.toCentralExtension.semisimple_map_iff B.i b).mp (hb.symm ▸ L'.matchesAt.1)
    have he := projected_class_eq (B := B) hsc L.representative.semisimple hs hw
    rw [hb] at he
    exact Subtype.ext he

end PlainLift

end StableBase

namespace TrivialQuotient.PlainStableRows

variable {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved}
    {U : GeometricTests (globalCharacter G) S} {D : DistributionBasis (globalCharacter G) S U}
    {C : CoefficientFamilies.{0,0,0,0} D}
    (Y : PlainStableRows W C) (a : {a // a ∈ C.Δell ∧ D.admissibleΔE a}) (d : Y.Lifts a)

/-- The same rational point, transported to the component selected by
 the projected stable base. -/
def project (B : StableBase A e) (hi : (Y.base a).i = B.i)
    (hu : (⟨q.indicesAt S (G.indices S (Y.base a).i),
      q.pointsAt S (G.indices S (Y.base a).i) (Y.base a).x⟩ : Q.Points S) =
      ⟨Q.indices S (q.index B.i), B.x⟩) :
    {L : B.PlainLift // (⟨B.i, L.s⟩ : Σ j, (G.component j).points) =
      ⟨(Y.base a).i, ((Y.data a).rep d.val).image⟩} := by
  have aux : ∀ (i : G.Index) (s : (G.component i).points) (u : G.ComponentPoints S (G.indices S i)),
      StableLiftAt G S i u s → IsElliptic (G.component i).reductive s → BoundedOutside S s →
      i = B.i → (⟨q.indicesAt S (G.indices S i), q.pointsAt S (G.indices S i) u⟩ : Q.Points S) =
      ⟨Q.indices S (q.index B.i), B.x⟩ →
      {L : B.PlainLift // (⟨B.i, L.s⟩ : Σ j, (G.component j).points) = ⟨i, s⟩} := by
    rintro i s u hs he hb rfl hu
    refine ⟨⟨s, he, hb, u, hs, ?_⟩, rfl⟩
    exact eq_of_heq (Sigma.mk.inj (hu.trans B.projects.symm)).2
  exact aux (Y.base a).i ((Y.data a).rep d.val).image (Y.base a).x
    ((Y.data a).rep d.val).matchesAt (Y.elliptic_lift a d) (Y.bounded a d) hi hu

end TrivialQuotient.PlainStableRows

end Langlands.Stabilization.Geometric.Descent
