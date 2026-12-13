import Langlands.BaseChange.Unitary.SimilitudeSplitDescent
import Langlands.GroupScheme.AffineWeilUnit
import Langlands.GroupScheme.Torus.CommonFiniteGaloisSplitting
import Langlands.GroupScheme.Torus.SplitPointTopology

/-! # Galois coordinates for the centralizer of a regular similitude -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite
open Langlands.GroupScheme Langlands.TraceFormula
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E]
  [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]

local notation "Ω" => AlgebraicClosure F
local notation "R" => CommRingCat.of E
local notation "A" => CommAlgCat.of E Ω
local notation "D" => CommAlgCat.of F Ω
local notation "Q" => CommAlgCat.of k Ω
local notation "P" => CommAlgCat.of k F

omit [Algebra F E] [IsScalarTower F E (AlgebraicClosure F)] in
private theorem splitUnits_natural (I : Type) [Fintype I] (s : Ω ≃ₐ[E] Ω)
    (x : (splitTorus (Spec R) I).affinePoints A) :
    splitTorus.affineUnitsEquiv I R A ((splitTorus (Spec R) I).affinePointMap
      (CommAlgCat.ofHom s.toAlgHom) x) = splitUnitAction s (splitTorus.affineUnitsEquiv I R A x) := by
  funext j
  let p := Limits.Pi.π (fun _ : I => (GroupScheme.Gm (Spec R)).toGrp) j
  have h := Gm.affineUnitsEquiv_naturality R (CommAlgCat.ofHom s.toAlgHom : A ⟶ A)
    ((splitTorus (Spec R) I).affinePointsTarget p A x)
  rw [affinePointMap_apply, affinePointsTarget_apply, ← Category.assoc] at h
  exact h

set_option maxHeartbeats 600000 in
/-- The point equivalence from a splitting over `E` intertwines the absolute
Galois action over `E` with its coordinatewise action. -/
theorem exists_torus_splitUnitEquiv {T : GroupScheme (Spec (CommRingCat.of F))}
    (hT : IsSplitTorus ((GroupScheme.baseChange (Spec.algebraMap F E)).obj T)) :
    ∃ (I : Type) (_ : Finite I) (e : T.affinePoints D ≃* (I → Ωˣ)),
      ∀ (s : Ω ≃ₐ[E] Ω) x, e (geometricCoefficientAction T (s.restrictScalars F) x) =
        splitUnitAction s (e x) := by
  obtain ⟨I, hI, ⟨u⟩⟩ := hT
  let := Fintype.ofFinite I
  let t := (GroupScheme.baseChange (Spec.algebraMap F E)).obj T
  let b := affinePointsBaseChangeMulEquiv F E Ω T
  let w : t.affinePoints A ≃* (splitTorus (Spec R) I).affinePoints A :=
    ((yonedaGrp.mapIso u).app (op ((algSpec R).obj (op A)))).groupIsoToMulEquiv
  let v := splitTorus.affineUnitsEquiv I R A
  refine ⟨I, hI, (b.trans w).trans v, fun s x => ?_⟩
  have hb : b (geometricCoefficientAction T (s.restrictScalars F) x) =
      t.affinePointMap (CommAlgCat.ofHom s.toAlgHom) (b x) :=
    (affinePointsBaseChangeMulEquiv_naturality F E Ω Ω T s.toAlgHom x).symm
  change v (t.affinePointsTarget u.hom A (b _)) = splitUnitAction s (v (w (b x)))
  rw [hb, ← MonoidHom.comp_apply, ← affinePointsTarget_naturality, MonoidHom.comp_apply]
  exact splitUnits_natural I s (w (b x))

variable {G : GroupScheme (Spec (CommRingCat.of k))}
local notation "B" => Functor.obj (GroupScheme.baseChange (Spec.algebraMap k F)) G
local notation "bc" => affinePointsBaseChangeMulEquiv k F
local notation "lift" => geometricPointMap (k := k) (F := F)
local notation "act" => geometricCoefficientAction (k := k) (F := F)

set_option maxHeartbeats 700000 in
/-- Equivariant split parametrization of the full ordinary centralizer. -/
theorem exists_similitudeCentralizerCoordinates {g : G.affinePoints P}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {t : T.toGrp ⟶ B}
    (ht : IsSimilitudeCentralizerTorus (bc F G g) t)
    (hs : IsSplitTorus ((GroupScheme.baseChange (Spec.algebraMap F E)).obj T.toGrp)) :
    ∃ (I : Type) (_ : Finite I) (i : (I → Ωˣ) →* G.affinePoints Q), Function.Injective i ∧
      (∀ y, y ∈ Set.range i ↔ y ∈ twistedCentralizer (MonoidHom.id _) (lift G g)) ∧
      ∀ (s : Ω ≃ₐ[E] Ω) a, i (splitUnitAction s a) = act G (s.restrictScalars F) (i a) := by
  obtain ⟨I, hI, e, he⟩ := exists_torus_splitUnitEquiv hs
  let b := bc Ω G
  let u := GroupScheme.affinePointsTarget T.toGrp t D
  let i := b.symm.toMonoidHom.comp (u.comp e.symm.toMonoidHom)
  have hu : Function.Injective u := by
    let : IsClosedImmersion t.hom.hom.left := ht.2.1
    intro x y h
    apply Over.OverMorphism.ext
    apply (cancel_mono t.hom.hom.left).mp
    exact congrArg (fun z : (B).affinePoints D => z.left) h
  refine ⟨I, hI, i, b.symm.injective.comp (hu.comp e.symm.injective), fun y => ?_, fun s a => ?_⟩
  · have hy : y ∈ Set.range i ↔ b y ∈ u.range := by
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨e.symm a, (b.apply_symm_apply _).symm⟩
      · rintro ⟨x, hx⟩
        refine ⟨e x, ?_⟩
        change b.symm (u (e.symm (e x))) = y
        rw [e.symm_apply_apply, hx, b.symm_apply_apply]
    rw [hy, show u.range = _ from ht.2.2 D,
      affinePointsBaseChangeMulEquiv_naturality k F F Ω G (Algebra.ofId F Ω),
      twistedCentralizer_id, twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff,
      Subgroup.mem_centralizer_singleton_iff]
    exact (show b y * b (lift G g) = b (lift G g) * b y ↔ _ by
      rw [← map_mul, ← map_mul, b.injective.eq_iff])
  · have h : e.symm (splitUnitAction s a) =
        geometricCoefficientAction T.toGrp (s.restrictScalars F) (e.symm a) := by
      apply e.injective
      rw [e.apply_symm_apply, he, e.apply_symm_apply]
    apply b.injective
    change b (b.symm (u (e.symm (splitUnitAction s a)))) = b (act G _ (b.symm (u (e.symm a))))
    rw [b.apply_symm_apply, h]
    have hb (x : G.affinePoints Q) : b (act G (s.restrictScalars F) x) =
        (B).affinePointMap (CommAlgCat.ofHom (s.restrictScalars F).toAlgHom) (b x) :=
      (affinePointsBaseChangeMulEquiv_naturality k F Ω Ω G (s.restrictScalars F).toAlgHom x).symm
    rw [hb, b.apply_symm_apply, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply,
      affinePointsTarget_naturality]
    rfl

private theorem maps_id {X Y : Type} [Group X] [Group Y] (j : X →* Y) (x : X) :
    j (MonoidHom.id X x) = MonoidHom.id Y (j x) := rfl

set_option maxHeartbeats 600000 in
theorem nonempty_similitudeOrdinaryRepresentatives [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {g : G.affinePoints P}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {t : T.toGrp ⟶ B}
    (ht : IsSimilitudeCentralizerTorus (bc F G g) t) :
    Nonempty (SimilitudeFibreRepresentatives (MonoidHom.id _) (SimilitudeStablyConjugate g)) := by
  let d := ht.1.commonFiniteGaloisSplitting ht.1
  let f : d.carrier →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let : Algebra d.carrier (AlgebraicClosure F) := f.toRingHom.toAlgebra
  let : IsScalarTower F d.carrier (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  obtain ⟨I, hI, i, hi, hiC, hiR⟩ := exists_similitudeCentralizerCoordinates (G := G) (F := F) (E := d.carrier) (g := g) ht d.split_left
  refine nonempty_similitudeFibreRepresentatives_of_split (G := G) (F := F) (E := d.carrier)
    (θ := MonoidHom.id _) (τ := MonoidHom.id _)
    (p := SimilitudeStablyConjugate (G := G) (F := F) g)
    (maps_id _) (fun s => maps_id _) g i hi hiC hiR ?_
  intro x
  obtain ⟨c, -, hc⟩ := x.property
  exact ⟨c, hc⟩

open Langlands.Global Langlands.Global.AdelicGroupPoints

variable [NumberField k] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {v : Langlands.Global.FinitePlace k}
  {scalar : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}
local notation "Fv" => FiniteCompletion k v
local notation "Gv" => PlaceGroupPoints k G (Sum.inr v)

set_option maxHeartbeats 900000 in
/-- Every regular stable class at a finite place has a finite system of rational
conjugacy class representatives. -/
theorem nonempty_similitudeOrdinaryRepresentativesAt {g : Gv} {elliptic : Bool}
    (hg : IsSimilitudeRegularAt scalar v elliptic g) :
    Nonempty (SimilitudeFibreRepresentatives (MonoidHom.id Gv) (SimilitudeStablyConjugate (G := G) (F := Fv) g)) := by
  let : CharZero Fv := Algebra.charZero_of_charZero k Fv
  let : ValuativeRel Fv := FiniteCompletion.valuativeRel v
  let : IsNonarchimedeanLocalField Fv := FiniteCompletion.isNonarchimedeanLocalField v
  obtain ⟨_, T, t, ht, _⟩ := hg
  exact nonempty_similitudeOrdinaryRepresentatives (F := Fv) (G := G) (g := g) ht

end Langlands.BaseChange.Unitary
