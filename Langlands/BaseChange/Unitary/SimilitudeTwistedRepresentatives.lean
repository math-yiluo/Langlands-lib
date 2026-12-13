import Langlands.BaseChange.Unitary.SimilitudeCentralizerCoordinates
import Langlands.BaseChange.Unitary.SimilitudeGeometricNormOrbit
import Langlands.BaseChange.Unitary.SimilitudeGeometricCentralizers

/-! # Finite twisted representatives in regular stable norm fibres -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.TraceFormula
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

private theorem transport_coordinates {U X Y S : Type} [Group U] [Group X] [Group Y]
    {C : Subgroup X} {D : Subgroup Y} (e : C ≃* D)
    (r : S → X →* X) (t : S → Y →* Y) (s : S → U → U)
    (he : ∀ σ (a a' : C), a'.val = r σ a.val → (e a').val = t σ (e a).val)
    (i : U →* X) (hi : Function.Injective i) (hiC : ∀ x, x ∈ Set.range i ↔ x ∈ C)
    (hiR : ∀ σ a, i (s σ a) = r σ (i a)) :
    ∃ j : U →* Y, Function.Injective j ∧ (∀ y, y ∈ Set.range j ↔ y ∈ D) ∧
      ∀ σ a, j (s σ a) = t σ (j a) := by
  let f := i.codRestrict C (fun a => (hiC _).mp ⟨a, rfl⟩)
  let j := D.subtype.comp (e.toMonoidHom.comp f)
  refine ⟨j, Subtype.val_injective.comp (e.injective.comp ?_), fun y => ?_,
    fun σ a => he σ (f a) (f (s σ a)) (hiR σ a)⟩
  · exact fun a b h => hi (congrArg Subtype.val h)
  · constructor
    · rintro ⟨a, rfl⟩
      exact (e (f a)).property
    · intro hy
      obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
      obtain ⟨a, ha⟩ := (hiC x.val).mpr x.property
      exact ⟨a, congrArg Subtype.val ((congrArg e (show f a = x from Subtype.ext ha)).trans hx)⟩

private theorem empty_representatives {X : Type} [Group X] (θ : X →* X)
    {p : X → Prop} (hp : ¬ ∃ x, p x) : Nonempty (SimilitudeFibreRepresentatives θ p) :=
  ⟨⟨0, Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a,
    fun x hx => (hp ⟨x, hx⟩).elim⟩⟩

variable {k F L : Type} [Field k] [Field F] [Field L] [Algebra k F] [Algebra k L]
  [FiniteDimensional k L] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "P" => CommAlgCat.of k F
local notation "Ω" => AlgebraicClosure F
local notation "Q" => CommAlgCat.of k Ω
local notation "W" => weilGroup k L G
local notation "J" => AffineWeil.unit k L G
local notation "act" => unitGaloisAut k L G
local notation "B" => Functor.obj (GroupScheme.baseChange (Spec.algebraMap k F)) G
local notation "bc" => affinePointsBaseChangeMulEquiv k F
local notation "r" => geometricCoefficientAction (k := k) (F := F)

set_option maxHeartbeats 1500000 in
/-- Over a nonarchimedean local field, stable norm matching to a point with torus
centralizer cuts out finitely many twisted conjugacy classes. -/
theorem nonempty_similitudeTwistedRepresentatives [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {σ : L ≃ₐ[k] L} {d : ℕ} (hσ : IsCyclicAlgebra σ d) {g : G.affinePoints P}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {t : T.toGrp ⟶ B}
    (ht : IsSimilitudeCentralizerTorus (bc F G g) t) :
    Nonempty (SimilitudeFibreRepresentatives (GroupScheme.affinePointsTarget W (act σ).asIso.hom P)
      (IsSimilitudeStableNorm J (act σ) d g)) := by
  by_cases hu : ∃ u, IsSimilitudeStableNorm J (act σ) d g u
  case neg => exact empty_representatives _ hu
  obtain ⟨u, hu⟩ := hu
  let : TopologicalSpace Ω := ⊥
  let : DiscreteTopology Ω := ⟨rfl⟩
  obtain ⟨e, he⟩ := exists_geometricCentralizerEquiv_of_similitudeStableNorm σ d hσ ht hu
  let D := ht.1.commonFiniteGaloisSplitting ht.1
  let f : D.carrier →ₐ[F] Ω := IsAlgClosed.lift
  let : Algebra D.carrier Ω := f.toRingHom.toAlgebra
  let : IsScalarTower F D.carrier Ω := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  obtain ⟨I, hI, i, hi, hiC, hiR⟩ :=
    exists_similitudeCentralizerCoordinates (G := G) (F := F) (E := D.carrier) (g := g) ht D.split_left
  obtain ⟨j, hj, hjC, hjR⟩ := transport_coordinates (S := Ω ≃ₐ[D.carrier] Ω) e
    (fun s => r G (s.restrictScalars F)) (fun s => r W (s.restrictScalars F))
    splitUnitAction (fun s => he (s.restrictScalars F)) i hi hiC hiR
  refine nonempty_similitudeFibreRepresentatives_of_split (G := W) (F := F) (E := D.carrier)
    (θ := GroupScheme.affinePointsTarget W (act σ).asIso.hom P)
    (τ := GroupScheme.affinePointsTarget W (act σ).asIso.hom Q)
    (p := IsSimilitudeStableNorm J (act σ) d g)
    (geometricPointMap_target (act σ).asIso.hom) (geometricCoefficientAction_target (act σ).asIso.hom)
    u j hj hjC hjR ?_
  exact fun x => exists_geometricTwistedConj_of_similitudeStableNorm hσ hu x.property

variable [NumberField k] {v : Langlands.Global.FinitePlace k}
  {scalar : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}
local notation "Fv" => FiniteCompletion k v
local notation "Gv" => PlaceGroupPoints k G (Sum.inr v)

set_option maxHeartbeats 1200000 in
/-- Twisted rational class representatives at the actual finite place. -/
theorem nonempty_similitudeTwistedRepresentativesAt
    {σ : L ≃ₐ[k] L} {d : ℕ} (hσ : IsCyclicAlgebra σ d) {g : Gv} {elliptic : Bool}
    (hg : IsSimilitudeRegularAt scalar v elliptic g) :
    Nonempty (SimilitudeFibreRepresentatives (GroupScheme.affinePointsTarget W (act σ).asIso.hom
      (placeCompletion k (Sum.inr v))) (IsSimilitudeStableNorm J (act σ) d g)) := by
  let : CharZero Fv := Algebra.charZero_of_charZero k Fv
  let : ValuativeRel Fv := FiniteCompletion.valuativeRel v
  let : IsNonarchimedeanLocalField Fv := FiniteCompletion.isNonarchimedeanLocalField v
  obtain ⟨_, T, t, ht, _⟩ := hg
  exact nonempty_similitudeTwistedRepresentatives (G := G) (F := Fv) (g := g) hσ ht

end Langlands.BaseChange.Unitary
