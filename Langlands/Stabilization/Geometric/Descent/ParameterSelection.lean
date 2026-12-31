import Langlands.Stabilization.Geometric.Descent.ParameterCentralizer
import Langlands.Stabilization.Geometric.Descent.ParameterSummation

/-! # Representatives and equivalence classes in the endoscopic parameter fibre -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Langlands.Galois
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Stabilization.Geometric.Descent.Parameter.MatchedPair

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Singular Coefficient Elliptic
open Elliptic.KottwitzBoundaryProof

attribute [local instance] torus_smooth

variable {F : Type} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  {L R : MatrixLGroup Gal(AlgebraicClosure F/F)}
  {x : rationalPoints G} {E : EllipticPresentation x}
  {hi : (G.pointCentralizer x).IsRepresentedBy i} {hI : IsConnectedReductive I}
  [IsSeparated G.X.hom] {M : DualModel F G L} {N : DualModel F I R}
  {B : GaloisEllipticTriple F R} {s : centreRep (Elliptic.torusAction E.choice)}
  {h : Realizes (E.centralizerChoice hi hI) N s B.toGaloisEllipticDatum}
  (hG : IsConnectedReductive G)
local notation "f" => dualCentreMap hI hG i
local notation "Y" => WeylData.Fibre (base h) f (WeylData.cocycle (base h))

/-- Lifting the dual datum to a triple is the only realization input here.
 Each parameter admits a match with a closed geometric embedding. -/
theorem exists_closed (M : DualModel F G L)
    (h : Realizes (E.centralizerChoice hi hI) N s B.toGaloisEllipticDatum)
    (lift : ∀ D : GaloisEllipticDatum F L, ∃ A : GaloisEllipticTriple F L,
      A.toGaloisEllipticDatum = D)
    (y : (base h).Fibre f (base h).cocycle) :
    ∃ c : MatchedPair M h, c.parameter hG = y ∧ IsClosedSubgroup c.inclusion := by
  obtain ⟨⟨t, hz, D, ht⟩, hy⟩ := (base h).parameter_surjective hG M y
  obtain ⟨A, rfl⟩ := lift D
  obtain ⟨m, _⟩ := ht.match_exists (chosenChoice F A.H A.quasiSplit.isConnectedReductive)
  obtain ⟨n, _⟩ := h.match_exists (chosenChoice F B.H B.quasiSplit.isConnectedReductive)
  obtain ⟨j, hj, he⟩ := m.closed_embedding n h ht hz
  exact ⟨⟨A, t, hz, ht, m, n, j, he⟩, hy, hj⟩

variable (qs : IsQuasiSplit G) (triples : GaloisEllipticTripleStatement)

/-- One geometric match for every class, for a quasi-split ambient group. -/
def select (M : DualModel F G L)
    (h : Realizes (E.centralizerChoice hi hI) N s B.toGaloisEllipticDatum)
    (qs : IsQuasiSplit G) (triples : GaloisEllipticTripleStatement) : Selection hG M h :=
  fun y => let ex := exists_closed hG M h (fun D => ((triples qs ⟨M⟩).1 D).2) y
           ⟨ex.choose, ex.choose_spec.1⟩

theorem select_closed (y : Y) : IsClosedSubgroup (select hG M h qs triples y).val.inclusion :=
  (exists_closed hG M h (fun D => ((triples qs ⟨M⟩).1 D).2) y).choose_spec.2

/-- Matches are identified by a rational descendant Weyl representative
 inducing an isomorphism of their ambient Galois elliptic data. -/
def transportSetoid (M : DualModel F G L)
    (h : Realizes (E.centralizerChoice hi hI) N s B.toGaloisEllipticDatum) :
    Setoid (MatchedPair M h) :=
  Setoid.ker (fun c : MatchedPair M h => c.parameter hG)

theorem transport_iff (c u : MatchedPair M h) :
    (transportSetoid hG M h).r u c ↔
    ∃ w ∈ (base h).rational, ∃ g, Represents (a := E.choice) M w g ∧
      c.ambient.toGaloisEllipticDatum.IsIso u.ambient.toGaloisEllipticDatum g :=
  c.parameter_eq hG u

/-- Any selection yields the same forward equivalence from the quotient
 by transport to the cohomological fibre, including the empty case. -/
def classesEquiv (c : Selection hG M h) : Quotient (transportSetoid hG M h) ≃ Y where
  toFun := Quotient.lift (fun u => u.parameter hG) (fun _ _ hu => hu)
  invFun := fun y => Quotient.mk _ (c y).val
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ u => exact Quotient.sound (c (u.parameter hG)).property
  right_inv := fun y => (c y).property

theorem classesEquiv_apply (c : Selection hG M h) (u : MatchedPair M h) :
    classesEquiv hG c (Quotient.mk _ u) = u.parameter hG := rfl

/-- The chosen matches form a transversal for the transport relation. -/
theorem unique_representative (c : Selection hG M h) (u : MatchedPair M h) :
    ∃! y : Y, (transportSetoid hG M h).r (c y).val u := by
  refine ⟨u.parameter hG, (c _).property, fun y hy => ?_⟩
  exact (c y).property.symm.trans hy

/-- The multiplicity of each transport class in the twist sum is the
 order of the shift subgroup, when a match exists. -/
theorem class_count (c : Selection hG M h) (u : MatchedPair M h) :
    Nat.card (twists f) = Nat.card (Quotient (transportSetoid hG M h)) *
      Nat.card ((base h).shifts f) := by
  rw [Nat.card_congr (classesEquiv hG c),
    Nat.card_congr (WeylData.fibreEquiv (u.parameter hG)), Nat.card_prod]

/-- Independence of the chosen representatives needs invariance of the
 transfer entries only where the unipotent coefficient is nonzero. -/
theorem row_congr {U : Type*} (c d : Selection hG M h) (b : U → ℂ)
    (Δ : MatchedPair M h → U → ℂ)
    (hΔ : ∀ p q, (transportSetoid hG M h).r p q → ∀ u, b u ≠ 0 → Δ p u = Δ q u) :
    row hG c b Δ = row hG d b Δ := by
  unfold row
  congr 1
  apply finsum_congr
  intro y
  rw [(c y).val.weight hG, (d y).val.weight hG]
  congr 1
  apply finsum_congr
  intro u
  by_cases hu : b u = 0
  · simp [hu]
  rw [hΔ _ _ ((c y).property.trans (d y).property.symm) u hu]

end Langlands.Stabilization.Geometric.Descent.Parameter.MatchedPair
