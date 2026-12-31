import Langlands.Stabilization.Geometric.Descent.PairStabilizer
import Langlands.Stabilization.Geometric.Descent.SimultaneousClass
import Langlands.Stabilization.Geometric.Descent.EllipticQuotient
import Langlands.Stabilization.Geometric.Descent.WeightConjugation
import Langlands.Stabilization.Geometric.RationalUnipotentOrbitProof

/-! # Semisimple weights and component orders on simultaneous classes -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {q : GlobalCentralExtension G Q} {S : Finset (Place F)}
    {K : ∀ i, Levels (G.component i).G}

/-- A central unit leaves the source weight unchanged at any levels. -/
theorem invariantWeight_centralUnit {i : G.Index} {L : Levels (G.component i).G}
    {z : rationalPoints q.kernel.Z.toGrp} (hz : z ∈ centralUnits S (q.kernel.embed i) L)
    (s : (G.component i).points) :
    invariantWeight (G.component i).reductive S L (rationalPoints.map (q.kernel.embed i) z * s) =
      invariantWeight (G.component i).reductive S L s := by
  let h := q.toCentralExtension.componentQuotient i
  have hz' : rationalPoints.map (q.map i) (rationalPoints.map (q.kernel.embed i) z) = 1 := by
    rw [← MonoidHom.mem_ker, h.kernel]
    exact ⟨z, rfl⟩
  have he : IsElliptic (G.component i).reductive (rationalPoints.map (q.kernel.embed i) z * s) ↔
      IsElliptic (G.component i).reductive s := by
    apply (h.isElliptic_iff rationalComponentRatio _).trans
    rw [map_mul, hz', one_mul]
    exact (h.isElliptic_iff rationalComponentRatio s).symm
  unfold invariantWeight
  exact if_congr (and_congr he (exists_congr
    (conjugatesOutside_centralUnit_iff (q.kernel.central i) hz s))) rfl rfl

theorem SameRationalClass.weight_eq {a b : RationalPairs G} (h : SameRationalClass q S K a b) :
    invariantWeight (G.component a.1).reductive S (K a.1) a.2.1 =
      invariantWeight (G.component b.1).reductive S (K b.1) b.2.1 := by
  cases h with
  | @of_conj i s s' p p' z hz g hg t ht hu =>
    have hc : IsConj s' (rationalPoints.map (q.kernel.embed i) z * s) :=
      isConj_iff.mpr ⟨g⁻¹, by rw [inv_inv, hg]⟩
    exact ((invariantWeight_eq_of_isConj _ _ _ hc).trans (invariantWeight_centralUnit hz s)).symm

namespace SimultaneousClass

/-- Order of the rational component stabilizer of the local unipotent class. -/
def componentOrder : SimultaneousClass q S K → ℕ :=
  Quotient.lift (fun a : RationalPairs G => Nat.card (a.2.2.stabilizer S))
    (fun _ _ h => SameRationalClass.stabilizer_card h)

theorem componentOrder_ne_zero (c : SimultaneousClass q S K) : (c.componentOrder : ℂ) ≠ 0 := by
  induction c using Quotient.inductionOn with
  | _ a => exact a.2.2.stabilizer_ne_zero S

/-- Ellipticity and the outside conjugacy test on the source semisimple part. -/
def weight : SimultaneousClass q S K → ℂ :=
  Quotient.lift (fun a : RationalPairs G =>
    invariantWeight (G.component a.1).reductive S (K a.1) a.2.1)
    (fun _ _ h => SameRationalClass.weight_eq h)

theorem weight_eq_one_of_ne_zero {c : SimultaneousClass q S K} (h : c.weight ≠ 0) :
    c.weight = 1 := by
  induction c using Quotient.inductionOn with
  | _ a =>
    change invariantWeight (G.component a.1).reductive S (K a.1) a.2.1 ≠ 0 at h
    exact ite_eq_left ((invariantWeight_ne_zero_iff _ _ _ _).mp h)

end SimultaneousClass

end Langlands.Stabilization.Geometric.Descent
