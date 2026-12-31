import Langlands.Ngo.ToralTwistLinearizationProof
import Langlands.Ngo.KostantDegrees
import Langlands.Ngo.Hitchin.LinearJetInterpolation
import Langlands.Ngo.Nonstandard.LeviImage

/-! # Dimension of the split Kostant coefficient space -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

universe u
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open scoped CategoryTheory.MonObj AlgebraicGeometry.Scheme.Modules

namespace Langlands.Ngo.Nonstandard.KostantSection
open Hitchin

variable {k : Type u} [Field k] {G : GroupScheme (Spec (.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G)

theorem rank_sum (hc : GoodCharacteristic k p.base) :
    ∑ j : KostantDegree p, kostantRank p j = Module.finrank ℤ (characterLattice p.torus) := by
  obtain ⟨r, h, -⟩ := chevalleyRestriction k G p hc
  obtain ⟨δ⟩ := (toralDilation k _ _ _ p.rootDatum).1
  exact (kostantCoordinates k G p hc (characteristicMapOf p r) ⟨r, h, rfl⟩ δ).2

/-- Compare the homogeneous basis of the principal centralizer with
multiplicities in the actual weighted coordinates. -/
theorem exponent_sum (hc : GoodCharacteristic k p.base) :
    2 * (∑ j : KostantDegree p, kostantRank p j * j.down.val) = Nat.card p.rootIndex := by
  classical
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  let : FiniteDimensional k (Additive (lieKernel G k)) := Lie.finiteDimensional_lieKernel G
  obtain ⟨b, h, hb, count⟩ := Kostant.centralizer_basis p principalBorelDecomposition hc
  have bound (i) : h i < coxeterBound p.base - 1 + 1 := by
    by_contra! hn
    have hz : principalGrade p (h i) = ⊥ := by
      rw [principalGrade, ite_eq_right (by omega)]
      refine bot_unique (iSup₂_le fun a ha => ?_)
      let := Fintype.ofFinite p.rootIndex
      have hm : (p.base.height a + 1).toNat ≤ coxeterBound p.base :=
        Finset.le_sup (f := fun j => (p.base.height j + 1).toNat) (Finset.mem_univ a)
      omega
    exact b.ne_zero i (Subtype.ext (Submodule.mem_bot k |>.mp (hz ▸ hb i)))
  let f : Fin (Module.finrank ℤ (characterLattice p.torus)) → KostantDegree p :=
    fun i => ULift.up ⟨h i, bound i⟩
  have le (j : KostantDegree p) : Fintype.card {i // f i = j} ≤ kostantRank p j := by
    let v : {i // f i = j} → principalCentralizerGrade p (j.down.val : ℤ) := fun i =>
      ⟨(b i.val).val, by
        have he : h i.val = j.down.val := congrArg (fun x => x.down.val) i.property
        rw [← he]
        exact ⟨hb i.val, (b i.val).property⟩⟩
    have hv : LinearIndependent k v := by
      apply LinearIndependent.of_comp
        (Submodule.inclusion (show principalCentralizerGrade p (j.down.val : ℤ) ≤
          principalCentralizer p from inf_le_right))
      exact b.linearIndependent.comp Subtype.val Subtype.val_injective
    exact hv.fintype_card_le_finrank
  have eq : ∑ j, Fintype.card {i // f i = j} = ∑ j, kostantRank p j := by
    rw [rank_sum p hc]
    simpa using Fintype.sum_fiberwise f (fun _ => (1 : ℕ))
  have he := (Finset.sum_eq_sum_iff_of_le (fun j _ => le j)).mp eq
  have hw : ∑ j, kostantRank p j * j.down.val = ∑ i, h i := by
    change _ = ∑ i, (f i).down.val
    rw [← Fintype.sum_fiberwise' f (fun j => j.down.val)]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [he j hj]
  rw [hw, count]

variable (X : Over (Spec (.of k))) (D : LineBundle X.left)

/-- The line bundle for a single split coefficient. -/
def coefficient (j : KostantDegree p) : LineBundle X.left :=
  ⟨tensorPow D.obj (kostantWeight p j), tensorPow_isLocallyFreeRankOne X.left D _⟩

/-- Number of scalar parameters in the split coefficient spaces. -/
def dimension : ℕ :=
  ∑ j : KostantDegree p, kostantRank p j * Curve.h X (coefficient p X D j) 0

variable [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom]

theorem coefficient_dimension (hd : 0 ≤ Curve.degree X D)
    (hg : 2 * (Curve.genus X : ℤ) - 2 < Curve.degree X D) (j : KostantDegree p) :
    (Curve.h X (coefficient p X D j) 0 : ℤ) =
      j.down.val * Curve.degree X D + (1 - (Curve.genus X : ℤ) + Curve.degree X D) := by
  have he : Curve.degree X (coefficient p X D j) = kostantWeight p j * Curve.degree X D :=
    JetLifting.power_degree D _
  have hm : Curve.degree X D ≤ Curve.degree X (coefficient p X D j) := by
    rw [he]
    exact le_mul_of_one_le_left hd (by exact_mod_cast kostantWeight_pos p j)
  rw [Curve.h_zero_eq X _ (hg.trans_le hm), he, kostantWeight, Nat.cast_add, Nat.cast_one]
  ring

/-- The dimension formula with the factor two cleared. -/
theorem dimension_eq (hc : GoodCharacteristic k p.base) (hd : 0 ≤ Curve.degree X D)
    (hg : 2 * (Curve.genus X : ℤ) - 2 < Curve.degree X D) :
    2 * (dimension p X D : ℤ) = Nat.card p.rootIndex * Curve.degree X D +
      2 * (Module.finrank ℤ (characterLattice p.torus) : ℤ) *
        (1 - (Curve.genus X : ℤ) + Curve.degree X D) := by
  rw [← exponent_sum p hc, ← rank_sum p hc, dimension]
  simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, coefficient_dimension p X D hd hg,
    mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]

/-- The dimension loss for split equal-rank data with a proper subsystem
of roots stable under negation. -/
theorem subsystem_gap {H : GroupScheme (Spec (.of k))} [IsAffineHom H.X.hom]
    (q : SplitPinning H) (hc : GoodCharacteristic k p.base) (hc' : GoodCharacteristic k q.base)
    (hd : 0 ≤ Curve.degree X D) (hg : 2 * (Curve.genus X : ℤ) - 2 < Curve.degree X D)
    (hr : Module.finrank ℤ (characterLattice q.torus) = Module.finrank ℤ (characterLattice p.torus))
    (S : Set p.rootIndex) (proper : S ≠ Set.univ)
    (stable : ∀ i ∈ S, p.rootDatum.reflectionPerm i i ∈ S) (e : q.rootIndex ≃ S) :
    (Curve.degree X D).toNat + dimension q X D ≤ dimension p X D := by
  have hm := dimension_eq q X D hc' hd hg
  rw [hr, Nat.card_congr e] at hm
  apply LeviImage.dimension_gap (r := Module.finrank ℤ (characterLattice p.torus))
    (g := Curve.genus X) (LeviImage.root_gap p.rootDatum S proper stable)
  · rw [Int.toNat_of_nonneg hd]
    exact dimension_eq p X D hc hd hg
  · rw [Int.toNat_of_nonneg hd]
    exact hm

end Langlands.Ngo.Nonstandard.KostantSection
