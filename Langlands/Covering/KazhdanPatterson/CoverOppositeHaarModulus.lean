import Langlands.Covering.KazhdanPatterson.OppositeCoverParabolic
import Langlands.Covering.KazhdanPatterson.KPOppositeModulus
import Langlands.AllFieldBZ.Representation.Geometric.IntersectionLeviDiagonalCharacterInfinite
import Langlands.LocalField.ValuativeInfinite
import Langlands.Representation.Aubert.General.CorrectedOrbitJacquet
import Langlands.Representation.Twist.RealPower

/-! # Reciprocal Haar moduli for the two covered block radicals -/

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Langlands.ClosedSemidirect.Triple

open Aubert.General.CorrectedFiltration (mulEquivHaarChar_eq_closedNormalizerCharacter)

/-- The Haar modulus on the lifted radical is the modulus at the projected Levi element.
The continuous splitting identifies the two conjugation actions. -/
theorem centralLift_modulus
    {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [LocallyCompactSpace E] [T2Space E]
    (T : Triple G) (q : E →* G) (s : T.U →* E) (hs : ∀ u, q (s u) = u.val)
    (e : ℕ) (hpow : Function.Surjective (fun u : T.U => u ^ e))
    (hc : q.ker ≤ Subgroup.center E) (hk : ∀ z ∈ q.ker, z ^ e = 1)
    (hq : Continuous q) (hscont : Continuous s) (m : T.M.comap q) :
    (T.centralLift q s hs e hpow hc hk hq hscont).modulus m =
      T.modulus ⟨q m.val, m.property⟩ := by
  let T' := T.centralLift q s hs e hpow hc hk hq hscont
  let m₀ : T.M := ⟨q m.val, m.property⟩
  let : LocallyCompactSpace T.U := T.closed_U.locallyCompactSpace
  let : MeasurableSpace T.U := borel T.U
  let : BorelSpace T.U := ⟨rfl⟩
  have h := mulEquivHaarChar_eq_closedNormalizerCharacter T'.U T'.closed_U
    ⟨m.val, T'.normalizes m.property⟩ (T.radicalLiftContinuousEquiv q s hs hq hscont)
    (HaarModulus.normalizerConj T.U ⟨m₀.val, T.normalizes m₀.property⟩)
    (fun u => (T.conjugate_radicalLift q s hs e hpow hc hk m u).symm)
  exact Units.ext h.symm

end Langlands.ClosedSemidirect.Triple

namespace Langlands.KazhdanPatterson

open Aubert.General.CorrectedFiltration (mulEquivHaarChar_eq_closedNormalizerCharacter)
open GeneralLinear (BlockShape inverseTranspose inverseTranspose_coe)
open Geometric.DiagonalCharacter (diagonalUnit leviEmbedding_diagonalUnit)
open NormalizedTwoCocycle.Extension (projection projection_surjective)

universe u

section Linear

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
  {r : ℕ} [LocallyCompactSpace (GeneralLinear r F)] (B : BlockShape r)

private theorem blockModulus_mul_opposite_of_inverseTranspose
    (m : B.leviSubgroup F) (hm : inverseTranspose r F m.val = m.val⁻¹) :
    (blockParabolicTriple B).modulus m * (oppositeBlockParabolicTriple B).modulus m = 1 := by
  let U := blockParabolicTriple (F := F) B
  let O := oppositeBlockParabolicTriple (F := F) B
  have : LocallyCompactSpace (B.unipotentSubgroup F) :=
    (B.isClosed_unipotentSubgroup F).locallyCompactSpace
  let : MeasurableSpace (B.unipotentSubgroup F) := borel _
  have : BorelSpace (B.unipotentSubgroup F) := ⟨rfl⟩
  have h := mulEquivHaarChar_eq_closedNormalizerCharacter O.U O.closed_U
    ⟨m.val⁻¹, O.normalizes ((B.leviSubgroup F).inv_mem m.property)⟩
    (oppositeBlockRadicalEquiv (F := F) B)
    (HaarModulus.normalizerConj U.U ⟨m.val, U.normalizes m.property⟩) (by
      intro x
      change inverseTranspose r F (m.val * x.val * m.val⁻¹) =
        m.val⁻¹ * inverseTranspose r F x.val * (m.val⁻¹)⁻¹
      rw [map_mul, map_mul, map_inv, hm])
  have h' : (blockParabolicTriple (F := F) B).modulus m =
      (oppositeBlockParabolicTriple (F := F) B).modulus m⁻¹ := Units.ext h
  rw [h']
  exact map_mul_eq_one _ (inv_mul_cancel m)

/-- The Haar moduli of the upper and lower radicals of a block shape are reciprocal on
its common Levi. Inverse transpose proves this on diagonal matrices, which determine
the product character over an infinite field. -/
theorem blockModulus_mul_opposite [Infinite F] (m : B.leviSubgroup F) :
    (blockParabolicTriple B).modulus m * (oppositeBlockParabolicTriple B).modulus m = 1 := by
  let U := blockParabolicTriple (F := F) B
  let O := oppositeBlockParabolicTriple (F := F) B
  let e := B.leviEquiv F
  let μU : B.leviSubgroup F →* ℝ≥0ˣ := U.modulus
  let μO : B.leviSubgroup F →* ℝ≥0ˣ := O.modulus
  let χ : B.Levi F →* ℂˣ := positiveUnitsToComplex.comp ((μU * μO).comp e.toMonoidHom)
  have hdiag (t : ∀ i, Fin (B.size i) → Fˣ) : χ (fun i => diagonalUnit (t i)) = 1 := by
    let d := e (fun i => diagonalUnit (t i))
    have hd : inverseTranspose r F d.val = d.val⁻¹ := by
      apply Units.ext
      rw [inverseTranspose_coe]
      change (d⁻¹).val.val.transpose = (d⁻¹).val.val
      have hinv (i : Fin B.length) : (diagonalUnit (t i))⁻¹ = diagonalUnit ((t i)⁻¹) :=
        Units.ext rfl
      have hdInv : d⁻¹ = e (fun i => diagonalUnit ((t i)⁻¹)) := by
        change (e (fun i => diagonalUnit (t i)))⁻¹ = _
        rw [← map_inv]
        exact congrArg e (funext hinv)
      rw [hdInv]
      change (B.leviEmbedding F _).val.transpose = (B.leviEmbedding F _).val
      rw [leviEmbedding_diagonalUnit, Matrix.diagonal_transpose]
    change positiveUnitsToComplex ((blockParabolicTriple (F := F) B).modulus d *
      (oppositeBlockParabolicTriple (F := F) B).modulus d) = 1
    rw [blockModulus_mul_opposite_of_inverseTranspose B d hd, map_one]
  have h := AllFieldBZ.Geometric.DiagonalCharacter.character_pi_GL B.size χ hdiag (e.symm m)
  have h' : positiveUnitsToComplex ((blockParabolicTriple (F := F) B).modulus (e (e.symm m)) *
      (oppositeBlockParabolicTriple (F := F) B).modulus (e (e.symm m))) = 1 := h
  rw [e.apply_symm_apply] at h'
  apply Units.ext
  apply NNReal.coe_injective
  simpa only [coe_positiveUnitsToComplex, Complex.ofReal_re, Units.val_one, Complex.one_re,
    NNReal.coe_one] using congrArg (fun z : ℂˣ => (z : ℂ).re) h'

end Linear

section Cover

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (B : BlockShape r)

/-- The actual closed-radical Haar characters for the standard and opposite covered
parabolics are reciprocal on their common covered Levi. -/
theorem kpParabolicModulus_mul_opposite (m : leviPreimage B σ) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    (kpParabolicTriple σ D hn B).modulus m * (kpOppositeParabolicTriple σ D hn B).modulus m = 1 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  have hinv : (kpOppositeParabolicTriple σ D hn B).modulus m =
      ((kpParabolicTriple σ D hn B).modulus m)⁻¹ :=
    kpOppositeModulus_inverse σ D hn B m
  rw [hinv]
  simp

end Cover

end Langlands.KazhdanPatterson
