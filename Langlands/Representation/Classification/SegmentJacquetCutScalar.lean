import Langlands.Representation.Classification.SegmentJacquetFirstBlockScalar
import Langlands.Representation.Classification.SupercuspidalTwist
import Langlands.Representation.Geometric.TwoBlockIntersectionRefinement
import Langlands.Representation.Jacquet.NormalizedCharacterTwistEquiv
import Langlands.Representation.Parabolic.FlattenedRefinementModulusCalculation
import Langlands.Representation.Shahidi.Induction

/-! # The cut scalar on a determinant twist of a segment Jacquet module -/

noncomputable section

namespace Langlands

open GeneralLinear PadicField.TopologicalData
open scoped BigOperators NNReal

universe uF uV

namespace Geometric

/-- A scalar on the first part of the cut, with identity on the complement. -/
def cutLeviScalar {n : ℕ} (l : ℕ) (hn : 0 < n) (R : Type uF) [CommRing R]
    (a : Rˣ) : (cutBlockShape l hn).Levi R :=
  if l = 0 then 1 else (cutBlockShape l hn).firstBlockLeviScalar R a

private theorem cutBlockShape_length_pos {n : ℕ} (l : ℕ) (hn : 0 < n) :
    0 < (cutBlockShape l hn).length := by
  unfold cutBlockShape
  split <;> exact Nat.zero_lt_succ _

private theorem cutBlockShape_size_first {n l : ℕ} (hn : 0 < n) (hl : 0 < l) (hle : l ≤ n) :
    (cutBlockShape l hn).size ⟨0, cutBlockShape_length_pos l hn⟩ = l := by
  suffices h : ∀ i : Fin (cutBlockShape l hn).length, i.val = 0 →
      (cutBlockShape l hn).size i = l from h _ rfl
  by_cases h : l < n
  · rw [cutBlockShape_of_proper hn hl h]
    intro i hi
    rw [show i = ⟨0, Nat.zero_lt_succ _⟩ from Fin.ext hi]
    rfl
  · have he : l = n := by omega
    rw [cutBlockShape_of_boundary hn (Or.inr he)]
    exact fun _ _ => he.symm

end Geometric

namespace Classification

open Geometric

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}

/-- The terminal scalar after twisting by the complex determinant power of exponent `s`. -/
def segmentCutTwistedScalar (Δ : Segment.{uV, uF} T) (j : ℕ) (s : ℂ)
    (a : F.Carrierˣ) : ℂ :=
  segmentTerminalScalar Δ j a *
    (((((T.normalizedAbsUnits a : ℝ≥0) : ℝ) ^ (j * Δ.rank) : ℝ) : ℂ) ^ s)

private theorem determinantNorm_cutLeviScalar {r : ℕ} (l : ℕ) (hr : 0 < r)
    (hl : l ≤ r) (a : F.Carrierˣ) :
    T.determinantNorm r ((cutBlockShape l hr).leviEmbedding F.Carrier
        (cutLeviScalar l hr F.Carrier a)) = T.normalizedAbsUnits a ^ l := by
  by_cases h : l = 0
  · subst l
    simp [cutLeviScalar]
  · let C := cutBlockShape l hr
    let i₀ : Fin C.length := ⟨0, cutBlockShape_length_pos l hr⟩
    have hs : C.size i₀ = l := cutBlockShape_size_first hr (Nat.pos_of_ne_zero h) hl
    change T.normalizedAbsUnits (determinant (C.leviEmbedding F.Carrier
        (cutLeviScalar l hr F.Carrier a))) = _
    rw [Parabolic.FlattenedModulusCalculation.determinant_leviEmbedding, map_prod]
    calc
      _ = ∏ i : Fin C.length, if i = i₀ then T.normalizedAbsUnits a ^ l else 1 := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i = i₀
        · subst i
          rw [ite_eq_left rfl, cutLeviScalar, ite_eq_right h]
          change T.determinantNorm (C.size i₀) (GeneralLinear.scalar a) = _
          rw [T.determinantNorm_scalar, hs]
        · have hv : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
          simp [cutLeviScalar, h, C, BlockShape.firstBlockLeviScalar, hi, hv]
      _ = _ := Fintype.prod_ite_eq' i₀ _

private def normalizedJacquet_determinantComplexPowerEquiv {r : ℕ} (C : BlockShape r)
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear r F.Carrier) V) (s : ℂ) :
    (T.normalizedJacquet C (twist (T.determinantComplexPower r s) ρ)).Equiv
      (twist ((T.determinantComplexPower r s).comp (C.leviEmbedding F.Carrier))
        (T.normalizedJacquet C ρ)) := by
  let χ := T.determinantComplexPower r s
  let χP := χ.comp (C.parabolic F.Carrier).subtype
  have hχ : C.unipotentRadical F.Carrier ≤ χP.ker := by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    have hdet := C.determinant_eq_one_of_mem_unipotentSubgroup
      (show g.val ∈ C.unipotentSubgroup F.Carrier from ⟨g, hg, rfl⟩)
    change (T.determinantComplexPower r s g.val : ℂ) = 1
    rw [T.determinantComplexPower_apply]
    simp [determinantNorm, hdet]
  let e := Jacquet.normalizedActionOfModulusTwistEquiv (ρ.comp (C.parabolic F.Carrier).subtype)
    (C.unipotentRadical F.Carrier) ⊤ C.top_le_normalizer_unipotentRadical χP hχ
    (C.topModulus (T.leviModulus C))
  exact Representation.Equiv.mk e.toLinearEquiv (fun m => e.isIntertwining' (C.leviToTop m))

/-- The cut Jacquet module of a complex determinant twist of a segment quotient
vanishes or the cut is a multiple of the cuspidal rank and its scalar is the
twisted terminal scalar. The integer can be zero at the empty cut. -/
def SegmentJacquetCutScalarStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p) (T : F.TopologicalData),
    letI := T.topology
    ∀ (Δ : Segment.{max uF uV, uF} T) (r : ℕ) (hΔ : Δ.degree = r)
      (π : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear r F.Carrier)),
      T.IsSegmentQuotient Δ (hΔ.symm ▸ π) →
        ∀ (l : ℕ) (hr : 0 < r), l ≤ r → ∀ s : ℂ,
          let C := cutBlockShape l hr
          let ρ := twist (T.determinantComplexPower r s) π.representation
          Subsingleton (C.JacquetModule ρ) ∨
            ∃ j : ℕ, j ≤ Δ.length ∧ l = j * Δ.rank ∧
              ∀ (a : F.Carrierˣ) (v : C.JacquetModule ρ),
                T.normalizedJacquet C ρ (cutLeviScalar l hr F.Carrier a) v =
                  segmentCutTwistedScalar Δ j s a • v

theorem segmentJacquetCutScalar : SegmentJacquetCutScalarStatement.{uF, uV} := by
  intro p hp F T
  let := T.topology
  intro Δ r hΔ π hπ l hr hl s
  subst r
  let C := cutBlockShape l hr
  let ρ := twist (T.determinantComplexPower Δ.degree s) π.representation
  change Subsingleton (C.JacquetModule ρ) ∨ _
  by_cases h0 : l = 0
  · subst l
    exact Or.inr ⟨0, Nat.zero_le _, by simp, fun a v => by
      simp [cutLeviScalar, segmentCutTwistedScalar, segmentTerminalScalar, segmentScalarValue]⟩
  let e := normalizedJacquet_determinantComplexPowerEquiv (T := T) C π.representation s
  let hC := cutBlockShape_length_pos l hr
  rcases segmentJacquetFirstBlockScalar.{uF, uV} p F T Δ π hπ C hC with hzero |
    ⟨j, hjpos, hj, hjr, hact⟩
  · exact Or.inl (e.injective.subsingleton)
  have hsize : l = j * Δ.rank := (cutBlockShape_size_first hr (Nat.pos_of_ne_zero h0) hl).symm.trans hjr
  refine Or.inr ⟨j, hj, hsize, fun a v => ?_⟩
  let m := cutLeviScalar l hr F.Carrier a
  have hm : m = C.firstBlockLeviScalar F.Carrier a := ite_eq_right h0
  have hdet : T.determinantNorm Δ.degree (C.leviEmbedding F.Carrier m) =
      T.normalizedAbsUnits a ^ l := determinantNorm_cutLeviScalar l hr hl a
  apply e.injective
  calc
    e (T.normalizedJacquet C ρ m v) =
        (T.determinantComplexPower Δ.degree s (C.leviEmbedding F.Carrier m) : ℂ) •
          T.normalizedJacquet C π.representation m (e v) :=
      LinearMap.congr_fun (e.isIntertwining' m) v
    _ = e (segmentCutTwistedScalar Δ j s a • v) := by
      rw [T.determinantComplexPower_apply, hdet, hm, hact, map_smul, smul_smul,
        segmentCutTwistedScalar, ← hsize,
        Units.val_pow_eq_pow_val, NNReal.coe_pow, mul_comm]

end Classification

end Langlands
