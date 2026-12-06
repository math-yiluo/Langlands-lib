import Langlands.BaseChange.HoweFactorizationCompositumArithmetic
import Langlands.BaseChange.PadicSubfieldResidueDegree
import Langlands.BushnellKutzko.StratumApproximationReduction
import Langlands.Group.GL.Blocks

/-! # Parahoric block sizes in a Howe factorization -/

noncomputable section

namespace Langlands.BaseChange

open BushnellKutzko GeneralLinear IntermediateField ValuativeRel Weil.Local

universe u v

/-- Multiply every block size by the same positive integer, keeping the block order. -/
def scaleBlockShape {n : ℕ} (a : ℕ) (ha : 0 < a) (α : BlockShape n) :
    BlockShape (a * n) where
  length := α.length
  size i := a * α.size i
  positive i := Nat.mul_pos ha (α.positive i)
  sum_eq := by simp only [← Finset.mul_sum, α.sum_eq]

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
  [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
  [FiniteDimensional F.Carrier K.Carrier]

private local instance (L : IntermediateField F.Carrier K.Carrier) :
    FiniteDimensional (Padic p) L := FiniteDimensional.trans (Padic p) F.Carrier L

private abbrev intermediatePadicField (L : IntermediateField F.Carrier K.Carrier) :
    PadicField p where
  Carrier := L

private local instance (E D : IntermediateField F.Carrier K.Carrier) : Algebra D ↥(E ⊔ D) :=
  (inclusion le_sup_right).toAlgebra

private local instance (E D : IntermediateField F.Carrier K.Carrier) :
    IsScalarTower D ↥(E ⊔ D) K.Carrier :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField

/-- The test at rank `[K:F]` uses the `e`-fold repetition of `r α` and
rotation exponent `r a`. The residue-degree divisibility condition for orbital
descent is equivalent to `f'` dividing every part of `α`. The resulting blocks
have sizes `r' α'_i` with `α'_i = α_i / f'`. -/
def HoweFactorizationParahoricShapesStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
    [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
    [FiniteDimensional F.Carrier K.Carrier] (E D : IntermediateField F.Carrier K.Carrier)
    [IsGalois F.Carrier E],
    F.canonicalTopologicalData.ramificationIndex =
      (intermediatePadicField F K E).canonicalTopologicalData.ramificationIndex →
    let e := subfieldRamificationIndex F.Carrier D
    let f := subfieldResidueDegree F.Carrier D
    let r := Module.finrank F.Carrier E
    let m := Module.finrank E K.Carrier
    let r' := Module.finrank D ↥(E ⊔ D)
    let m' := Module.finrank ↥(E ⊔ D) K.Carrier
    let f' := f / Nat.gcd r f
    let s := r * (m / e)
    e * s = Module.finrank F.Carrier K.Carrier ∧
    r' * m' = Module.finrank D K.Carrier ∧
    f' * m' = m / e ∧
    (∀ a d : ℤ, (e : ℤ) * a = (m : ℤ) * d → d * (s : ℤ) = (r : ℤ) * a) ∧
    ∀ α : BlockShape (m / e),
      let β := scaleBlockShape r Module.finrank_pos α
      ((∀ j, f ∣ β.size j) ↔ ∀ i, f' ∣ α.size i) ∧
      ((∀ i, f' ∣ α.size i) →
        ∃ α' : BlockShape m', ∃ hlen : α'.length = α.length,
          (∀ i, f' * α'.size i = α.size (Fin.cast hlen i)) ∧
          ∀ (β' : BlockShape (Module.finrank D K.Carrier)) (h : β'.length = β.length),
            (∀ i, f * β'.size i = β.size (Fin.cast h i)) →
            ∀ (i : Fin β'.length) (j : Fin α'.length), (i : ℕ) = j →
              β'.size i = r' * α'.size j)

/-- Proof of `HoweFactorizationParahoricShapesStatement`. -/
theorem howeFactorizationParahoricShapes : HoweFactorizationParahoricShapesStatement.{u, v} := by
  intro p _ F K _ _ _ E D _ he e f r m r' m' f' s
  have hrpos : 0 < r := Module.finrank_pos
  have hef : e * f = Module.finrank F.Carrier D :=
    subfieldRamificationIndex_mul_residueDegree F.Carrier D
  have hefpos : 0 < e * f := hef ▸ (Module.finrank_pos : 0 < Module.finrank F.Carrier D)
  have hepos : 0 < e := Nat.pos_of_mul_pos_right hefpos
  have hfpos : 0 < f := Nat.pos_of_mul_pos_left hefpos
  obtain ⟨hr, -⟩ := howeFactorizationCompositumArithmetic p F K E D he
  have hf := padicSubfieldResidueDegree p F (intermediatePadicField F K D)
  change f = _ at hf
  rw [← hf] at hr
  let g := Nat.gcd r f
  change r' = r / g at hr
  have hg : 0 < g := Nat.gcd_pos_of_pos_left f hrpos
  have hrg : r' * g = r := by rw [hr, Nat.div_mul_cancel (Nat.gcd_dvd_left r f)]
  have hfg : f' * g = f := Nat.div_mul_cancel (Nat.gcd_dvd_right r f)
  have hcop : Nat.Coprime r' f' := by
    rw [hr]
    exact Nat.coprime_div_gcd_div_gcd hg
  have hrf : r * f' = f * r' := by
    calc
      r * f' = (r' * g) * f' := by rw [hrg]
      _ = (f' * g) * r' := by ac_rfl
      _ = f * r' := by rw [hfg]
  have hr'm' : r' * m' = Module.finrank D K.Carrier :=
    Module.finrank_mul_finrank D ↥(E ⊔ D) K.Carrier
  have hrm : r * m = Module.finrank F.Carrier K.Carrier :=
    Module.finrank_mul_finrank F.Carrier E K.Carrier
  have hm : e * (f' * m') = m := by
    apply Nat.eq_of_mul_eq_mul_left hrpos
    calc
      r * (e * (f' * m')) = e * ((r * f') * m') := by ac_rfl
      _ = (e * f) * (r' * m') := by rw [hrf]; ac_rfl
      _ = Module.finrank F.Carrier K.Carrier := by
        rw [hef, hr'm', Module.finrank_mul_finrank]
      _ = r * m := hrm.symm
  have hm' : f' * m' = m / e := by rw [← hm, Nat.mul_div_cancel_left _ hepos]
  have hms : e * (m / e) = m := hm' ▸ hm
  have hs : e * s = Module.finrank F.Carrier K.Carrier := by
    calc
      e * s = r * (e * (m / e)) := by dsimp only [s]; ac_rfl
      _ = _ := by rw [hms, hrm]
  refine ⟨hs, hr'm', hm', ?_, ?_⟩
  · intro a d ha
    have hmsZ : (e : ℤ) * (↑(m / e) : ℤ) = ↑m := by exact_mod_cast hms
    have ha' : a = (↑(m / e) : ℤ) * d := by
      apply mul_left_cancel₀ (by exact_mod_cast hepos.ne' : (e : ℤ) ≠ 0)
      rw [← mul_assoc, hmsZ, ha]
    rw [ha']
    change d * (↑(r * (m / e)) : ℤ) = _
    rw [Nat.cast_mul]
    ac_rfl
  · intro α β
    have hdiv (a : ℕ) : f ∣ r * a ↔ f' ∣ a := by
      calc
        f ∣ r * a ↔ f' * g ∣ (r' * g) * a := by rw [hfg, hrg]
        _ ↔ g * f' ∣ g * (r' * a) := by
          rw [mul_comm f' g, show (r' * g) * a = g * (r' * a) by ac_rfl]
        _ ↔ f' ∣ r' * a := Nat.mul_dvd_mul_iff_left hg
        _ ↔ f' ∣ a := hcop.symm.dvd_mul_left
    refine ⟨forall_congr' (fun i => hdiv (α.size i)), ?_⟩
    intro hα
    have hf'pos : 0 < f' := Nat.pos_of_mul_pos_right (hfg ▸ hfpos)
    have hparts (i : Fin α.length) : f' * (α.size i / f') = α.size i :=
      Nat.mul_div_cancel' (hα i)
    let α' : BlockShape m' :=
      { length := α.length
        size i := α.size i / f'
        positive i := Nat.div_pos (Nat.le_of_dvd (α.positive i) (hα i)) hf'pos
        sum_eq := by
          apply Nat.eq_of_mul_eq_mul_left hf'pos
          rw [Finset.mul_sum, Finset.sum_congr rfl (fun i _ => hparts i), α.sum_eq, hm'] }
    refine ⟨α', rfl, hparts, ?_⟩
    intro β' hlen hβ' i j hij
    have hj : Fin.cast hlen i = j := Fin.ext hij
    apply Nat.eq_of_mul_eq_mul_left hfpos
    calc
      f * β'.size i = r * α.size j := (hβ' i).trans (congrArg β.size hj)
      _ = f * (r' * α'.size j) := by rw [← hparts j, ← mul_assoc, hrf, mul_assoc]

end Langlands.BaseChange
