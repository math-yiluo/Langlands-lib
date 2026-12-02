import Langlands.BaseChange.FiniteAlgebraUnits
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicCoordinates

/-! # Local Gauss factorization for an idempotent -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer

open Set _root_.Topology

universe u v

variable (F : Type u) [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F] [T1Space F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
  [TopologicalSpace A] [IsModuleTopology F A] [IsTopologicalRing A] {e : A}

local notation "Levi" => Subalgebra.centralizer F (Set.singleton e)
local notation "Lower" => offDiagonalCorner F (1 - e)
local notation "Upper" => offDiagonalCorner F e

/-- For a finite-dimensional algebra with its module topology over a topological field
whose points are closed, multiplication in lower-unipotent, Levi, upper-unipotent order
gives continuous coordinates for units near the identity. -/
def IdempotentLocalGaussFactorizationStatement
    (F : Type u) [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F] [T1Space F]
    {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [TopologicalSpace A]
    [IsModuleTopology F A] [IsTopologicalRing A] (e : A) : Prop :=
  ∀ he : IsIdempotentElem e, ∃ U : Set Aˣ, IsOpen U ∧ (1 : Aˣ) ∈ U ∧
    ∃ (l : U → offDiagonalCorner F (1 - e))
      (m : U → (Subalgebra.centralizer F (Set.singleton e))ˣ)
      (n : U → offDiagonalCorner F e), Continuous l ∧ Continuous m ∧ Continuous n ∧
      ∀ g : U, (g : Aˣ) = upperCornerUnit F he.one_sub (l g) *
        Units.map (Subalgebra.centralizer F (Set.singleton e)).val.toMonoidHom (m g) *
        upperCornerUnit F he (n g)

theorem idempotentLocalGaussFactorization :
    IdempotentLocalGaussFactorizationStatement F e := by
  classical
  intro he
  let d (g : Aˣ) : A := e * (g : A) * e + (1 - e)
  let U := d ⁻¹' range (Units.val : Aˣ → A)
  have hVal := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  have hd : Continuous d :=
    ((continuous_const.mul Units.continuous_val).mul continuous_const).add continuous_const
  have hU : IsOpen U := hVal.isOpen_range.preimage hd
  have hOne : (1 : Aˣ) ∈ U := by
    refine ⟨1, ?_⟩
    change (1 : A) = e * 1 * e + (1 - e)
    rw [mul_one, he.eq]
    abel
  let w (g : U) : Aˣ := g.property.choose
  have hw (g : U) : (w g : A) = d g.val := g.property.choose_spec
  have hwCont : Continuous w := by
    apply hVal.isInducing.continuous_iff.mpr
    change Continuous (fun g : U => (w g : A))
    simp_rw [hw]
    exact hd.comp continuous_subtype_val
  let z0 (g : U) := (g.val : A) * ((w g)⁻¹ : Aˣ).val
  let l (g : U) : Lower :=
    ⟨cornerProjection F (1 - e) (z0 g), cornerProjection_mem F (1 - e) (z0 g)⟩
  have hl : Continuous l := by
    apply Continuous.subtype_mk
    exact (IsModuleTopology.continuous_of_linearMap (cornerProjection F (1 - e))).comp
      ((Units.continuous_val.comp continuous_subtype_val).mul
        (Units.continuous_coe_inv.comp hwCont))
  let L (g : U) := upperCornerUnit F he.one_sub (l g)
  have hL : Continuous L := Units.continuous_iff.mpr
    ⟨continuous_const.add (continuous_subtype_val.comp hl),
      continuous_const.sub (continuous_subtype_val.comp hl)⟩
  have hp (g : U) : (L g)⁻¹ * (g : Aˣ) ∈ parabolicUnits F he := by
    apply (mem_parabolicUnits_iff_of_finite F he _).2
    let f := 1 - e
    let v := (g.val : A)
    let z := (l g : A)
    let W := w g
    have hZ : z = f * (v * ((W⁻¹ : Aˣ) : A)) * e := by
      change cornerProjection F (1 - e) (z0 g) = _
      rw [cornerProjection_apply, sub_sub_cancel]
    have hFe : f * e = 0 := (idempotent_mul_rules he).2.1
    have hFz : f * z = z := by
      rw [hZ]
      calc
        _ = (f * f) * (v * ((W⁻¹ : Aˣ) : A)) * e := by simp only [mul_assoc]
        _ = _ := by rw [he.one_sub.eq]
    have hWe : (W : A) * e = e * v * e := by
      change (w g : A) * e = _
      rw [hw]
      change (e * v * e + f) * e = e * v * e
      simp only [add_mul, hFe, add_zero, mul_assoc, he.eq]
    have hZv : z * v * e = f * v * e := by
      calc
        _ = (f * (v * ((W⁻¹ : Aˣ) : A))) * (e * v * e) := by rw [hZ]; simp only [mul_assoc]
        _ = _ := by
          rw [← hWe]
          simp only [mul_assoc, Units.inv_mul_cancel_left]
    change f * ((1 - z) * v) * e = 0
    calc
      _ = f * v * e - (f * z) * v * e := by noncomm_ring
      _ = _ := by rw [hFz, hZv, sub_self]
  let p (g : U) : parabolicUnits F he := ⟨(L g)⁻¹ * (g : Aˣ), hp g⟩
  have hP : Continuous p := (hL.inv.mul continuous_subtype_val).subtype_mk _
  let c (g : U) := (parabolicUnitsHomeomorph F he).symm (p g)
  have hc : Continuous c := (parabolicUnitsHomeomorph F he).symm.continuous.comp hP
  let m (g : U) : Leviˣ := (leviUnitsEquiv F).symm (c g).1
  let n (g : U) : Upper := (((upperCornerUnitsEquiv F he).symm (c g).2) : Multiplicative Upper).toAdd
  have hm : Continuous m := (leviUnitsEquiv F).symm.continuous.comp hc.fst
  have hn : Continuous n := (upperCornerUnitsEquiv F he).symm.continuous.comp hc.snd
  refine ⟨U, hU, hOne, l, m, n, hl, hm, hn, fun g => ?_⟩
  have hmVal : Units.map (Levi).val.toMonoidHom (m g) = (c g).1.val :=
    congrArg Subtype.val ((leviUnitsEquiv F).apply_symm_apply (c g).1)
  have hnVal : upperCornerUnit F he (n g) = (c g).2.val :=
    congrArg Subtype.val ((upperCornerUnitsEquiv F he).apply_symm_apply (c g).2)
  have hpVal : (c g).1.val * (c g).2.val = (L g)⁻¹ * (g : Aˣ) :=
    congrArg Subtype.val ((parabolicUnitsHomeomorph F he).apply_symm_apply (p g))
  rw [hmVal, hnVal, mul_assoc, hpVal]
  exact (mul_inv_cancel_left (L g) (g : Aˣ)).symm

end Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
