import Langlands.Shimura.PEL.RightFrame.CountChart.RegularCellTraceDifference
import Langlands.Shimura.PEL.RightFrame.CountChart.RegularCellAwayTrace
import Langlands.Shimura.PEL.RightFrame.CountChart.EquivariantFixedTraceProof
import Langlands.Shimura.PEL.RightFrame.CountChart.RegularCellTrace

/-! # Recovering alternating traces at spherical level -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart

open _root_.CategoryTheory Langlands.Global KottwitzUnramified LevelHecke
open ScalarExtensionFixedVectors BaseChange Correspondence GeneralLinear.BlockShape
open GeneralLinear.Iwasawa KazhdanPatterson Unramified

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

local instance (v : FinitePlace ℚ) : Algebra ℚ (FiniteCompletion ℚ v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (NumberField.RingOfIntegers ℚ) ℚ v

/-- Recover the trace at spherical level from regular cells using one relation for the
entire alternating sum. The coefficient field may depend on the comparison place. -/
theorem cellAlternatingTrace_descent
    {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
    {τ : AlgebraInvolution ℚ A} {Γ k : Type} [Group Γ] [Field k] [CharZero k] [Algebra k ℂ]
    {q : ℕ} [Fact q.Prime] (L : PadicField.{0} q) {r : ℕ}
    (v : L.Carrierˣ) (hv : FML.ord L.Carrier (v : L.Carrier) = 1)
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (e : τ.FiniteAdelicPoints ≃ₜ* GeneralLinear (r+1) L.Carrier × H)
    (R : CompactOpenLevel H) {U U' : CompactOpenLevel τ.FiniteAdelicPoints}
    (hU : U.subgroup.map e.toMulEquiv.toMonoidHom = (sphericalSubgroup L r).prod R.subgroup)
    (hU' : U'.subgroup.map e.toMulEquiv.toMonoidHom =
      ((singletons (r+1)).leviCongruenceSubgroup L.Carrier).prod R.subgroup)
    {p : ℕ} [Fact p.Prime]
    (he : ∀ x, (e (localInclusion p τ x)).1 = 1)
    {Lp : Subgroup (τ.Points (FiniteCompletion ℚ (rationalPrimePlace p)))}
    {Kaway Kaway' : Subgroup (τ.PrimeToPoints p)}
    (hs : U.subgroup.map (τ.finiteAdelicPointsSplit p
        (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap (τ.dividingLocalMap p
        ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod Kaway)
    (hs' : U'.subgroup.map (τ.finiteAdelicPointsSplit p
        (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap (τ.dividingLocalMap p
        ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod Kaway')
    (f : LevelHeckeAlgebra ℚ Lp) (γ : Γ) (n : ℕ)
    {N : ℕ} (Y : Fin N → Action (SmoothRep.{0,0,0} k τ.FiniteAdelicPoints) Γ)
    (hY : ∀ i, (Y i).V.IsAdmissible)
    (g : τ.FiniteAdelicPoints) (hg : (e g).1 ∈ sphericalSubgroup L r)
    (hz : ∀ d : StrictWeight (r+1), cellAlternatingTrace hs' f γ n Y
      (e.symm (diagonalUnits (uniformizerDiagonal v d.val), (e g).2)) = 0) :
    cellAlternatingTrace hs f γ n Y g = 0 := by
  classical
  let Z (i : Fin N) := (extendScalarsActionFunctor ℂ Γ).obj (Y i)
  have hZ (i) : (Z i).V.IsAdmissible :=
    HeckeFactorization.isAdmissible_extendScalars (k := ℂ) (hY i)
  let K := CompactOpenLevel.mk (sphericalOpenSubgroup L r) (sphericalOpenSubgroup_isCompact L r)
  let I := CompactOpenLevel.mk ((singletons (r+1)).leviCongruenceOpenSubgroup L.Carrier)
    ((singletons (r+1)).isCompact_leviCongruenceOpenSubgroup L.Carrier)
  let t (d : StrictWeight (r+1)) := diagonalUnits (uniformizerDiagonal v d.val)
  let b (d : StrictWeight (r+1)) := e.symm (t d, (e g).2)
  have hb (d) : e (b d) = (t d, (e g).2) := e.apply_symm_apply _
  have hIK : I.subgroup ≤ K.subgroup := by
    change (singletons (r+1)).leviCongruenceSubgroup L.Carrier ≤ sphericalSubgroup L r
    simpa only [sphericalSubgroup, Conductor.principalLevelSubgroup_zero] using
      (singletons (r+1)).leviCongruenceSubgroup_le_integral L.Carrier
  choose V hV hu using fun i => exists_regularCellAwayTrace τ (Z i) (hZ i) γ n e R (e g).2 p Lp f he
  choose u hu' using hu
  obtain ⟨S, hS, htr⟩ := equivariantFixedTrace I K hIK Finset.univ V hV u
  obtain ⟨a, ha'⟩ := exists_regularCellTrace L (r := r) v hv S hS
  have hrel := htr t a ha'
  have hdeg (i : Fin N) : cellTraceDifference hs f γ n (Z i) g =
      ∑ d ∈ a.support, a d * cellTraceDifference hs' f γ n (Z i) (b d) := by
    unfold cellTraceDifference
    rw [hu' i K U hU Kaway hs g rfl, regularCell_trace_of_mem (V i) (u i) K hg,
      hrel i (Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hu' i I U' hU' Kaway' hs' (b d) (by rw [hb]), hb]
  have hzero (d) : cellAlternatingTrace hs' f γ n Z (b d) = 0 := by
    rw [cellAlternatingTrace_scalar hs' f γ n Y hY, show cellAlternatingTrace hs' f γ n Y (b d) =
      0 from hz d, map_zero]
  apply (algebraMap k ℂ).injective
  rw [← cellAlternatingTrace_scalar hs f γ n Y hY, map_zero]
  change cellAlternatingTrace hs f γ n Z g = 0
  calc
    _ = ∑ d ∈ a.support, a d * cellAlternatingTrace hs' f γ n Z (b d) := by
      simp only [cellAlternatingTrace, hdeg, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ = 0 := Finset.sum_eq_zero fun d _ => by rw [hzero, mul_zero]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart
