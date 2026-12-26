import Langlands.Endoscopy.Weighted.GradedWalls
import Langlands.Endoscopy.Weighted.ExtremalCoordinatesProof
import Langlands.Endoscopy.Weighted.GradedBlockProof
import Langlands.Endoscopy.Weighted.GradedOrderProof
import Langlands.Endoscopy.Weighted.WallRepresentativeProof
import Langlands.Endoscopy.Weighted.TransportPoleProof
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Langlands.BruhatTits.Unipotent.RationalPointCompactOpen

/-! # From oriented rank-one blocks to adjacent height ratios: proof -/

noncomputable section
open Classical Filter Topology MeasureTheory Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped NNReal RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight

universe t e u v w z

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : MeasurableSpace F := borel F

/-- The opposite of the simple root of an adjacent pair is the restriction
of a root of the later chamber that is not a root of the earlier one. -/
theorem exists_entering_root {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Φ : Finset E} {a : Submodule ℝ E} {U V : Finset E} {y : a}
    (hU : U ∈ parabolics Φ a) (hadj : IsAdjacentAlong Φ a U V y) :
    ∃ β ∈ V \ U, restrictedRoot a β = -y := by
  obtain ⟨hy, hy', -⟩ := hadj
  obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hy).1
  obtain ⟨β, hβ, hβy⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hy').1
  obtain ⟨-, x, ⟨hxa, -⟩, rfl⟩ := Finset.mem_filter.mp hU
  refine ⟨β, Finset.mem_sdiff.mpr ⟨hβ, fun hβU => ?_⟩, hβy⟩
  have hγx : 0 < ⟪γ, x⟫ := (Finset.mem_filter.mp hγ).2
  have hβx : 0 < ⟪β, x⟫ := (Finset.mem_filter.mp hβU).2
  have key : ∀ α : E, ⟪α, x⟫ = ⟪restrictedRoot a α, (⟨x, hxa⟩ : a)⟫ := fun α =>
    (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := a) ⟨x, hxa⟩ α).symm
  rw [key, hβy, inner_neg_left, ← key] at hβx
  linarith

/-- The reduction of `GradedWallsStatement` to the graded block, the change
of extremal weight, the change of representative and the transport of a pole. -/
theorem gradedWalls_of (hB : RankOne.GradedBlockStatement.{t,u})
    (hO : RankOne.GradedOrderStatement.{t}) (hW : WallRepresentativeStatement.{t,u,v,w,z})
    (hTP : TransportPoleStatement.{t,u,v,w,z}) : GradedWallsStatement.{t,e,u,v,w,z} := by
  intro F _ _ _ _ I _ S G _ _ _ _ _ _ _ _ X _ M _ _ _ _ _ _ _ _ Y _ B C A H δ E _ _ _
    Q Φ a P h hI Ω J _ α c q ψ s hs hψ hG T hT wt hwt hnorm U hU V hV y hadj hUV hVU
  obtain ⟨r, N, hq, hi, hK, hU0, hν, hj, hloc, hnormal, n, D, κ, _, f, wt₀, hwt₀, hsum, hact,
    hE, ρ, v, ξ, hcont, hξ, heig, hv0, hfix, hf, hρ⟩ :=
    hG U hU V hV y hadj (hUV.trans Finset.sdiff_subset)
  -- The target weight is nonpositive on the simple root of the earlier chamber.
  have hwy : wt y ≤ 0 := by
    obtain ⟨β, hβ, hβy⟩ := exists_entering_root hU hadj
    have := hwt β (Finset.mem_sdiff.mp (hVU hβ)).1
    rw [hβy, map_neg] at this
    linarith
  obtain ⟨ex, hex⟩ : ∃ ex : ℝ, ex = wt y / wt₀ y := ⟨_, rfl⟩
  have hex0 : 0 ≤ ex := hex ▸ div_nonneg_of_nonpos hwy hwt₀.le
  have hw0 : wt₀ y ≠ 0 := hwt₀.ne
  -- On the radical the later height lies on the line of the simple root.
  have hline : ∀ u : N.D.P.U, Real.exp (-wt (h u.val V) / s) = ‖ρ u.val⁻¹ v‖ ^ ex := by
    intro u
    obtain ⟨t', -, ht⟩ := hI.positive u.val U hU V hV y hadj
    have hV' : h u.val V = t' • y := by
      have h0 := hU0 u
      simp only [Pi.neg_apply, h0, neg_zero, zero_sub, neg_neg] at ht
      exact ht
    rw [← hρ u, ← Real.exp_mul, hV', map_smul, map_smul, smul_eq_mul, smul_eq_mul, hex]
    congr 1
    field_simp
  -- The power of the norm of the polynomial vector is a field norm.
  have hvals : ∀ x, ∃ z : F, ‖(fun j => MvPolynomial.eval x (f j))‖ ^ ex = ‖z‖ := by
    intro x
    obtain ⟨hxQ, hxT⟩ := hE x
    obtain ⟨z, hz⟩ := hnorm ⟨_, hxQ⟩
    refine ⟨z, ?_⟩
    rw [hf x, ← hline (D.E x).val, hxT T hT (hVU.trans Finset.sdiff_subset)]
    exact hz
  -- The graded block.
  have : SecondCountableTopology N.D.P.U :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : LocallyCompactSpace N.D.P.U := N.D.P.closed.locallyCompactSpace
  have : BorelSpace F := ⟨rfl⟩
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have := Langlands.HarmonicAnalysis.LinearHaarScaling.Internal.nhdsNE_neBot (F := F)
  have := Langlands.HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  let ν : Measure F := Measure.addHaar
  obtain ⟨hqmp, hcomm, hvec⟩ := hB D N.D.P.du ν
  obtain ⟨hconst, horb⟩ := hvec (ρ.comp N.D.P.U.subtype) v hv0 hfix f hf
  -- The order of the polynomial vector and its rescaling.
  obtain ⟨hpole, hord⟩ := hO D.law f hconst
  obtain ⟨⟨d, hd⟩, -⟩ := hord ex hex0 hvals
  -- Coordinates on the whole Levi quotient.
  have hBN : @BorelSpace F UniformSpace.toTopologicalSpace _ := ⟨rfl⟩
  have hSN : @SecondCountableTopology F UniformSpace.toTopologicalSpace :=
    Langlands.HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  have hWC := hW.2 N (fun b => (eval (ψ r) b : F)) hnormal D.law.Δ
    (fun x j => MvPolynomial.eval x (f j)) ex (fun g => Real.exp (-wt (h g V) / s)) ν
    D.logProj hqmp (hact.mono fun b hb u => hcomm _ _ hb u) ρ v ξ hcont hξ heig
    (fun u => horb u) (fun u => by rw [horb u]; exact hline u)
  -- Transport of the pole.
  have hχ := tendsto_eval_punctured (S := S) (F := F) (ψ r) fun b hb => hψ b hb r
  have hWR := hTP N (fun b => (eval (ψ r) b : F)) (hχ.mono_right nhdsWithin_le_nhds)
    (hχ.eventually self_mem_nhdsWithin) D.law.Δ (fun x j => MvPolynomial.eval x (f j))
    (D.law.poleOrder f) d ex (fun g => Real.exp (-wt (h g V) / s)) hpole hd hWC
  refine ⟨r, d, N, hq, ?_, hi, hK, hU0, hν, hj, hloc, hWR⟩
  rw [hsum, map_smul, smul_eq_mul, hd, hex]
  ring

/-- MW II.1.5: one graded block and one extremal vector on each oriented wall
give `AdjacentHeights` for every target chamber and every weight that is
nonnegative on its roots and has field-norm height values on the reference
radical. -/
theorem gradedWalls : GradedWallsStatement.{t,e,u,v,w,z} :=
  gradedWalls_of RankOne.gradedBlock RankOne.gradedOrder wallRepresentative transportPole

end Langlands.Endoscopy.Weighted.Unramified
