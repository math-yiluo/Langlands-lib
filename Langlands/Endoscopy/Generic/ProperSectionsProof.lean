import Langlands.Endoscopy.Generic.ProperSections
import Langlands.Endoscopy.Generic.ProperInductionProof
import Langlands.Endoscopy.Generic.GermGeometryProof
import Langlands.Endoscopy.Tempered.SectionSlicesProof
import Langlands.Endoscopy.Tempered.DiscriminantRayProof
import Langlands.Endoscopy.Tempered.WeilTransferProof

/-! # From quotient measures on sections to genericity over proper factorizations -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Tempered Filter MulAction

universe g i s v e h j t z d o p k l r b u

/-- Orbit separation, contraction and the section masses give the regular slices of one row. -/
private theorem slices_of_section
    {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type g} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] {ψ : UnitaryAdditiveCharacter F}
    {I : Type i} {π : CharacterFamily.{g,i,v} G I} {O : Type o} [Fintype O]
    (A : GermModel.{g,i,v,o,k} ψ μ π O) [ContinuousSMul G A.Y] [SMulCommClass G F A.Y]
    {m : ℕ} (f : A.Y → Fin m → F) (X : OrbitRow μ A.Y) (c : Fˣ) (Δ : O → ℂ)
    (hf : A.OrbitFiber f) (ht : Tendsto (fun n : ℕ => ((c : F) ^ 2) ^ n) atTop (𝓝 0))
    (h : A.SectionLaw f X c Δ) : X.RegularSlices A.D c Δ := by
  let := t2Space_of_finiteDimensional F A.Y
  let := locallyCompactSpace_of_finiteDimensional F A.Y
  have := A.totallyDisconnectedSpace
  obtain ⟨hc, hinv, z, hN, -, hdist, -, hq, -⟩ := hf
  obtain ⟨hsep, heq, hpow, hsec⟩ := h
  have hterm (a : O) : ∃ N : OrbitTerm μ A.Y, N.x = A.x a ∧ A.D.regular a = N.integral := by
    obtain ⟨space, borel, ν, compat, int, he⟩ := hq a
    exact ⟨⟨A.x a, 1, space, borel, ν, compat, int⟩, rfl, LinearMap.ext he⟩
  choose N hx hreg using hterm
  have hzero (a) : f (N a).x = f 0 := by
    rw [hx]
    change A.x a ∈ f ⁻¹' {f 0}
    rw [hN]
    exact Or.inl (Set.mem_iUnion.mpr ⟨a, mem_orbit_self _⟩)
  refine sectionSlices X A.D c Δ N f hreg ?_ hsep hinv
    (fun a b => (hzero a).trans (hzero b).symm) ?_ ?_
  · intro a b g he
    rw [hx, hx] at he
    exact (hdist b a ⟨g, he⟩).symm
  · intro n a b
    induction n with
    | zero => simpa only [pow_zero, one_smul] using heq a b
    | succ n ih => simpa only [pow_succ', mul_smul] using hpow _ _ ih
  · intro a
    obtain ⟨K, η, j, u, b, ho, hk, hη, hcont, hlocal, rest⟩ := hsec a (N a) (hx a) (hreg a)
    refine ⟨K, η, j, u, b, ho, hk, by rw [hzero, hη], hlocal, ?_, rest⟩
    have hz : Tendsto (fun n : ℕ => (c ^ 2) ^ n • (X.term j).x) atTop (𝓝 (0 : A.Y)) := by
      simpa only [Units.smul_def, Units.val_pow_eq_pow_val, zero_smul] using
        ht.smul (tendsto_const_nhds (x := (X.term j).x))
    rw [← hη]
    exact hcont.tendsto.comp (hc.continuousAt.tendsto.comp hz)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
/-- Local sections give regular slices on both sides. The Fourier factor cancels the
normalization at the distinguished orbit, as required for proper packet induction. -/
theorem properSections : ProperSectionsStatement.{g,i,s,v,e,h,j,t,z,d,o,p,k,l,r,b,u} := by
  intro F _ _ _ _ _ G _ _ _ _ _ _ _ _ _ μ _ _ _ w P S _ _ C Q A alg data large ecr lower
  refine properInduction.{g,i,s,v,e,h,j,t,z,d,o,p,k,l,r,b} μ w C Q A alg ?_ large ecr lower
  intro x hp D hD
  cases data x hp D hD with
  | mk _ _ _ _ ψ O _ R _ w' M B _ _ _ _ a₀ E pair m m' f f' J X Z rank q₀ c L L'
      hM hB hu hv hK hpair hcos hd hd' hneigh hc hn hs hX hZ =>
    let Δ := fun a => normalizedNilpotentFactor E.Δw E.Δopp (pair a)
    have hΔ : Δ a₀ = normalizedNilpotentFactor E.Δw E.Δopp 1 := by simp only [Δ, hpair]
    have hnorm : fourierTransferFactor ψ M.β B.β * (E.Δw / E.Δopp) = 1 := by
      simpa only [normalizedNilpotentFactor, mul_one] using
        (weilTransfer.2 ψ M.β B.β E.qS E.q E.Q E.q' E.Q' E.e E.e'
          E.common E.extra E.εS E.εT E.εT' E.Δw E.Δs E.Δopp E.nonsingular
          E.decomp E.decomp' E.rescale E.rescale' E.related E.whittaker E.opposite).2 hK.1 hK.2
    obtain ⟨hvol, hint⟩ := hcos
    rw [← eq_inv_of_mul_eq_one_left hnorm] at hint
    have hray : CommonRay X Z M.D.dim B.D.dim q₀ c := by
      let := L.ring
      let := L.algebra
      let := L'.ring
      let := L'.algebra
      exact discriminantRay X Z M.D.dim B.D.dim q₀ c hs
    have hr := slices_of_section M f (X q₀) c Δ hM hc hX
    have hr' := slices_of_section B f' (Z q₀) c (fun _ => 1) hB hc hZ
    obtain ⟨-, -, test, -⟩ := germGeometry ψ μ D.ν Q.characters D.packet.characters M B
      w.U w.χ (fun a => (w' a).U) (fun a => (w' a).χ) a₀ E Δ f f' X Z D.matching rank q₀ c
      hM hB hu hv hK hΔ hvol hint hd hd' hneigh hc hn hray hr hr'
    exact ⟨⟨ψ, O, R, w', test⟩⟩

end Langlands.Endoscopy.Generic
