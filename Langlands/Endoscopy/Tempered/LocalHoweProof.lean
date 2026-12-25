import Langlands.Endoscopy.Tempered.LocalHoweStatement
import Langlands.Endoscopy.Tempered.ChartFourierProof
import Langlands.Endoscopy.Tempered.HoweGermProof

/-! # Character expansion using only eventual invariance -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Filter MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation
  HarmonicAnalysis.Distribution

namespace LocalHowe

variable {G : Type*} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [LocallyCompactSpace G] [SigmaCompactSpace G]
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [TotallyDisconnectedSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    {I O : Type*} (D : CharacterGerm I Y O) {N : Set Y} (hN : D.FiniteCone G N)
    (R : ℕ → Distribution Y)
    (hi : ∀ (g : G) f, ∀ᶠ n in atTop, pushforward (Homeomorph.smul g) (R n) f = R n f)

include hN hi in
/-- Let the distributions `R n` be eventually invariant under each fixed group
element at each fixed test, and let them eventually kill every test vanishing on
the finite cone `N` of `D`. Then every test killed by all the regular and lower
orbital distributions of `D` is eventually killed by `R n`. -/
theorem vanishes
    (hz : ∀ f : SchwartzBruhat Y, (∀ x ∈ N, f x = 0) → ∀ᶠ n in atTop, R n f = 0)
    (f : SchwartzBruhat Y) (hr : ∀ a, D.regular a f = 0) (hl : ∀ j, D.lower j f = 0) :
    ∀ᶠ n in atTop, R n f = 0 := by
  let V : Submodule ℂ (SchwartzBruhat Y) :=
    { carrier := {φ | ∀ᶠ n in atTop, R n φ = 0}
      zero_mem' := Eventually.of_forall fun _ => map_zero _
      add_mem' := fun {φ b} hφ hb => (hφ.and hb).mono fun n h => by
        rw [map_add, h.1, h.2, add_zero]
      smul_mem' := fun c φ hφ => hφ.mono fun n h => by rw [map_smul, h, smul_zero] }
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V f).mp
  intro E hE
  have h := (Submodule.mem_dualAnnihilator E).mp hE
  have hinv (g : G) : pushforward (Homeomorph.smul g) E = E := by
    ext φ
    rw [pushforward_apply, ← sub_eq_zero, ← map_sub]
    apply h
    filter_upwards [hi g φ] with n hn
    rw [map_sub, ← pushforward_apply, hn, sub_self]
  have hv := HoweGerm.vanishes D hN (fun _ => E) (fun _ => hinv)
    (fun φ hφ => Eventually.of_forall fun _ => h φ (hz φ hφ)) f hr hl
  exact hv.exists.choose_spec

include hN hi in
/-- Under the same eventual invariance and `LocalHoweBounds N R`, there are a
compact open additive subgroup `L` and an index `n` at which `R n` agrees on
all `L`-invariant tests with a linear combination of the regular and lower
orbital distributions of `D`. -/
theorem coefficients [AddCommGroup Y] [Fintype O] (h : LocalHoweBounds N R) :
    ∃ (L : AddSubgroup Y) (_ : IsOpen (L : Set Y)) (_ : IsCompact (L : Set Y))
      (n : ℕ) (a : O → ℂ) (c : D.K → ℂ), ∀ f ∈ latticeInvariantTests L, R n f =
        (∑ o, a o * D.regular o f) + ∑ j, c j * D.lower j f := by
  obtain ⟨hz, L, ho, hc, W, hw, hw'⟩ := h
  obtain ⟨m, hm⟩ := eventually_atTop.mp hw'
  let V := latticeInvariantTests L
  let r (n : ℕ) : W := ⟨(R (n + m)).comp V.subtype, hm _ (Nat.le_add_left m n)⟩
  have hv (f : V) (hr : ∀ a, (D.regular a).comp V.subtype f = 0)
      (hl : ∀ j, (D.lower j).comp V.subtype f = 0) : ∀ᶠ n in atTop, (r n).val f = 0 :=
    (tendsto_add_atTop_nat m).eventually (vanishes D hN R hi hz f.val hr hl)
  obtain ⟨n, a, c, he⟩ := HoweGerm.extractCoefficients (V := V) W r
    (fun o => (D.regular o).comp V.subtype) (fun j => (D.lower j).comp V.subtype) hv
  exact ⟨L, ho, hc, n + m, a, c, fun f hf => he ⟨f, hf⟩⟩

end LocalHowe

universe g i v o k

/-- The local Fourier bounds criterion `LocalHoweStatement`: lattice invariance
of the dilated Fourier extensions together with `LocalHoweBounds` gives the
expansion of every character near the identity. -/
theorem localHowe : LocalHoweStatement.{g,i,v,o,k} := by
  intro F _ _ _ _ ψ Y _ _ _ _ _ _ _ β hs hn dY G _ _ _ _ _ _ _ _ _ μ _ _ _ _ _
    I π O _ D e N t T ht h0 he hβ hmp hN hr hl hbounds
  let := t2Space_of_finiteDimensional F Y
  let := IsModuleTopology.isTopologicalAddGroup F Y
  let := locallyCompactSpace_of_finiteDimensional F Y
  let := secondCountableTopology_of_finiteDimensional F Y
  let := compactOpenExhaustion_of_finiteDimensional F Y
  let := LocalFieldTopology.totallyDisconnectedSpace F
  let : TotallyDisconnectedSpace Y :=
    (finiteDimensionalCoordinates F Y).toHomeomorph.symm.totallyDisconnectedSpace
  have ht2 : Tendsto (fun n => (↑(t n ^ 2) : F)) atTop (𝓝 0) := by
    simpa only [Units.val_pow_eq_pow_val, zero_pow (by decide : 2 ≠ 0)] using ht.pow 2
  have hex (i : I) : ∃ (a : O → ℂ) (c : D.K → ℂ) (V : Set Y), V ∈ 𝓝 (0 : Y) ∧
      ∀ (φ : SchwartzBruhat Y) b, Function.support φ ⊆ V → InChart e φ b →
        Character.distribution μ (π.rep i) (π.adm i) b =
          (∑ r, a r * D.regular r (T φ)) + ∑ j, c j * D.lower j (T φ) := by
    obtain ⟨Q, hQ, hinv⟩ := chartFourier ψ hs hn dY e _
      h0 (Character.distribution_isConjugationInvariant μ (π.rep i) (π.adm i)) he hβ hmp
    let R (n : ℕ) := dilateDistribution (t n ^ 2) Q
    obtain ⟨hi, hu⟩ := hinv (fun n => t n ^ 2) ht2
    obtain ⟨L, ho, hc, n, a, c, h⟩ :=
      LocalHowe.coefficients D hN R hi (hbounds i Q hQ hu)
    let B := isSelfDualBicharacter_pairingCharacter ψ hs hn
    let U := (B.annihilator (L : Set Y) : Set Y)
    have hU : U ∈ 𝓝 (0 : Y) := (B.isOpen_annihilator hc).mem_nhds (AddSubgroup.zero_mem _)
    have hL : B.annihilator U = L := compactOpenDoubleAnnihilator B L dY.measure ho hc
    let s := t n ^ 2
    have hv : (fun x : Y => s⁻¹ • x) ⁻¹' U ∈ 𝓝 (0 : Y) := by
      apply (continuous_const_smul s⁻¹).continuousAt.preimage_mem_nhds
      simpa only [smul_zero] using hU
    refine ⟨fun r => a r * dilationRadius (t n) ^ D.dim,
      fun j => c j * dilationRadius (t n) ^ D.lowerDim j, _, hv, ?_⟩
    intro φ b hφ hb
    have htest : scalarDilation s (T φ) ∈ latticeInvariantTests L := by
      rw [← hL]
      exact HoweGerm.onLattice ψ hs hn dY s U φ (fun _ hx => hφ hx)
    have hcancel : R n (scalarDilation s (T φ)) = Q (T φ) := by
      change Q (scalarDilation s⁻¹ (scalarDilation s (T φ))) = Q (T φ)
      congr 1
      ext x
      rw [scalarDilation_apply, scalarDilation_apply, inv_inv, inv_smul_smul]
    rw [hQ φ b hb, ← hcancel, h _ htest]
    unfold SquareHomogeneous at hr hl
    simp only [s, T, hr, hl, mul_assoc]
  choose a c V hv h using hex
  exact ⟨a, c, fun i => ⟨V i, hv i, h i⟩⟩

end Langlands.Endoscopy.Tempered
