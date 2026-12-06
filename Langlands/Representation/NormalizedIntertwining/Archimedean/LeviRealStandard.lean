import Langlands.Representation.Archimedean.RealCartanBlockLayout
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviGKEquiv
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviRealFourier
import Langlands.Representation.NormalizedIntertwining.Archimedean.ReverseInducedKernel
import Langlands.Representation.Archimedean.RealStandardComplexTwist
import Langlands.Representation.Archimedean.RealLeviSlices
import Langlands.Representation.Archimedean.RealReverseIntertwinerKernel
import Langlands.Representation.Archimedean.RealLeviChartIntegrable
import Langlands.Representation.Archimedean.RealLeviParabolicIntegration
import Langlands.Representation.Archimedean.RealTemperedIrreducibleProof
import Langlands.Representation.Archimedean.RealInjectiveIntertwinerStages

/-!
# Block induction of real discrete series as a standard module

For `GL_N(ℝ)`, blocks `δ_i` with Langlands parameters `[x_i]` and complex parameters `s_i`, the
block induction `I(δ, s)_K` is `(𝔤, K)`-isomorphic to the `O(N)`-finite functions of the real
standard module of the list of the `x_i` twisted by `|det|^{s_i}`. With the Library's kernel
property of intertwiners to reversed standard modules this proves `ReverseInducedKernelFor`
for `GL_N(ℝ)`. See the paired Markdown.
-/

noncomputable section

open Matrix
open scoped Manifold ContDiff NNReal Matrix.Norms.Operator TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LeviTensor

/-! ### Lists of twisted blocks -/

/-- The list of the real blocks `x_i` twisted by `|det|^{s_i}`. -/
def realTwistedList {c : ℕ} (x : Fin c → RealBlock) (s : Fin c → ℂ) : List RealBlock :=
  List.ofFn fun i => RealComplexTwist.realBlockComplexTwist (s i) (x i)

theorem flat_singleton {c : ℕ} (y : Fin c → RealBlock) :
    RealLeviSlices.flat (fun i => [y i]) = List.ofFn y := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [RealLeviSlices.flat_succ, ih, List.ofFn_succ]
    rfl

theorem realBlockExponent_complexTwist (c : ℂ) (x : RealBlock) :
    realBlockExponent (RealComplexTwist.realBlockComplexTwist c x) =
      realBlockExponent x + c.re := by
  cases x with
  | character d =>
    simp [RealComplexTwist.realBlockComplexTwist, realBlockExponent,
      RealJacquetFrobenius.charData]
  | induced d =>
    simp [RealComplexTwist.realBlockComplexTwist, realBlockExponent,
      characterOfParams_exponent]

theorem realInducedBlockAt_singleton {x : RealBlock} {p : ℕ} {d : ComplexCharacterData}
    (h : realInducedBlockAt [x] p = some d) : p = 0 ∧ x = .induced d := by
  match x, p, h with
  | .character _, 0, h => simp [realInducedBlockAt] at h
  | .character _, _ + 1, h => simp [realInducedBlockAt] at h
  | .induced _, 0, h =>
    simp only [realInducedBlockAt, Option.some.injEq] at h
    exact ⟨rfl, by rw [h]⟩
  | .induced _, 1, h => simp [realInducedBlockAt] at h
  | .induced _, _ + 2, h => simp [realInducedBlockAt] at h

variable {N : ℕ} {B : BlockShape N}

theorem sz_twisted (x : Fin B.length → RealBlock) (s : Fin B.length → ℂ)
    (hx : ∀ i, (x i).rank = B.size i) :
    RealLeviSlices.sz (fun i => [RealComplexTwist.realBlockComplexTwist (s i) (x i)]) =
      B.size :=
  funext fun i => by
    simp only [RealLeviSlices.sz, Langlands.Archimedean.RealCartanBlockLayout.realRank_singleton,
      RealComplexTwist.realBlockComplexTwist_rank, hx]

theorem realRank_twistedList (x : Fin B.length → RealBlock) (s : Fin B.length → ℂ)
    (hx : ∀ i, (x i).rank = B.size i) : realRank (realTwistedList x s) = N := by
  rw [realTwistedList, ← flat_singleton, RealLeviSlices.realRank_flat, sz_twisted x s hx,
    B.sum_eq]

theorem realPositionCharacter_twistedList (x : Fin B.length → RealBlock)
    (s : Fin B.length → ℂ) (hx : ∀ i, (x i).rank = B.size i) (i : Fin B.length)
    (a : Fin (B.size i)) (t : ℝˣ) :
    realPositionCharacter (realTwistedList x s) (B.indexEquiv ⟨i, a⟩) t =
      realPositionCharacter [x i] a t * ((‖(t : ℝ)‖ ^ Module.finrank ℝ ℝ : ℝ) : ℂ) ^ s i := by
  have hsz := sz_twisted x s hx
  have h := RealLeviSlices.realPositionCharacter_flat
    (fun j => [RealComplexTwist.realBlockComplexTwist (s j) (x j)]) i a
    (by rw [hsz]; exact a.2)
  rw [hsz, flat_singleton] at h
  rw [realTwistedList, val_indexEquiv, h]
  have h2 := RealComplexTwist.realPositionCharacter_map_complexTwist (s i) [x i] a
    (by rw [Langlands.Archimedean.RealCartanBlockLayout.realRank_singleton, hx]; exact a.2) t
  simp only [List.map_cons, List.map_nil] at h2
  rw [h2, Module.finrank_self, pow_one, Real.norm_eq_abs]

theorem realInducedBlockAt_twistedList (x : Fin B.length → RealBlock)
    (s : Fin B.length → ℂ) (hx : ∀ i, (x i).rank = B.size i) (i : Fin B.length)
    {a : ℕ} (ha : a < B.size i) :
    realInducedBlockAt (realTwistedList x s) (RealLeviChart.start B.size i + a) =
      (realInducedBlockAt [x i] a).map
        fun d => characterOfParams d.weight (d.exponent + s i) := by
  have hsz := sz_twisted x s hx
  have h := RealLeviSlices.realInducedBlockAt_flat
    (fun j => [RealComplexTwist.realBlockComplexTwist (s j) (x j)]) i a
    (by rw [hsz]; exact ha)
  rw [hsz, flat_singleton] at h
  rw [realTwistedList, h]
  exact RealComplexTwist.realInducedBlockAt_map_complexTwist (s i) [x i] a

/-! ### Block restrictions and transfers -/

theorem blockRestriction_mem_realStandardModule (x : Fin B.length → RealBlock)
    (s : Fin B.length → ℂ) (hx : ∀ i, (x i).rank = B.size i)
    {h : Langlands.GeneralLinear N ℝ → ℂ} (hh : h ∈ realStandardModule N (realTwistedList x s))
    (i : Fin B.length) :
    blockRestriction s i h ∈ realStandardModule (B.size i) [x i] := by
  refine ⟨blockRestriction_mem_principalSeries (χ := realPositionCharacter (realTwistedList x s))
    (χb := fun j => realPositionCharacter [x j]) (realPositionCharacter_twistedList x s hx)
    (fun j a => RealLeviSlices.realPositionCharacter_one _ _) hh.1 i,
    fun p d hd k hk g => ?_⟩
  obtain ⟨rfl, hxi⟩ := realInducedBlockAt_singleton hd
  have hsize : B.size i = 2 := by rw [← hx i, hxi]; rfl
  have ha : 0 + 1 < B.size i := by omega
  refine blockFourierCoefficient_blockRestriction_eq_zero s ha (fun g' => ?_) g
  have hd' := realInducedBlockAt_twistedList x s hx i (a := 0) (by omega)
  rw [hd, Option.map_some] at hd'
  exact hh.2 _ _ hd' k (by rwa [characterOfParams_weight]) g'

theorem blockRestriction_mem_kFiniteFunctions (x : Fin B.length → RealBlock)
    (s : Fin B.length → ℂ) (hx : ∀ i, (x i).rank = B.size i)
    {h : Langlands.GeneralLinear N ℝ → ℂ}
    (hh : h ∈ kFiniteFunctions (realStandardModule N (realTwistedList x s)) (unitaryCompact ℝ N))
    (i : Fin B.length) :
    blockRestriction s i h ∈
      kFiniteFunctions (realStandardModule (B.size i) [x i]) (unitaryCompact ℝ (B.size i)) :=
  ⟨blockRestriction_mem_realStandardModule x s hx hh.1 i,
    (mem_kFiniteVectors_iff _ _ _).mpr
      (finiteDimensional_blockRestriction_translates s i ((mem_kFiniteVectors_iff _ _ _).mp hh.2))⟩

theorem transfer_mem_realStandardModule (x : Fin B.length → RealBlock)
    (s : Fin B.length → ℂ) (hx : ∀ i, (x i).rank = B.size i)
    (D : TransferData ℝ B s fun i =>
      kFiniteFunctions (realStandardModule (B.size i) [x i]) (unitaryCompact ℝ (B.size i)))
    (κ : CompactFactor ℝ N) {h : Langlands.GeneralLinear N ℝ → ℂ} (hh : h ∈ D.S) :
    D.transfer κ h ∈ realStandardModule N (realTwistedList x s) := by
  refine ⟨D.transfer_mem_principalSeries κ (χb := fun j => realPositionCharacter [x j])
    (realPositionCharacter_twistedList x s hx) (fun i v hv => hv.1.1) hh,
    fun p d hd k hk g => ?_⟩
  have hp : p < N := by
    have := realInducedBlockAt_lt hd
    rw [realRank_twistedList x s hx] at this
    omega
  obtain ⟨⟨i, a⟩, hia⟩ := B.indexEquiv.surjective ⟨p, hp⟩
  have hpa : p = RealLeviChart.start B.size i + a := by
    rw [← val_indexEquiv, hia]
  subst hpa
  rw [realInducedBlockAt_twistedList x s hx i a.2] at hd
  obtain ⟨d₀, hd₀, rfl⟩ := Option.map_eq_some_iff.mp hd
  obtain ⟨ha0, hxi⟩ := realInducedBlockAt_singleton hd₀
  have hsize : B.size i = 2 := by rw [← hx i, hxi]; rfl
  have ha : (a : ℕ) + 1 < B.size i := by omega
  refine D.blockFourierCoefficient_transfer_eq_zero κ
    (V' := fun i => realStandardModule (B.size i) [x i]) (fun i v hv => hv.1)
    (fun i t v hv => rightTranslation_mem_realStandardModule_of_mem hv t) ha
    (fun v hv => hv.1.1.continuous) (fun v hv => ?_) hh g
  rw [ha0]
  rw [characterOfParams_weight] at hk
  exact hv.2 0 d₀ (by rw [← ha0]; exact hd₀) k hk 1

/-! ### Block isomorphisms from Langlands parameters -/

/-- The `K`-clause of a standard intertwiner into a block, as an identity of functions. -/
theorem coe_rightTranslation_of_isRealStandardIntertwiner {n : ℕ} {b : Block ℝ n}
    {ds : List RealBlock}
    {T : kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n) →ₗ[ℂ] b.KFinite}
    (hT : IsRealStandardIntertwiner n b.gkRep b.gkLie ds T)
    (v : kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n))
    {k : Langlands.GeneralLinear n ℝ} (hk : k ∈ unitaryCompact ℝ n)
    (hv : (fun t => (v : Langlands.GeneralLinear n ℝ → ℂ) (t * k)) ∈
      kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n)) :
    ((T ⟨_, hv⟩ : b.KFinite) : Langlands.GeneralLinear n ℝ → ℂ) =
      fun t => (T v : Langlands.GeneralLinear n ℝ → ℂ) (t * k) := by
  obtain ⟨hf, he⟩ := hT.1 ⟨k, hk⟩ v
  have e : (⟨_, hv⟩ : kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n)) =
      ⟨_, hf⟩ := rfl
  rw [e, he]
  funext t
  show (T v : Langlands.GeneralLinear n ℝ → ℂ) (t * Unitary.toUnits _) = _
  exact congrArg (fun g => (T v : Langlands.GeneralLinear n ℝ → ℂ) (t * g)) (Units.ext rfl)

/-- The Lie clause of a standard intertwiner into a block, as an identity of functions. -/
theorem coe_rightDerivative_of_isRealStandardIntertwiner {n : ℕ} {b : Block ℝ n}
    {ds : List RealBlock}
    {T : kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n) →ₗ[ℂ] b.KFinite}
    (hT : IsRealStandardIntertwiner n b.gkRep b.gkLie ds T)
    (v : kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n))
    (Y : Matrix (Fin n) (Fin n) ℝ)
    (hv : rightDerivative (matrixModel ℝ n) Y (v : Langlands.GeneralLinear n ℝ → ℂ) ∈
      kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n)) :
    ((T ⟨_, hv⟩ : b.KFinite) : Langlands.GeneralLinear n ℝ → ℂ) =
      rightDerivative (matrixModel ℝ n) Y (T v : Langlands.GeneralLinear n ℝ → ℂ) := by
  obtain ⟨hf, he⟩ := hT.2 Y v
  have e : (⟨_, hv⟩ : kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n)) =
      ⟨_, hf⟩ := rfl
  rw [e, he, Block.gkLie, kFiniteLie_one_tmul_apply_coe]

/-- **Block isomorphism.** An irreducible block with Langlands parameter `[x]` is isomorphic to
the standard module of `[x]`, by its parameter map. -/
theorem exists_blockEquiv {n : ℕ} (b : Block ℝ n) (x : RealBlock)
    (hb : b.IsIrreducibleAdmissible) (hx : IsRealLanglandsParameter b [x]) :
    ∃ E : kFiniteFunctions (realStandardModule n [x]) (unitaryCompact ℝ n) ≃ₗ[ℂ] b.KFinite,
      IsRealStandardIntertwiner n b.gkRep b.gkLie [x] E.toLinearMap := by
  obtain ⟨hr, -, -, T, hT0, hT⟩ := hx
  have hirr := realTemperedStandardIrreducible n [x] hr (by simp)
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot]
    rcases hirr.2 _ hT.isGKSubmodule_ker.1 hT.isGKSubmodule_ker.2 with h | h
    · exact h
    · exact absurd (LinearMap.ker_eq_top.mp h) hT0
  exact ⟨LinearEquiv.ofBijective T ⟨hinj, hT.surjective hb.1 hT0⟩, hT⟩

/-! ### Block induction as a standard module -/

/-- **Block induction of real blocks as a standard module.** For irreducible blocks `δ_i` with
Langlands parameters `[x_i]`, `I(δ, s)_K` is `(𝔤, K)`-isomorphic to the `O(N)`-finite functions
of the standard module of the list of the `x_i ⊗ |det|^{s_i}`. -/
theorem exists_realInducedEquiv (δ : Blocks ℝ B) (s : Fin B.length → ℂ)
    (x : Fin B.length → RealBlock) (hδ : ∀ i, (δ i).IsIrreducibleAdmissible)
    (hx : ∀ i, IsRealLanglandsParameter (δ i) [x i]) (ds : List RealBlock)
    (hds : ds = realTwistedList x s) :
    ∃ e : kFiniteFunctions (realStandardModule N ds) (unitaryCompact ℝ N) ≃ₗ[ℂ]
        inducedKFinite δ s,
      e.toLinearMap ∈ HarishChandraPair.coefficientIntertwiners (realStandardRep N ds)
        (realStandardLie N ds) (inducedRep δ s) (inducedLie δ s) := by
  subst hds
  have hrank : ∀ i, (x i).rank = B.size i := fun i => by
    rw [← Langlands.Archimedean.RealCartanBlockLayout.realRank_singleton]
    exact (hx i).1
  choose E hE using fun i => exists_blockEquiv (δ i) (x i) (hδ i) (hx i)
  exact exists_inducedEquiv (realCompactFactor N) δ s
    (χ := realPositionCharacter (realTwistedList x s))
    (χb := fun j => realPositionCharacter [x j])
    (realPositionCharacter_twistedList x s hrank)
    (fun j a => RealLeviSlices.realPositionCharacter_one _ _)
    (realStandardModule N (realTwistedList x s))
    (fun f hf => contMDiff_of_mem_realStandardModule hf)
    (fun k _ f hf => rightTranslation_mem_realStandardModule_of_mem hf k)
    (fun X f hf => rightDerivative_mem_realStandardModule_of_mem hf X)
    (fun h hh => hh.1)
    (fun i => kFiniteFunctions (realStandardModule (B.size i) [x i])
      (unitaryCompact ℝ (B.size i)))
    (fun i v hv => hv.1.1)
    (fun i v hv k hk => rightTranslation_mem_kFiniteFunctions_realStandardModule _ _ hv hk)
    (fun i v hv Y => rightDerivative_mem_kFiniteFunctions_realStandardModule _ _ hv Y)
    (fun i h hh => blockRestriction_mem_kFiniteFunctions x s hrank hh i)
    E
    (fun i v k hk => coe_rightTranslation_of_isRealStandardIntertwiner (hE i) v hk _)
    (fun i v Y => coe_rightDerivative_of_isRealStandardIntertwiner (hE i) v Y _)
    (fun D h hh => transfer_mem_realStandardModule x s hrank D (realCompactFactor N) hh)

/-! ### Intertwiners to the reversed block induction -/

theorem isRealStandardIntertwiner_of_mem {n : ℕ} {ds es : List RealBlock}
    {T : kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n) →ₗ[ℂ]
      kFiniteFunctions (realStandardModule n es) (unitaryCompact ℝ n)}
    (hT : T ∈ HarishChandraPair.coefficientIntertwiners (realStandardRep n ds)
      (realStandardLie n ds) (realStandardRep n es) (realStandardLie n es)) :
    IsRealStandardIntertwiner n (realStandardRep n es) (realStandardLie n es) ds T := by
  obtain ⟨hK, hL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp hT
  exact InductionStages.isRealStandardIntertwiner_iff.mpr
    ⟨fun k f => hK (InductionStages.toUnitary n k) f, fun X f => hL (1 ⊗ₜ X) f⟩

theorem ofFn_revPerm {α : Type*} {c : ℕ} (f : Fin c → α) :
    (List.ofFn fun i => f (Fin.revPerm⁻¹ i)) = (List.ofFn f).reverse := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  rw [List.getElem_ofFn, List.getElem_reverse, List.getElem_ofFn]
  congr 1
  ext
  simp only [Equiv.Perm.inv_def, Fin.revPerm_symm, Fin.revPerm_apply]
  simp only [List.length_ofFn] at h₁ h₂ ⊢
  simp only [Fin.val_rev]
  omega

theorem realTwistedList_revPerm {c : ℕ} (x : Fin c → RealBlock) (s : Fin c → ℂ) :
    realTwistedList (fun i => x (Fin.revPerm⁻¹ i)) (fun i => s (Fin.revPerm⁻¹ i)) =
      (realTwistedList x s).reverse :=
  ofFn_revPerm fun i => RealComplexTwist.realBlockComplexTwist (s i) (x i)

theorem isRealLanglandsOrdered_twistedList {c : ℕ} (x : Fin c → RealBlock) (s : Fin c → ℂ)
    (hx : ∀ i, realBlockExponent (x i) = 0) (hs : Antitone fun i => (s i).re) :
    IsRealLanglandsOrdered (realTwistedList x s) := by
  rw [IsRealLanglandsOrdered, realTwistedList, List.pairwise_ofFn]
  intro i j hij
  rw [realBlockExponent_complexTwist, realBlockExponent_complexTwist, hx, hx, zero_add, zero_add]
  exact hs hij.le

end LeviTensor

open LeviTensor in
/-- **Intertwiners to the reversed block induction for `GL_N(ℝ)`.** -/
theorem realReverseInducedKernel : ReverseInducedKernelFor ℝ realParameterSystem := by
  intro N B δ hδ s hs T W hW hWne
  have h' : ∀ i, ∃ x : RealBlock, IsRealLanglandsParameter (δ i) [x] ∧
      realBlockExponent x = 0 := fun i => by
    obtain ⟨t, x, hpar, hdisc, -⟩ := (hδ i).2
    exact ⟨x, hpar, hdisc.1⟩
  choose x hxpar hxexp using h'
  have hrank : ∀ i, (x i).rank = B.size i := fun i => by
    rw [← Langlands.Archimedean.RealCartanBlockLayout.realRank_singleton]
    exact (hxpar i).1
  obtain ⟨e₁, he₁⟩ := exists_realInducedEquiv δ s x (fun i => (hδ i).1) hxpar _ rfl
  obtain ⟨e₂, he₂⟩ := exists_realInducedEquiv (B := permutedShape B Fin.revPerm)
    (permutedBlocks Fin.revPerm δ) (permutedParameter Fin.revPerm s)
    (fun i => x (Fin.revPerm⁻¹ i)) (fun i => (hδ (Fin.revPerm⁻¹ i)).1)
    (fun i => hxpar (Fin.revPerm⁻¹ i)) _ (realTwistedList_revPerm x s).symm
  exact le_ker_of_linearEquiv e₁ e₂ he₁ he₂
    (fun T' hT' W' hW' hW'ne => realReverseIntertwinerKernelReduction realLeviChartIntegrable
      realLeviParabolicIntegration realTemperedStandardIrreducible N (realTwistedList x s) T' W'
      (realRank_twistedList x s hrank) (isRealLanglandsOrdered_twistedList x s hxexp hs)
      (isRealStandardIntertwiner_of_mem hT') hW' hW'ne)
    T.1 T.2 W hW hWne

end Langlands.NormalizedIntertwining.Archimedean
