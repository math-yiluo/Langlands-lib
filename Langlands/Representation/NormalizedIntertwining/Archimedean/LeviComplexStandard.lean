import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviRealStandard
import Langlands.Representation.Archimedean.ComplexReverseIntertwinerTied
import Langlands.Representation.Archimedean.ComplexTemperedStandardIrreducibleProof
import Langlands.Representation.Archimedean.ComplexPermutationSwap
import Langlands.Representation.Archimedean.ComplexSwapJacquetDecay
import Langlands.Representation.Archimedean.ComplexStandardSurjectionInjectiveReduction

/-!
# Block induction of complex discrete series as a standard module

For `GL_N(ℂ)`, blocks `δ_i` of `GL_1(ℂ)` with Langlands parameters `[x_i]` and complex
parameters `s_i`, the block induction `I(δ, s)_K` is `(𝔤, K)`-isomorphic to the `U(N)`-finite
functions of the complex standard module of the characters `x_i ⊗ |·|_ℂ^{s_i}`. With the
Library's kernel property of intertwiners to reversed standard modules this proves
`ReverseInducedKernelFor` for `GL_N(ℂ)`. See the paired Markdown.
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

/-! ### Lists of twisted characters -/

/-- The list of the characters `x_i` twisted by `|·|_ℂ^{s_i} = ‖·‖^{2 s_i}`. -/
def complexTwistedList {c : ℕ} (x : Fin c → ComplexCharacterData) (s : Fin c → ℂ) :
    List ComplexCharacterData :=
  List.ofFn fun i => characterOfParams (x i).weight ((x i).exponent + s i)

theorem character_complexTwist (d : ComplexCharacterData) (c : ℂ) (z : ℂˣ) :
    ((characterOfParams d.weight (d.exponent + c)).character z : ℂ) =
      (d.character z : ℂ) * ((‖(z : ℂ)‖ ^ Module.finrank ℝ ℂ : ℝ) : ℂ) ^ c := by
  have hz : ((‖(z : ℂ)‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero)
  rw [(characterOfParams _ _).character_eq, d.character_eq, characterOfParams_weight,
    characterOfParams_exponent, Complex.finrank_real_complex, pow_two, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _),
    show 2 * (d.exponent + c) = 2 * d.exponent + (c + c) by ring,
    Complex.cpow_add _ _ hz, Complex.cpow_add _ _ hz, mul_assoc]

variable {N : ℕ} {B : BlockShape N}

theorem start_of_size_one (h : ∀ j, B.size j = 1) (i : Fin B.length) :
    RealLeviChart.start B.size i = i := by
  rw [RealLeviChart.start, Finset.sum_congr rfl (g := fun _ => 1) (fun k hk => by
    have hk' : k < B.length := lt_trans (Finset.mem_range.mp hk) i.2
    simp only [hk', ↓reduceDIte, h])]
  simp

theorem length_of_size_one (h : ∀ j, B.size j = 1) : B.length = N := by
  simpa [h] using B.sum_eq

theorem length_complexTwistedList (x : Fin B.length → ComplexCharacterData)
    (s : Fin B.length → ℂ) (h : ∀ j, B.size j = 1) :
    (complexTwistedList x s).length = N := by
  rw [complexTwistedList, List.length_ofFn, length_of_size_one h]

theorem complexPositionCharacter_twistedList (x : Fin B.length → ComplexCharacterData)
    (s : Fin B.length → ℂ) (h : ∀ j, B.size j = 1) (i : Fin B.length) (a : Fin (B.size i))
    (z : ℂˣ) :
    complexPositionCharacter (complexTwistedList x s) (B.indexEquiv ⟨i, a⟩) z =
      complexPositionCharacter [x i] a z * ((‖(z : ℂ)‖ ^ Module.finrank ℝ ℂ : ℝ) : ℂ) ^ s i := by
  have ha : (a : ℕ) = 0 := by
    have := a.2
    have h' := h i
    omega
  have hp : (B.indexEquiv ⟨i, a⟩ : ℕ) = i := by
    rw [val_indexEquiv, start_of_size_one h, ha, add_zero]
  rw [hp, ha, ComplexPermutation.complexPositionCharacter_eq_get _ _
    (by rw [complexTwistedList, List.length_ofFn]; exact i.2)]
  simp only [complexTwistedList, List.get_eq_getElem, List.getElem_ofFn, Fin.eta]
  rw [character_complexTwist]
  rfl

theorem complexTwistedList_revPerm {c : ℕ} (x : Fin c → ComplexCharacterData)
    (s : Fin c → ℂ) :
    complexTwistedList (fun i => x (Fin.revPerm⁻¹ i)) (fun i => s (Fin.revPerm⁻¹ i)) =
      (complexTwistedList x s).reverse :=
  ofFn_revPerm fun i => characterOfParams (x i).weight ((x i).exponent + s i)

theorem isComplexLanglandsOrdered_twistedList {c : ℕ} (x : Fin c → ComplexCharacterData)
    (s : Fin c → ℂ) (hx : ∀ i, (x i).exponent.re = 0) (hs : Antitone fun i => (s i).re) :
    IsComplexLanglandsOrdered (complexTwistedList x s) := by
  rw [IsComplexLanglandsOrdered, complexTwistedList, List.pairwise_ofFn]
  intro i j hij
  rw [characterOfParams_exponent, characterOfParams_exponent, Complex.add_re, Complex.add_re,
    hx, hx, zero_add, zero_add]
  exact hs hij.le

/-! ### Block isomorphisms from Langlands parameters -/

/-- The `K`-clause of a standard intertwiner into a block, as an identity of functions. -/
theorem coe_rightTranslation_of_isComplexStandardIntertwining {n : ℕ} {b : Block ℂ n}
    {ds : List ComplexCharacterData}
    {T : kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n) →ₗ[ℂ] b.KFinite}
    (hT : IsComplexStandardIntertwining n b.gkRep b.gkLie ds T)
    (v : kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n))
    {k : Langlands.GeneralLinear n ℂ} (hk : k ∈ unitaryCompact ℂ n)
    (hv : (fun t => (v : Langlands.GeneralLinear n ℂ → ℂ) (t * k)) ∈
      kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n)) :
    ((T ⟨_, hv⟩ : b.KFinite) : Langlands.GeneralLinear n ℂ → ℂ) =
      fun t => (T v : Langlands.GeneralLinear n ℂ → ℂ) (t * k) := by
  obtain ⟨hf, he⟩ := hT.1 ⟨k, hk⟩ v
  have e : (⟨_, hv⟩ : kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n)) =
      ⟨_, hf⟩ := rfl
  rw [e, he]
  funext t
  show (T v : Langlands.GeneralLinear n ℂ → ℂ) (t * Unitary.toUnits _) = _
  exact congrArg (fun g => (T v : Langlands.GeneralLinear n ℂ → ℂ) (t * g)) (Units.ext rfl)

/-- The Lie clause of a standard intertwiner into a block, as an identity of functions. -/
theorem coe_rightDerivative_of_isComplexStandardIntertwining {n : ℕ} {b : Block ℂ n}
    {ds : List ComplexCharacterData}
    {T : kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n) →ₗ[ℂ] b.KFinite}
    (hT : IsComplexStandardIntertwining n b.gkRep b.gkLie ds T)
    (v : kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n))
    (Y : Matrix (Fin n) (Fin n) ℂ)
    (hv : rightDerivative (matrixModel ℂ n) Y (v : Langlands.GeneralLinear n ℂ → ℂ) ∈
      kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n)) :
    ((T ⟨_, hv⟩ : b.KFinite) : Langlands.GeneralLinear n ℂ → ℂ) =
      rightDerivative (matrixModel ℂ n) Y (T v : Langlands.GeneralLinear n ℂ → ℂ) := by
  obtain ⟨hf, he⟩ := hT.2 Y v
  have e : (⟨_, hv⟩ : kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n)) =
      ⟨_, hf⟩ := rfl
  rw [e, he, Block.gkLie, kFiniteLie_one_tmul_apply_coe]

/-- **Block isomorphism.** An irreducible block of `GL_n(ℂ)` with Langlands parameter `[x]` is
isomorphic to the standard module of `[x]`, by its parameter map. -/
theorem exists_complexBlockEquiv {n : ℕ} (b : Block ℂ n) (x : ComplexCharacterData)
    (hb : b.IsIrreducibleAdmissible) (hx : IsComplexLanglandsParameter b [x]) :
    ∃ E : kFiniteFunctions (complexStandardModule n [x]) (unitaryCompact ℂ n) ≃ₗ[ℂ] b.KFinite,
      IsComplexStandardIntertwining n b.gkRep b.gkLie [x] E.toLinearMap := by
  obtain ⟨hr, -, A, hA0, hA⟩ := hx
  have hirr := complexTemperedStandardIrreducible n [x] hr (by simp)
  have hinj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot]
    rcases hirr.2 (LinearMap.ker A)
      (fun k w hw => by rw [LinearMap.mem_ker, hA.map_rep, LinearMap.mem_ker.mp hw, map_zero])
      (fun X w hw => by rw [LinearMap.mem_ker, hA.map_lie, LinearMap.mem_ker.mp hw, map_zero])
      with h | h
    · exact h
    · exact absurd (LinearMap.ker_eq_top.mp h) hA0
  have hsurj : Function.Surjective A := by
    rw [← LinearMap.range_eq_top]
    rcases hb.1.2 (LinearMap.range A)
      (fun k w hw => by
        obtain ⟨v, rfl⟩ := hw
        exact ⟨_, hA.map_rep k v⟩)
      (fun X w hw => by
        obtain ⟨v, rfl⟩ := hw
        exact ⟨_, hA.map_lie X v⟩) with h | h
    · exact absurd (LinearMap.range_eq_bot.mp h) hA0
    · exact h
  exact ⟨LinearEquiv.ofBijective A ⟨hinj, hsurj⟩, hA⟩

/-! ### Block induction as a standard module -/

/-- **Block induction of complex blocks as a standard module.** For irreducible blocks `δ_i`
with Langlands parameters `[x_i]`, `I(δ, s)_K` is `(𝔤, K)`-isomorphic to the `U(N)`-finite
functions of the standard module of the characters `x_i ⊗ |·|_ℂ^{s_i}`. -/
theorem exists_complexInducedEquiv (δ : Blocks ℂ B) (s : Fin B.length → ℂ)
    (x : Fin B.length → ComplexCharacterData) (hδ : ∀ i, (δ i).IsIrreducibleAdmissible)
    (hx : ∀ i, IsComplexLanglandsParameter (δ i) [x i]) (ds : List ComplexCharacterData)
    (hds : ds = complexTwistedList x s) :
    ∃ e : kFiniteFunctions (complexStandardModule N ds) (unitaryCompact ℂ N) ≃ₗ[ℂ]
        inducedKFinite δ s,
      e.toLinearMap ∈ HarishChandraPair.coefficientIntertwiners (complexStandardRep N ds)
        (complexStandardLie N ds) (inducedRep δ s) (inducedLie δ s) := by
  subst hds
  have h1 : ∀ i, B.size i = 1 := fun i => by
    rw [← (hx i).1]
    rfl
  have hχ := complexPositionCharacter_twistedList x s h1
  have hχb : ∀ (j : Fin B.length) (a : Fin (B.size j)),
      complexPositionCharacter [x j] a 1 = 1 := fun j a =>
    ComplexSwapJacquet.complexPositionCharacter_one _ _
  choose E hE using fun i => exists_complexBlockEquiv (δ i) (x i) (hδ i) (hx i)
  exact exists_inducedEquiv (complexCompactFactor N) δ s
    (χ := complexPositionCharacter (complexTwistedList x s))
    (χb := fun j => complexPositionCharacter [x j]) hχ hχb
    (complexStandardModule N (complexTwistedList x s))
    (fun _ hf => hf.1)
    (fun k _ _ hf => rightTranslation_mem_principalSeries _ hf k)
    (fun X _ hf => rightDerivative_mem_principalSeries _ hf X)
    (fun h hh => hh)
    (fun i => kFiniteFunctions (complexStandardModule (B.size i) [x i])
      (unitaryCompact ℂ (B.size i)))
    (fun i v hv => hv.1)
    (fun i v hv k hk => rightTranslation_mem_kFiniteFunctions_complexStandardModule _ _ hv hk)
    (fun i v hv Y => rightDerivative_mem_kFiniteFunctions_complexStandardModule _ _ hv Y)
    (fun i h hh => ⟨blockRestriction_mem_principalSeries
        (χ := complexPositionCharacter (complexTwistedList x s))
        (χb := fun j => complexPositionCharacter [x j]) hχ hχb hh.1 i,
      (mem_kFiniteVectors_iff _ _ _).mpr
        (finiteDimensional_blockRestriction_translates s i
          ((mem_kFiniteVectors_iff _ _ _).mp hh.2))⟩)
    E
    (fun i v k hk => coe_rightTranslation_of_isComplexStandardIntertwining (hE i) v hk _)
    (fun i v Y => coe_rightDerivative_of_isComplexStandardIntertwining (hE i) v Y _)
    (fun D h hh => D.transfer_mem_principalSeries (complexCompactFactor N)
      (χb := fun j => complexPositionCharacter [x j]) hχ (fun i v hv => hv.1) hh)

/-! ### Intertwiners to the reversed block induction -/

theorem isComplexStandardIntertwining_of_mem {n : ℕ} {ds es : List ComplexCharacterData}
    {T : kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n) →ₗ[ℂ]
      kFiniteFunctions (complexStandardModule n es) (unitaryCompact ℂ n)}
    (hT : T ∈ HarishChandraPair.coefficientIntertwiners (complexStandardRep n ds)
      (complexStandardLie n ds) (complexStandardRep n es) (complexStandardLie n es)) :
    IsComplexStandardIntertwining n (complexStandardRep n es) (complexStandardLie n es) ds T := by
  obtain ⟨hK, hL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp hT
  refine ⟨fun k f => ⟨rightTranslation_mem_kFiniteFunctions_complexStandardModule n ds f.2 k.2,
    ?_⟩, fun X f => ⟨rightDerivative_mem_kFiniteFunctions_complexStandardModule n ds f.2 X, ?_⟩⟩
  · refine (congrArg T (Subtype.ext ?_)).trans (hK ⟨_, k.2⟩ f)
    rw [principalSeriesRep_apply_coe]
    exact congrArg (fun g => Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n ℂ) g
      (f : Langlands.GeneralLinear n ℂ → ℂ)) (Units.ext rfl)
  · exact (congrArg T (Subtype.ext (principalSeriesLie_one_tmul_apply_coe ℂ n _ X f).symm)).trans
      (hL (1 ⊗ₜ X) f)

end LeviTensor

open LeviTensor in
/-- **Intertwiners to the reversed block induction for `GL_N(ℂ)`.** -/
theorem complexReverseInducedKernel : ReverseInducedKernelFor ℂ complexParameterSystem := by
  intro N B δ hδ s hs T W hW hWne
  have h' : ∀ i, ∃ x : ComplexCharacterData, IsComplexLanglandsParameter (δ i) [x] ∧
      x.exponent.re = 0 := fun i => by
    obtain ⟨t, x, hpar, hdisc, -⟩ := (hδ i).2
    exact ⟨x, hpar, hdisc⟩
  choose x hxpar hxexp using h'
  have h1 : ∀ i, B.size i = 1 := fun i => by
    rw [← (hxpar i).1]
    rfl
  obtain ⟨e₁, he₁⟩ := exists_complexInducedEquiv δ s x (fun i => (hδ i).1) hxpar _ rfl
  obtain ⟨e₂, he₂⟩ := exists_complexInducedEquiv (B := permutedShape B Fin.revPerm)
    (permutedBlocks Fin.revPerm δ) (permutedParameter Fin.revPerm s)
    (fun i => x (Fin.revPerm⁻¹ i)) (fun i => (hδ (Fin.revPerm⁻¹ i)).1)
    (fun i => hxpar (Fin.revPerm⁻¹ i)) _ (complexTwistedList_revPerm x s).symm
  exact le_ker_of_linearEquiv e₁ e₂ he₁ he₂
    (fun T' hT' W' hW' hW'ne => complexReverseIntertwinerKernelReduction
      complexTemperedStandardIrreducible N (complexTwistedList x s) T' W'
      (length_complexTwistedList x s h1) (isComplexLanglandsOrdered_twistedList x s hxexp hs)
      (isComplexStandardIntertwining_of_mem hT') hW' hW'ne)
    T.1 T.2 W hW hWne

end Langlands.NormalizedIntertwining.Archimedean
