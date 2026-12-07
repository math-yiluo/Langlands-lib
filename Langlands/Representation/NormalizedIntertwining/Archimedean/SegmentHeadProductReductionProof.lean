import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentHeadProductReduction

/-!
# Proof of the reduction of the archimedean Proposition I.9

See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

section Abstract

variable {K : Type*} [Group K] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {U V Y Z : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
  {ρU : Representation ℂ K U} {πU : L →ₗ⁅ℂ⁆ Module.End ℂ U}
  {ρV : Representation ℂ K V} {πV : L →ₗ⁅ℂ⁆ Module.End ℂ V}
  {ρY : Representation ℂ K Y} {πY : L →ₗ⁅ℂ⁆ Module.End ℂ Y}

/-- A map `a : U → Z` whose values lie in the image of an injective map `e : V → Z` factors
through `e` by a map `p : U → V`; if `e` and `a` intertwine the actions in the sense that
`e v = a u` implies `e (k v) = a (k u)` and `e (X v) = a (X u)`, then `p` is a map of
`(𝔤, K)`-modules. -/
theorem exists_coefficientIntertwiner_lift (e : V →ₗ[ℂ] Z) (he : Function.Injective e)
    (a : U →ₗ[ℂ] Z) (hrange : ∀ u, ∃ v, e v = a u)
    (hK : ∀ (k : K) u v, e v = a u → e (ρV k v) = a (ρU k u))
    (hL : ∀ (X : L) u v, e v = a u → e (πV X v) = a (πU X u)) :
    ∃ p : HarishChandraPair.coefficientIntertwiners ρU πU ρV πV, ∀ u, e (p.1 u) = a u := by
  choose p hp using hrange
  let p' : U →ₗ[ℂ] V :=
    { toFun := p
      map_add' := fun u₁ u₂ => he (by rw [map_add, hp, hp, hp, map_add])
      map_smul' := fun c u => he (by rw [map_smul, hp, hp, RingHom.id_apply, map_smul]) }
  refine ⟨⟨p', HarishChandraPair.mem_coefficientIntertwiners.mpr ⟨fun k u => ?_, fun X u => ?_⟩⟩,
    hp⟩
  · exact he ((hp _).trans (hK k u (p u) (hp u)).symm)
  · exact he ((hp _).trans (hL X u (p u) (hp u)).symm)

/-- Let `p : U → V` be a surjective map of `(𝔤, K)`-modules onto a nonzero module `V`, and
`ι : V → Y` an injective map of `(𝔤, K)`-modules such that `ι ∘ p` vanishes on every proper
`(𝔤, K)`-submodule of `U`. Then `V` is irreducible. -/
theorem isIrreducibleGKModule_of_surjective_of_injective [Nontrivial V]
    (p : HarishChandraPair.coefficientIntertwiners ρU πU ρV πV) (hp : Function.Surjective p.1)
    (ι : HarishChandraPair.coefficientIntertwiners ρV πV ρY πY) (hι : Function.Injective ι.1)
    (hker : ∀ W : Submodule ℂ U, IsGKSubmodule ρU πU W → W ≠ ⊤ → ∀ u ∈ W, ι.1 (p.1 u) = 0) :
    IsIrreducibleGKModule ρV πV := by
  obtain ⟨hpK, hpL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp p.2
  refine ⟨inferInstance, fun W hWK hWL => ?_⟩
  by_cases hW : W = ⊤
  · exact Or.inr hW
  left
  have hW' : IsGKSubmodule ρU πU (W.comap p.1) :=
    ⟨fun k u hu => by
      simp only [Submodule.mem_comap] at hu ⊢
      rw [hpK]
      exact hWK k _ hu,
     fun X u hu => by
      simp only [Submodule.mem_comap] at hu ⊢
      rw [hpL]
      exact hWL X _ hu⟩
  have hne : W.comap p.1 ≠ ⊤ := by
    intro h
    apply hW
    rw [eq_top_iff]
    intro v _
    obtain ⟨u, rfl⟩ := hp v
    have hu : u ∈ W.comap p.1 := h ▸ Submodule.mem_top
    exact hu
  rw [eq_bot_iff]
  intro v hv
  obtain ⟨u, rfl⟩ := hp v
  have h0 := hker _ hW' hne u hv
  rw [Submodule.mem_bot]
  exact hι (h0.trans (map_zero ι.1).symm)

end Abstract

section Transfer

variable {F : Type} [RCLike F] {N : ℕ} {B₁ B₂ : BlockShape N} {π₁ : Blocks F B₁}
  {π₂ : Blocks F B₂} {s₁ : Fin B₁.length → ℂ} {s₂ : Fin B₂.length → ℂ}

/-- The action of `K` on two block inductions agrees on equal underlying functions: both act
by right translation. -/
theorem inducedRep_coe_eq (k : Matrix.unitaryGroup (Fin N) F) {f₁ : inducedKFinite π₁ s₁}
    {f₂ : inducedKFinite π₂ s₂} (h : (f₁ : Langlands.GeneralLinear N F → ℂ) = f₂) :
    ((inducedRep π₁ s₁ k f₁ : inducedKFinite π₁ s₁) : Langlands.GeneralLinear N F → ℂ) =
      (inducedRep π₂ s₂ k f₂ : inducedKFinite π₂ s₂) := by
  simp only [inducedRep, kFiniteRep_apply_coe, h]

/-- The action of `ℂ ⊗_ℝ 𝔤𝔩_N(F)` on two block inductions agrees on equal underlying
functions: both act through right derivatives. -/
theorem inducedLie_coe_eq (X : ℂ ⊗[ℝ] Matrix (Fin N) (Fin N) F) {f₁ : inducedKFinite π₁ s₁}
    {f₂ : inducedKFinite π₂ s₂} (h : (f₁ : Langlands.GeneralLinear N F → ℂ) = f₂) :
    ((inducedLie π₁ s₁ X f₁ : inducedKFinite π₁ s₁) : Langlands.GeneralLinear N F → ℂ) =
      (inducedLie π₂ s₂ X f₂ : inducedKFinite π₂ s₂) := by
  induction X using TensorProduct.inductionOn with
  | tmul z X =>
    simp only [inducedLie, kFiniteLie_tmul, LinearMap.smul_apply, Submodule.coe_smul,
      kFiniteDerivative_apply_coe, h]
  | add X Y hX hY =>
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hX, hY]

/-- Equal parameters give the identity map between the two block inductions. -/
theorem exists_inducedMap_injective_of_eq {π : Blocks F B₁} {s s' : Fin B₁.length → ℂ}
    (h : s = s') : ∃ T : InducedMap π s π s', Function.Injective T.1 := by
  subst h
  exact ⟨HarishChandraPair.coefficientIntertwinersId _ _, Function.injective_id⟩

end Transfer

/-- Irreducibility of a block induction at `0` depends on the block shape only through its
blocks: the total rank `N` enters only through the proof that the block sizes add up to it. -/
theorem isIrreducibleGKModule_inducedRep_congr {F : Type} [RCLike F] {N₁ N₂ : ℕ}
    (h : N₁ = N₂) (r : ℕ) (size : Fin r → ℕ) (pos : ∀ i, 0 < size i)
    (h₁ : ∑ i, size i = N₁) (h₂ : ∑ i, size i = N₂) (J : ∀ i : Fin r, Block F (size i))
    (hJ : IsIrreducibleGKModule (inducedRep (B := ⟨r, size, pos, h₁⟩) J 0)
      (inducedLie (B := ⟨r, size, pos, h₁⟩) J 0)) :
    IsIrreducibleGKModule (inducedRep (B := ⟨r, size, pos, h₂⟩) J 0)
      (inducedLie (B := ⟨r, size, pos, h₂⟩) J 0) := by
  subst h
  exact hJ

/-- For blocks `J_i` realizing `J(π_i, x_i, x_i + k_i)` with irreducible admissible discrete
series `π_i` and `|μ_i - μ_j| < 1` for `i < j` (`μ_i = x_i + k_i / 2`), the induction
`I(J, 0)` of `J_1 ⊗ ⋯ ⊗ J_m` is irreducible, given the diagram of Lemma I.8 (ii), the
vanishing of maps to the reversed induction on proper submodules, and the dual form of
Lemma I.8. -/
theorem segmentBlock_isIrreducibleGKModule {F : Type} [RCLike F] [MeasurableSpace F]
    {S : ParameterSystem F} (hD : DiscreteSeriesSegmentDiagramFor F S)
    (hK : ReverseInducedKernelFor F S) (hE : DiscreteSeriesSegmentReverseEmbeddingFor F S)
    {m : ℕ} (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1))
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (π i) t)
    (x : Fin m → ℝ) (J : Blocks F (segmentBlockShape n k))
    (hJ : ∀ i, IsSegmentQuotient (J i) (π i) (k i) (n i).succ_pos rfl (x i))
    (hx : ∀ i j : Fin m, i < j → |x i + (k i : ℝ) / 2 - (x j + (k j : ℝ) / 2)| < 1) :
    IsIrreducibleGKModule (inducedRep (B := segmentBlockShape n k) J 0)
      (inducedLie (B := segmentBlockShape n k) J 0) := by
  classical
  -- a permutation `w'` listing the exponents `λ(0)` in decreasing order
  obtain ⟨w', hw'⟩ : ∃ w' : Equiv.Perm (Fin (∑ i, (k i + 1))), Antitone fun j =>
      (permutedParameter (B := segmentShape n k) w'⁻¹
        (segmentParameter k fun i => ((x i + (k i : ℝ) / 2 : ℝ) : ℂ)) j).re := by
    refine ⟨Tuple.sort fun j =>
      -(segmentParameter k (fun i => ((x i + (k i : ℝ) / 2 : ℝ) : ℂ)) j).re, ?_⟩
    intro a b hab
    have := Tuple.monotone_sort (fun j =>
      -(segmentParameter k (fun i => ((x i + (k i : ℝ) / 2 : ℝ) : ℂ)) j).re) hab
    exact neg_le_neg_iff.mp this
  -- the parameter `λ'(0)` of the diagram, written with `0 + μ_i`
  have hanti : Antitone fun j => (permutedParameter (B := segmentShape n k) w'⁻¹
      (segmentParameter k fun i => (0 : Fin m → ℂ) i + ((x i + (k i : ℝ) / 2 : ℝ) : ℂ))
        j).re := by
    simpa only [Pi.zero_apply, zero_add] using hw'
  -- the diagram of Lemma I.8 (ii) at `s = 0` with `σ = 1`
  have hD' := hD 1 m n k π hπ x J hJ 1 w' 0
  obtain ⟨E, -, hEinj, -, -, -, -, hH₃, -, -, hHN, hval⟩ := hD'
    (by
      intro j₁ j₂ h
      have := hanti h.le
      simp only [Complex.sub_re]
      linarith)
    (by
      intro i c₁ c₂ h
      simp only [Equiv.Perm.coe_one, id, Fin.lt_def, segmentPosition,
        finSigmaFinEquiv_apply]
      have : (c₁ : ℕ) < c₂ := h
      omega)
    (by
      intro i j h
      have := (abs_lt.mp (hx i j h)).1
      simp only [Pi.zero_apply, zero_add, Complex.sub_re, Complex.ofReal_re]
      linarith)
  obtain ⟨P₃, hP₃, hreg₃⟩ := hH₃
  obtain ⟨PN, hPN, hregN⟩ := hHN
  obtain ⟨hsurj, hsurj', hne⟩ :=
    hval (P₃.value 0) (PN.value 0) ⟨P₃, hP₃, hreg₃, rfl⟩ ⟨PN, hPN, hregN, rfl⟩
  -- `I(J, 0)` is nonzero, since `N_σ(0) ≠ 0`
  have : Nontrivial (inducedKFinite (B := segmentBlockShape n k) J 0) := by
    by_contra hcon
    rw [not_nontrivial_iff_subsingleton] at hcon
    have h0 : ∀ f, (PN.value 0).1 f = 0 := fun f => by
      rw [@Subsingleton.elim _ hcon f 0]
      exact LinearMap.map_zero _
    exact hne (Subtype.ext (LinearMap.ext h0))
  -- the surjection `p : I(π', λ'(0)) → I(J, 0)` with `E(0) ∘ p = A₃`
  have hinj : Function.Injective ((inducedKFinite _ _).subtype ∘ₗ (E 0).1) := by
    rw [LinearMap.coe_comp]
    exact (Submodule.injective_subtype _).comp (hEinj 0)
  obtain ⟨p, hp⟩ := exists_coefficientIntertwiner_lift
    (ρU := inducedRep _ _) (πU := inducedLie _ _) (ρV := inducedRep _ _) (πV := inducedLie _ _)
    ((inducedKFinite _ _).subtype ∘ₗ (E 0).1) hinj
    ((inducedKFinite _ _).subtype ∘ₗ (P₃.value 0).1) hsurj
    (fun g u v h => by
      simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h ⊢
      rw [(HarishChandraPair.mem_coefficientIntertwiners.mp (E 0).2).1,
        (HarishChandraPair.mem_coefficientIntertwiners.mp (P₃.value 0).2).1]
      exact inducedRep_coe_eq g h)
    (fun X u v h => by
      simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h ⊢
      rw [(HarishChandraPair.mem_coefficientIntertwiners.mp (E 0).2).2,
        (HarishChandraPair.mem_coefficientIntertwiners.mp (P₃.value 0).2).2]
      exact inducedLie_coe_eq X h)
  have hpsurj : Function.Surjective p.1 := by
    intro v
    obtain ⟨u, hu⟩ := hsurj' v
    exact ⟨u, hinj ((hp u).trans hu.symm)⟩
  -- the embedding `I(J, 0) → I(w₀π', w₀λ'(0))` of the dual form of Lemma I.8
  obtain ⟨ι, hι⟩ := hE m n k π hπ x J hJ (fun i j h => (abs_lt.mp (hx i j h)).2) w' hw'
  obtain ⟨c, hc⟩ := exists_inducedMap_injective_of_eq
    (π := permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) Fin.revPerm
      (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks k π)))
    (s := permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) Fin.revPerm
      (permutedParameter (B := segmentShape n k) w'⁻¹
        (segmentParameter k fun i => ((x i + (k i : ℝ) / 2 : ℝ) : ℂ))))
    (s' := permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) Fin.revPerm
      (permutedParameter (B := segmentShape n k) w'⁻¹
        (segmentParameter k fun i => (0 : Fin m → ℂ) i + ((x i + (k i : ℝ) / 2 : ℝ) : ℂ))))
    (by simp only [Pi.zero_apply, zero_add])
  -- the kernel property for `I(π', λ'(0))`
  have hπ' : ∀ i, (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks k π) i
      ).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S
        (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks k π) i) t :=
    fun i => hπ _
  refine isIrreducibleGKModule_of_surjective_of_injective p hpsurj
    (HarishChandraPair.coefficientIntertwinersComp ι c) (hc.comp hι) ?_
  intro W hW hWne u hu
  exact LinearMap.mem_ker.mp (hK _ _ _ hπ' _ hanti
    (HarishChandraPair.coefficientIntertwinersComp p
      (HarishChandraPair.coefficientIntertwinersComp ι c)) W hW hWne hu)

/-- MW §I.9, Proposition, for the triples of §I.11, for the archimedean data `S` of `F`,
from Lemma I.8 (ii) for discrete series, the kernel property of maps to the reversed induction
and the dual form of Lemma I.8. -/
theorem segmentHeadProductIrreducibleFor_of_inputs {F : Type} [RCLike F] [MeasurableSpace F]
    {S : ParameterSystem F} (hD : DiscreteSeriesSegmentDiagramFor F S)
    (hK : ReverseInducedKernelFor F S) (hE : DiscreteSeriesSegmentReverseEmbeddingFor F S) :
    SegmentHeadProductIrreducibleFor F S := by
  intro n C δ v hδ hv a k J hJ
  obtain ⟨r, size, pos, hsum⟩ := C
  subst hsum
  obtain ⟨n', rfl⟩ : ∃ n' : Fin r → ℕ, size = fun i => n' i + 1 :=
    ⟨fun i => size i - 1, funext fun i => (Nat.sub_add_cancel (pos i)).symm⟩
  refine isIrreducibleGKModule_inducedRep_congr (Finset.mul_sum _ _ _).symm r
    (fun i => (k + 1) * (n' i + 1)) (fun i => Nat.mul_pos k.succ_pos (pos i)) rfl _ J ?_
  refine segmentBlock_isIrreducibleGKModule hD hK hE n' (fun _ => k) δ hδ (fun i => v i + a) J
    hJ (fun i j _ => ?_)
  have hi := abs_lt.mp (hv i)
  have hj := abs_lt.mp (hv j)
  show |v i + a + (k : ℝ) / 2 - (v j + a + (k : ℝ) / 2)| < 1
  rw [abs_lt]
  constructor <;> linarith [hi.1, hi.2, hj.1, hj.2]

/-- MW §I.9, Proposition, for the triples of §I.11, for `GL_N(ℝ)` and `GL_N(ℂ)`, follows from
Lemma I.8 (ii) for discrete series, the kernel property of maps to the reversed induction and
the dual form of Lemma I.8. -/
theorem segmentHeadProductIrreducibleReductionStatement :
    SegmentHeadProductIrreducibleReductionStatement :=
  fun hD hK hE => ⟨segmentHeadProductIrreducibleFor_of_inputs hD.1 hK.1 hE.1,
    segmentHeadProductIrreducibleFor_of_inputs hD.2 hK.2 hE.2⟩

end Langlands.NormalizedIntertwining.Archimedean
