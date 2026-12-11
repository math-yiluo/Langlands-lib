import Langlands.Representation.RealReductive.InductionCompactPicture
import Langlands.Representation.RealReductive.ParabolicInducingSlice
import Langlands.Representation.RealReductive.SplitPartPositiveCharacter
import Langlands.Representation.RealReductive.CartanSubgroupPolar

/-! # Twisting normalized induction by a positive character

Let `c` be a continuous positive character of `G`, and let `ν, η ∈ 𝔞*_ℂ` with
`c(exp X) = e^{(ν - η)(X)}` for `X ∈ 𝔞`. Multiplication by `c` maps the smooth vectors of
`Ind(σ ⊗ e^ν ⊗ 1)` to those of `Ind(σ ⊗ e^η ⊗ 1)` (`twist_mem_normalizedInductionSmooth`): `c` is
trivial on `M` and `N`, and its logarithm is linear along every one-parameter subgroup, so the
product of `c` with a function smooth along the one-parameter subgroups is again smooth along
them (`IsSmoothAlong.real_smul_of_exp`). Since `c` is trivial on `K`, multiplication by `c` does
not change restrictions to `K`; the two induced representations have the same space, and the
identity of that space intertwines `π_{σ,ν}(g)` with `c(g) π_{σ,η}(g)`
(`exists_normalizedInduction_twist_equiv`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace Langlands.RealReductive

universe u v w u₁ u₂ u₃

section Smooth

variable {H : Type u₁} [Group H] [TopologicalSpace H] {ι : Type u₂} {E : Type u₃}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a family `D` of functions indexed by words, with `D [j₁, …, jₘ]` standing for the
iterated derivative `γ_{j₁} ⋯ γ_{jₘ} f`, the expansion of
`(γ_{i₁} + a_{i₁}) ⋯ (γ_{iₖ} + a_{iₖ}) f` along the word `[i₁, …, iₖ]`. -/
def twistedDerivativeFamily (a : ι → ℝ) : List ι → (List ι → H → E) → H → E
  | [], D => D []
  | j :: w, D => a j • twistedDerivativeFamily a w D +
      twistedDerivativeFamily a w (fun w' => D (j :: w'))

omit [Group H] in
theorem continuous_twistedDerivativeFamily (a : ι → ℝ) (w : List ι) :
    ∀ D : List ι → H → E, (∀ w', Continuous (D w')) →
      Continuous (twistedDerivativeFamily a w D) := by
  induction w with
  | nil => exact fun D hD => hD []
  | cons j w ih =>
    intro D hD
    exact ((ih D hD).const_smul (a j)).add (ih _ fun w' => hD (j :: w'))

omit [TopologicalSpace H] in
/-- Differentiating the expansion along `γ_i` prefixes `i` to every word of the family. -/
theorem hasDerivAt_twistedDerivativeFamily (a : ι → ℝ) {γ : ι → Multiplicative ℝ →* H}
    {D : List ι → H → E}
    (hD : ∀ (i : ι) (w : List ι) (h : H),
      HasDerivAt (fun t : ℝ => D w (h * γ i (Multiplicative.ofAdd t))) (D (i :: w) h) 0)
    (i : ι) (h : H) (w : List ι) : ∀ u : List ι,
    HasDerivAt (fun t : ℝ => twistedDerivativeFamily a w (fun w' => D (u ++ w'))
        (h * γ i (Multiplicative.ofAdd t)))
      (twistedDerivativeFamily a w (fun w' => D (i :: (u ++ w'))) h) 0 := by
  induction w with
  | nil => exact fun u => hD i (u ++ []) h
  | cons j w ih =>
    intro u
    have e1 : (fun w' => D (u ++ j :: w')) = fun w' => D ((u ++ [j]) ++ w') := by
      funext w'
      simp
    have e2 : (fun w' => D (i :: (u ++ j :: w'))) = fun w' => D (i :: ((u ++ [j]) ++ w')) := by
      funext w'
      simp
    show HasDerivAt (fun t : ℝ => a j • twistedDerivativeFamily a w (fun w' => D (u ++ w'))
        (h * γ i (Multiplicative.ofAdd t)) +
          twistedDerivativeFamily a w (fun w' => D (u ++ j :: w'))
            (h * γ i (Multiplicative.ofAdd t)))
      (a j • twistedDerivativeFamily a w (fun w' => D (i :: (u ++ w'))) h +
        twistedDerivativeFamily a w (fun w' => D (i :: (u ++ j :: w'))) h) 0
    rw [e1, e2]
    exact ((ih u).const_smul (a j)).add (ih (u ++ [j]))

/-- **Products with exponential characters stay smooth.** If `c` is continuous and
`c(h γ_i(t)) = c(h) e^{t aᵢ}` for every one-parameter subgroup `γ_i`, then `h ↦ c(h) f(h)` is
smooth along the `γ_i` whenever `f` is. -/
theorem IsSmoothAlong.real_smul_of_exp {γ : ι → Multiplicative ℝ →* H} {f : H → E}
    (hf : IsSmoothAlong γ f) {c : H → ℝ} (hc : Continuous c) (a : ι → ℝ)
    (hca : ∀ (i : ι) (h : H) (t : ℝ),
      c (h * γ i (Multiplicative.ofAdd t)) = c h * Real.exp (t * a i)) :
    IsSmoothAlong γ (fun h => c h • f h) := by
  obtain ⟨D, hD0, hDc, hDd⟩ := hf
  refine ⟨fun w h => c h • twistedDerivativeFamily a w D h, ?_, fun w => ?_, fun i w h => ?_⟩
  · funext h
    simp only [twistedDerivativeFamily, hD0]
  · exact hc.smul (continuous_twistedDerivativeFamily a w D hDc)
  · have hcd : HasDerivAt (fun t : ℝ => c (h * γ i (Multiplicative.ofAdd t))) (c h * a i) 0 := by
      rw [show (fun t : ℝ => c (h * γ i (Multiplicative.ofAdd t))) =
          fun t => c h * Real.exp (t * a i) from funext (hca i h)]
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (a i)).exp).const_mul (c h)
    have hT := hasDerivAt_twistedDerivativeFamily a hDd i h w []
    simp only [List.nil_append] at hT
    have hs := hcd.smul hT
    simp only [ofAdd_zero, map_one, mul_one] at hs
    convert hs using 1
    simp only [twistedDerivativeFamily, Pi.add_apply, Pi.smul_apply, smul_add, smul_smul]
    rw [add_comm, mul_comm]

end Smooth

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace RealReductiveGroup

/-- The logarithm of a continuous real character is linear along `t ↦ exp (t X)`. -/
theorem characterLog_exp_real_smul {χ : G →* ℝˣ} (hχ : Continuous χ) (X : R.lieAlgebra)
    (t : ℝ) : characterLog χ (R.exp (t • X)) = t * characterLog χ (R.exp X) := by
  obtain ⟨Z, hZ⟩ := R.exists_characterLog_trace χ hχ
  rw [hZ, hZ]
  change involutionTraceForm R.dagger _ (t • (X : 𝔸)) = _
  rw [map_smul, smul_eq_mul]

/-- A continuous positive character along the one-parameter subgroups `t ↦ exp (t X)`. -/
theorem character_mul_coverOneParameter_id {c : G →* ℝˣ} (hc : Continuous c)
    (hpos : ∀ g, 0 < (c g : ℝ)) (X : R.lieAlgebra) (h : G) (t : ℝ) :
    (c (h * R.coverOneParameter (MonoidHom.id G) X (Multiplicative.ofAdd t)) : ℝ) =
      (c h : ℝ) * Real.exp (t * characterLog c (R.exp X)) := by
  rw [RealReductiveGroup.coverOneParameter, ParabolicPair.oneParameterLift_id_apply, map_mul,
    Units.val_mul, ← characterLog_exp_real_smul hc, characterLog, Real.exp_log (hpos _)]

end RealReductiveGroup

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

namespace ParabolicPair

variable {P : ParabolicPair R} {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup}
  {ν η : P.ComplexDual} {c : G →* ℝˣ}

/-- **Multiplication by a positive character on smooth vectors.** If `c` is a continuous
positive character with `c(exp X) = e^{(ν - η)(X)}` for `X ∈ 𝔞`, then `x ↦ c(x) F(x)` is a smooth
vector of `Ind(σ ⊗ e^η ⊗ 1)` for every smooth vector `F` of `Ind(σ ⊗ e^ν ⊗ 1)`. -/
theorem twist_mem_normalizedInductionSmooth (hc : Continuous c) (hpos : ∀ g, 0 < (c g : ℝ))
    (hνη : ∀ X : P.splitPart,
      ((c (R.exp ⟨X, P.splitPart_le X.2⟩) : ℝ) : ℂ) = Complex.exp (ν X - η X))
    {F : G → σ.Space} (hF : F ∈ P.normalizedInductionSmooth σ ν) :
    (fun x => ((c x : ℝ) : ℂ) • F x) ∈ P.normalizedInductionSmooth σ η := by
  have hreal : (fun x => ((c x : ℝ) : ℂ) • F x) = fun x => (c x : ℝ) • F x := by
    funext x
    exact algebraMap_smul ℂ (c x : ℝ) (F x)
  refine ⟨?_, fun g m X n => ?_⟩
  · rw [hreal]
    exact hF.1.real_smul_of_exp (Units.continuous_val.comp hc)
      (fun X => characterLog c (R.exp X))
      (fun X h t => RealReductiveGroup.character_mul_coverOneParameter_id hc hpos X h t)
  · have hm : c (m : G) = 1 := P.character_eq_one_of_mem_zeroLeviSubgroup hc hpos m.2
    have hn : c (n : G) = 1 :=
      P.character_eq_one_of_mem_nilradicalSubgroup c hc (by rw [← P.coverN_id]; exact n.2)
    have hF2 := hF.2 g m X n
    change ((c (g * m * P.coverA (MonoidHom.id G) X * n) : ℝ) : ℂ) •
      F (g * m * P.coverA (MonoidHom.id G) X * n) = _
    rw [hF2, map_mul, map_mul, map_mul, hm, hn, mul_one, mul_one, P.coverA_id, Units.val_mul,
      Complex.ofReal_mul, hνη X, map_smul, smul_smul, smul_smul, mul_assoc, ← Complex.exp_add,
      show ν X - η X + -(ν X + (P.rho X : ℂ)) = -(η X + (P.rho X : ℂ)) by ring, mul_comm]

/-- **Normalized induction twisted by a positive character.** If `c` is a continuous positive
character with `c(exp X) = e^{(ν - η)(X)}` for `X ∈ 𝔞`, the identity of the common space of the
two induced representations is an isometric isomorphism `e` with
`e (π_{σ,ν}(g) x) = c(g) π_{σ,η}(g) (e x)`. -/
theorem exists_normalizedInduction_twist_equiv (hc : Continuous c) (hpos : ∀ g, 0 < (c g : ℝ))
    (hνη : ∀ X : P.splitPart,
      ((c (R.exp ⟨X, P.splitPart_le X.2⟩) : ℝ) : ℂ) = Complex.exp (ν X - η X)) :
    ∃ e : (P.normalizedInduction σ ν).Space ≃ₗᵢ[ℂ] (P.normalizedInduction σ η).Space,
      ∀ (g : G) (x : (P.normalizedInduction σ ν).Space),
        e ((P.normalizedInduction σ ν).action g x) =
          Complex.ofReal (c g : ℝ) • (P.normalizedInduction σ η).action g (e x) := by
  let e : P.normalizedInductionSpace σ ν ≃ₗᵢ[ℂ] P.normalizedInductionSpace σ η :=
    LinearIsometryEquiv.ofEq _ _ (P.normalizedInductionSpace_eq σ ν η)
  have hK (k : R.maximalCompact) : c (k : G) = 1 :=
    RealReductiveGroup.character_eq_one_of_mem_zeroGroup hc hpos
      (R.maximalCompact_le_zeroGroup k.2)
  let tw : P.normalizedInductionSmooth σ ν → P.normalizedInductionSmooth σ η := fun F =>
    ⟨fun x => ((c x : ℝ) : ℂ) • F.1 x, twist_mem_normalizedInductionSmooth hc hpos hνη F.2⟩
  have he (F : P.normalizedInductionSmooth σ ν) :
      e (P.normalizedInductionEmbed σ ν F) = P.normalizedInductionEmbed σ η (tw F) := by
    apply Subtype.ext
    change ContinuousMap.toLp 2 R.maximalCompactHaar ℂ
        (P.normalizedInductionCompactRestriction σ ν F) =
      ContinuousMap.toLp 2 R.maximalCompactHaar ℂ
        (P.normalizedInductionCompactRestriction σ η (tw F))
    congr 1
    ext k
    change F.1 k = ((c k : ℝ) : ℂ) • F.1 k
    rw [hK k, Units.val_one, Complex.ofReal_one, one_smul]
  refine ⟨e, fun g x => ?_⟩
  let L₁ : P.normalizedInductionSpace σ ν →L[ℂ] P.normalizedInductionSpace σ η :=
    e.toContinuousLinearEquiv.toContinuousLinearMap.comp (P.normalizedInductionRep σ ν g)
  let L₂ : P.normalizedInductionSpace σ ν →L[ℂ] P.normalizedInductionSpace σ η :=
    Complex.ofReal (c g : ℝ) •
      (P.normalizedInductionRep σ η g).comp e.toContinuousLinearEquiv.toContinuousLinearMap
  have hL (F : P.normalizedInductionSmooth σ ν) :
      L₁ (P.normalizedInductionEmbed σ ν F) = L₂ (P.normalizedInductionEmbed σ ν F) := by
    change e (P.normalizedInductionRep σ ν g (P.normalizedInductionEmbed σ ν F)) =
      Complex.ofReal (c g : ℝ) •
        P.normalizedInductionRep σ η g (e (P.normalizedInductionEmbed σ ν F))
    rw [P.normalizedInductionRep_embed, he, he, P.normalizedInductionRep_embed,
      ← LinearMap.map_smul]
    congr 1
    apply Subtype.ext
    funext y
    change ((c y : ℝ) : ℂ) • F.1 (g⁻¹ * y) =
      ((c g : ℝ) : ℂ) • (((c (g⁻¹ * y) : ℝ) : ℂ) • F.1 (g⁻¹ * y))
    rw [smul_smul, ← Complex.ofReal_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel_left]
  exact congrFun ((P.denseRange_normalizedInductionEmbed σ ν).equalizer L₁.continuous
    L₂.continuous (funext hL)) x

end ParabolicPair

end Langlands.RealReductive
