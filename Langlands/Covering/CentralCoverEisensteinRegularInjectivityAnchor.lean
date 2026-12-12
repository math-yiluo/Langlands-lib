import Langlands.Covering.CentralCoverEisensteinRationalCosets
import Langlands.Global.EisensteinGenericInjectivity.Anchor

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj Matrix TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.EisensteinGenericInjectivity

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))} {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a) (hA : IsSplitTorus A.toGrp)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jU : parabolicUnipotentImage F p iU →* E}
  {m : ℕ} (ψ : Fin m → E → ℂ) (lam : ComplexCharacterParameter F P)

/-- At one imaginary translate of the parameter, the actual covering Eisenstein
series of a finite independent family have an invertible evaluation matrix. -/
def CoverEisensteinRegularInjectivityAnchorStatement : Prop :=
  have := ‹IsClosedImmersion p.hom.hom.left›;
  have := ‹IsAffine P.X.left›;
  have := ‹IsAffine G.X.left›;
  have := ‹IsTopologicalGroup E›
  have := ‹IsAffineHom G.X.hom›
  have := r
  have := hA
  IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
  IsFiniteCentralCovering π → IsRationalLift π σ → IsUnipotentLift π σ _ jU →
  (∀ k, Continuous (ψ k)) →
  (∀ k, IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) (ψ k)) → LinearIndependent ℂ ψ →
  (∀ k (g : E), Summable fun c : ParabolicRationalCosets F p =>
    ‖parameterTwist hK π (ψ k) lam (σ c.out * g)‖) →
  ∃ (lam' : ComplexCharacterParameter F P) (g : Fin m → E),
    parameterRealPart F P lam' = parameterRealPart F P lam ∧
      (Matrix.of fun i k => eisensteinSeries hK π σ (ψ k) lam' (g i)).det ≠ 0

set_option maxHeartbeats 6100000 in
theorem coverEisensteinRegularInjectivityAnchor : CoverEisensteinRegularInjectivityAnchorStatement
    r hA hK (π := π) (σ := σ) (jU := jU) ψ lam := by
  intro hG hU hπ hσ hjU hcont hinv hind hsum
  classical
  let : Smooth G.X.hom := hG.smooth
  obtain ⟨g₀, hg₀⟩ := Langlands.Analysis.exists_profileMatrix_det_ne_zero ψ hind
  obtain ⟨χ, hsep⟩ := frequency_separation r hA hG hK
  let c := CommGroupScheme.groupHom r.splitComponentCocharacter ≫ a ≫ l ≫ p
  obtain ⟨b, ⟨hb₀, hb⟩, _⟩ := hπ.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨ray F c, continuous_ray c⟩ (0 : ℝ) (1 : E) (by simp [ray_zero])
  have hproj (s : ℝ) : π (b s) = ray F c s := congrFun hb s
  let D₀ (s : ℝ) := (Matrix.of fun i k => ψ k (b s * g₀ i)).det
  have hD₀ : Continuous D₀ := by
    apply Continuous.matrix_det
    refine continuous_pi fun i => continuous_pi fun k => ?_
    exact (hcont k).comp (b.continuous.mul continuous_const)
  have hD₀ne : D₀ 0 ≠ 0 := by simpa [D₀, hb₀, Langlands.Analysis.profileMatrix] using hg₀
  let c₀ : Fin m → ParabolicRationalCosets F p := fun _ => Quotient.mk _ 1
  let bad : Set ℝ := ⋃ cs : {cs : Fin m → ParabolicRationalCosets F p // cs ≠ c₀},
    {s : ℝ | ∑ i, hK.height (((cs.1 i).out : AdelicGroupPoints F G) * (ray F c s * π (g₀ i))) χ =
      ∑ i, hK.height (ray F c s * π (g₀ i)) χ}
  have hbad : bad.Countable := Set.countable_iUnion fun cs => (hsep m (π ∘ g₀) cs.1 cs.2).countable
  obtain ⟨s₀, hs₀, hsBad⟩ := (hbad.dense_compl ℝ).inter_open_nonempty _
    (isOpen_ne_fun hD₀ continuous_const) ⟨0, hD₀ne⟩
  let g (i : Fin m) := b s₀ * g₀ i
  let T (i k : Fin m) (q : ParabolicRationalCosets F p) := parameterTwist hK π (ψ k) lam (σ q.out * g i)
  let H (i : Fin m) (q : ParabolicRationalCosets F p) := hK.height ((q.out : AdelicGroupPoints F G) * π (g i)) χ
  let θ (cs : Fin m → ParabolicRationalCosets F p) : ℝ := ∑ i, H i (cs i)
  let B (cs : Fin m → ParabolicRationalCosets F p) := (Matrix.of fun i k => T i k (cs i)).det
  have hTsum (i k : Fin m) : Summable fun q => ‖T i k q‖ := hsum k (g i)
  have hθ₀ : θ c₀ = ∑ i, hK.height (π (g i)) χ := by
    simp only [θ, H, c₀]
    exact Finset.sum_congr rfl fun i _ => by rw [height_out_one_mul]
  have hθ (cs : Fin m → ParabolicRationalCosets F p) (hcs : cs ≠ c₀) : θ cs ≠ θ c₀ := by
    intro heq
    apply hsBad
    apply mem_iUnion.mpr
    refine ⟨⟨cs, hcs⟩, ?_⟩
    rw [hθ₀] at heq
    simpa only [mem_ofPred_eq, θ, H, g, map_mul, hproj] using heq
  have hT₀ (i k : Fin m) : T i k (Quotient.mk _ 1) = hK.heightPower lam (π (g i)) * ψ k (g i) := by
    unfold T
    rw [parameterTwist_eq_of_representative hK hσ hjU (hinv k) r.isCompatible.levi hU lam (g i) _ 1 rfl,
      map_one, one_mul]
    exact mul_comm _ _
  have hB₀ : B c₀ ≠ 0 := by
    have heq : B c₀ = (∏ i, hK.heightPower lam (π (g i))) * D₀ s₀ := by
      change (Matrix.of fun i k => T i k (Quotient.mk _ 1)).det =
        (∏ i, hK.heightPower lam (π (g i))) * (Matrix.of fun i k => ψ k (g i)).det
      rw [← Matrix.det_mul_column]
      congr 1
      ext i k
      simp only [Matrix.of_apply, hT₀]
    rw [heq]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => Complex.exp_ne_zero _) hs₀
  obtain ⟨τ, k₀, hnonzero⟩ := exists_shift_tsum_ne_zero (summable_norm_det_pi T hTsum) hθ hB₀
  let y : ℝ := k₀ * τ
  let lam' := lam + (Complex.I * (y : ℂ)) • ((1 : ℂ) ⊗ₜ[ℤ] χ)
  refine ⟨lam', g, ?_, ?_⟩
  · change parameterRealPart F P (lam + _ • ((1 : ℂ) ⊗ₜ[ℤ] χ)) = _
    rw [parameterRealPart_add_smul]
    simp [Complex.mul_re]
  have hSeries (i k : Fin m) : eisensteinSeries hK π σ (ψ k) lam' (g i) =
      ∑' q, T i k q * Complex.exp (Complex.I * ((y * H i q : ℝ) : ℂ)) := by
    unfold eisensteinSeries
    refine tsum_congr fun q => ?_
    simp only [lam', T, H, parameterTwist, IsIwasawaCompact.heightPower, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, complexParameterPairing_tmul, one_mul, smul_eq_mul,
      Complex.exp_add, map_mul, hσ q.out, Complex.ofReal_mul, mul_assoc]
  simp_rw [hSeries]
  rw [det_tsum _ (fun i k => by simpa [norm_mul, Complex.norm_exp, Complex.mul_re] using hTsum i k)]
  have hexp : (∑' cs : Fin m → ParabolicRationalCosets F p, (Matrix.of fun i k => T i k (cs i) *
      Complex.exp (Complex.I * ((y * H i (cs i) : ℝ) : ℂ))).det) =
        ∑' cs, B cs * Complex.exp (Complex.I * ((y * θ cs : ℝ) : ℂ)) := by
    refine tsum_congr fun cs => ?_
    rw [show (Matrix.of fun i k => T i k (cs i) * Complex.exp (Complex.I * ((y * H i (cs i) : ℝ) : ℂ))) =
        Matrix.of fun i k => Complex.exp (Complex.I * ((y * H i (cs i) : ℝ) : ℂ)) *
          (Matrix.of fun i k => T i k (cs i)) i k by
      ext i k
      simp [mul_comm], Matrix.det_mul_column, ← Complex.exp_sum, mul_comm]
    congr 2
    simp only [θ, Finset.mul_sum]
    push_cast
    rw [Finset.mul_sum]
  rwa [hexp]

end Langlands.Covering.CentralCover
