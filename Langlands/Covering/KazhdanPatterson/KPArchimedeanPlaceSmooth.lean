import Langlands.Covering.KazhdanPatterson.KPArchimedeanCell
import Langlands.Covering.KazhdanPatterson.KPLocalCellFactors
import Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicComparison
import Langlands.Global.ArchimedeanGL
import Langlands.Global.InfiniteCompletionRCLike

/-!
# Smooth local cell factors at the infinite places

At an infinite place `w` of the number field `K`, the completion `K_w` is `ℝ` or `ℂ` (the Library
structure of `NumberField.InfinitePlace.completion_isRCLikeNormedField`), so the smoothness of cell vectors of
`KPArchimedeanCell` applies to the local cover `E_w` of `GL_r(K_w)`. Let `q_w` be a local
homeomorphism for the topology of `E_w`, `H` a maximal commutative subgroup of the torus preimage
(`IsKPLocalMaximalAbelian`), `w₀` an element whose image conjugates the lower unitriangular group
into the upper one and back, and `μ` a continuous character of `H`. Then every neighbourhood `W` of
the identity matrix contains the support of a continuous `b ≥ 0` with `b 1 = 1` (in the proof, a
smooth bump function) such that the local cell factor `g ↦ Φ(e⁻¹ g w₀)` with `φ = b ∘ q` has, at
every point, a slice which is a smooth function on `GL_r(K_∞)` of the `w`-component
(`exists_smooth_kpLocalCellFactor_inr`). The proof of
Lemma I.3.1 of Kazhdan and Patterson (*Metaplectic forms*, printed p. 75) uses a small open compact
subgroup of a non-archimedean cover; these smooth bump factors are the archimedean adaptation of
that construction, needed for the adelic sections at the infinite places of `S` in the place-set
form of the lemma (§II.2, pp. 118–119).
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter _root_.Topology Langlands.GeneralLinear Langlands.Global
open scoped NumberField
open NormalizedTwoCocycle.Extension (projection)
open scoped ContDiff Manifold Matrix.Norms.Operator

universe u w

attribute [local instance] trivialCoefficientAction

section Smooth

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

-- the units charts of `GL_r(K_∞)` need reduction through the normed-ring instances
set_option backward.isDefEq.respectTransparency false in
open scoped Classical in
/-- A smooth function of the image of `x ∈ GL_r(K_∞)` under a continuous ring homomorphism to `ℝ`
or `ℂ` is a smooth function on `GL_r(K_∞)`. -/
theorem mem_smoothFunctions_of_contDiff_map {F : Type*} [RCLike F]
    (ev : NumberField.InfiniteAdeleRing K →+* F) (hev : Continuous ev)
    {k : Matrix (Fin r) (Fin r) F → ℂ} (hk : ContDiff ℝ ∞ k) :
    (fun x : InfiniteAdelicGL K r =>
      k (Matrix.GeneralLinearGroup.map ev x : Matrix (Fin r) (Fin r) F)) ∈
        ArchimedeanGL.smoothFunctions K r := by
  let : CompleteSpace (ArchimedeanMatrix K r) :=
    inferInstanceAs (CompleteSpace (Fin r → Fin r → NumberField.mixedEmbedding.mixedSpace K))
  have : LocallyCompactSpace (ArchimedeanMatrix K r) :=
    inferInstanceAs (LocallyCompactSpace
      (Fin r → Fin r → NumberField.mixedEmbedding.mixedSpace K))
  change ContMDiff 𝓘(ℝ, ArchimedeanMatrix K r) 𝓘(ℝ, ℂ) ∞
    (fun x : ArchimedeanGL K r => k (Matrix.GeneralLinearGroup.map ev
      ((archimedeanGLCoordinates K r).symm x) : Matrix (Fin r) (Fin r) F))
  let ρ : ArchimedeanGL K r →* GeneralLinear r F :=
    (Matrix.GeneralLinearGroup.map ev).comp
      (archimedeanGLCoordinates K r).symm.toMulEquiv.toMonoidHom
  have hρ : Continuous ρ :=
    (Continuous.generalLinearGroup_map hev).comp (archimedeanGLCoordinates K r).symm.continuous
  let : MeasurableSpace (ArchimedeanGL K r) := borel _
  have : BorelSpace (ArchimedeanGL K r) := ⟨rfl⟩
  have : LocallyCompactSpace (ArchimedeanGL K r) :=
    (Units.isOpenEmbedding_val (R := ArchimedeanMatrix K r)).locallyCompactSpace
  have hs := LinearLieGroup.finiteDimensionalUnitHomSmooth (ArchimedeanMatrix K r)
    (ArchimedeanGL K r) (Matrix (Fin r) (Fin r) F) MeasureTheory.Measure.haar ρ hρ
  exact hk.contMDiff.comp (Units.contMDiff_val.comp hs)

-- the units charts of `GL_r(K_∞)` need reduction through the normed-ring instances
set_option backward.isDefEq.respectTransparency false in
open scoped Classical in
/-- Finite products of smooth functions on `GL_r(K_∞)` are smooth. -/
theorem prod_mem_archimedeanSmoothFunctions {ι : Type*} (s : Finset ι)
    (f : ι → InfiniteAdelicGL K r → ℂ) (hf : ∀ i ∈ s, f i ∈ ArchimedeanGL.smoothFunctions K r) :
    (fun g => ∏ i ∈ s, f i g) ∈ ArchimedeanGL.smoothFunctions K r := by
  let : CompleteSpace (ArchimedeanMatrix K r) :=
    inferInstanceAs (CompleteSpace (Fin r → Fin r → NumberField.mixedEmbedding.mixedSpace K))
  change ContMDiff 𝓘(ℝ, ArchimedeanMatrix K r) 𝓘(ℝ, ℂ) ∞
    (fun x : ArchimedeanGL K r => ∏ i ∈ s, f i ((archimedeanGLCoordinates K r).symm x))
  induction s using Finset.induction_on with
  | empty => simpa using contMDiff_const
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    have h1 : ContMDiff 𝓘(ℝ, ArchimedeanMatrix K r) 𝓘(ℝ, ℂ) ∞
        (fun x : ArchimedeanGL K r => f j ((archimedeanGLCoordinates K r).symm x)) :=
      hf j (Finset.mem_insert_self j s)
    exact ((ContinuousLinearMap.mul ℝ ℂ).isBoundedBilinearMap.contDiff.contMDiff).comp
      (h1.prodMk_space (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

end Smooth

section Place

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {r : ℕ} {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "F" => KTheory.placeCompletion K
local notation:max "E" v:max => NormalizedTwoCocycle.Extension (D.localCocycle v)
local notation:max "q" v:max => projection (D.localCocycle v)

/-- The component at an infinite place `w` of an element of `K_∞`. -/
def kpInfiniteAdeleEval (w : NumberField.InfinitePlace K) : NumberField.InfiniteAdeleRing K →+* F (.inr w) :=
  Pi.evalRingHom (fun v : NumberField.InfinitePlace K => v.Completion) w

theorem continuous_kpInfiniteAdeleEval (w : NumberField.InfinitePlace K) :
    Continuous (kpInfiniteAdeleEval (K := K) w) :=
  continuous_apply w

/-- The component at a finite place of an adele only depends on its finite part. -/
theorem kpAdeleEval_inl_eq_of_snd_eq (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    {a b : Adeles K} (h : a.2 = b.2) : kpAdeleEval (.inl v) a = kpAdeleEval (.inl v) b := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  change a₂ = b₂ at h
  subst h
  rfl

/-- The components at the finite places of an archimedean element are the identity. -/
theorem kpAdelicGLEval_ofInfinite_inl (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (x : InfiniteAdelicGL K r) : kpAdelicGLEval r (.inl v) (AdelicGL.ofInfinite K r x) = 1 := by
  have hfin : AdelicGL.finite K r (AdelicGL.ofInfinite K r x) = 1 := Units.ext rfl
  rw [← map_one (kpAdelicGLEval r (.inl v))]
  apply Units.ext
  ext i j
  rw [kpAdelicGLEval_apply_val, kpAdelicGLEval_apply_val]
  apply kpAdeleEval_inl_eq_of_snd_eq
  rw [← AdelicGL.finite_apply, ← AdelicGL.finite_apply, hfin, map_one]

/-- The component at an infinite place `w` of an archimedean element `x` is the `w`-component
of `x`. -/
theorem kpAdelicGLEval_ofInfinite_inr (w : NumberField.InfinitePlace K)
    (x : InfiniteAdelicGL K r) :
    kpAdelicGLEval r (.inr w) (AdelicGL.ofInfinite K r x) =
      Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval w) x :=
  Units.ext (Matrix.ext fun _ _ => rfl)

variable {D} in
-- the real or complex structure of `K_w` is matched with its field and topology by reduction
set_option backward.isDefEq.respectTransparency false in
/-- **Smooth local cell factors at an infinite place.** Every neighbourhood `W` of the identity
matrix contains the support of a continuous `b ≥ 0` with `b 1 = 1` such that, for the local cell
factor with `φ = b ∘ q` and all `e`, `g`, there is a smooth function `h` on `GL_r(K_∞)` with
`Φ(e⁻¹ g y w₀) = h x` for all `y` near the identity over the `w`-component of `x`. -/
theorem exists_smooth_kpLocalCellFactor_inr [NeZero n] (hA : ∀ a : A, a ^ n = 1)
    (w : NumberField.InfinitePlace K) [TopologicalSpace (E (.inr w))] [IsTopologicalGroup (E (.inr w))]
    (hπ : IsLocalHomeomorph (q (.inr w)))
    {H : Subgroup (E (.inr w))} (hH : IsKPLocalMaximalAbelian D (.inr w) H) (w₀ : E (.inr w))
    (hw : ∀ l ∈ lowerUnipotent r (F (.inr w)),
      q (.inr w) w₀ * l * (q (.inr w) w₀)⁻¹ ∈ upperUnipotent r (F (.inr w)))
    (hw' : ∀ u ∈ upperUnipotent r (F (.inr w)),
      (q (.inr w) w₀)⁻¹ * u * q (.inr w) w₀ ∈ lowerUnipotent r (F (.inr w)))
    {μ : H →* ℂˣ} (hμ : Continuous μ) {W : Set (Matrix (Fin r) (Fin r) (F (.inr w)))}
    (hW : W ∈ 𝓝 1) :
    ∃ b : Matrix (Fin r) (Fin r) (F (.inr w)) → ℝ, Continuous b ∧ (∀ X, 0 ≤ b X) ∧ b 1 = 1 ∧
      (∀ X, b X ≠ 0 → X ∈ W) ∧
      ∀ e g : E (.inr w), ∃ h ∈ ArchimedeanGL.smoothFunctions K r,
        ∀ᶠ y in 𝓝 (1 : E (.inr w)), ∀ x : InfiniteAdelicGL K r,
          q (.inr w) y = Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval w) x →
          kpLocalCellFactor D (.inr w) hA H w₀ e μ
            (fun z => (b (q (.inr w) z : Matrix (Fin r) (Fin r) (F (.inr w))) : ℂ)) (g * y) =
              h x := by
  -- the facts about the cover, stated before the real or complex structure is chosen
  have hsurj := NormalizedTwoCocycle.Extension.projection_surjective (D.localCocycle (.inr w))
  have hcen := (D.localCocycle (.inr w)).ker_projection_le_center
  have hpow := (D.localCocycle (.inr w)).ker_projection_pow n hA
  have hHt : ∀ h ∈ H, q (.inr w) h ∈
      (GroupScheme.GeneralLinear.diagonalMatrixUnits (F (.inr w))).range :=
    fun h hh => hH.le_torus hh
  have hH2 : ∀ x : E (.inr w), q (.inr w) x ∈
      (GroupScheme.GeneralLinear.diagonalMatrixUnits (F (.inr w))).range → x ^ (2 * n) ∈ H := by
    rintro x ⟨d, hd⟩
    refine hH.mem_of_projection_eq_pow hA (d ^ 2) ?_
    rw [map_pow, ← hd, ← map_pow, ← pow_mul]
  have hũ := projection_kpLocalUpperUnipotentLift D hA (.inr w)
  have hHN : ∀ h ∈ H, ∀ u ∈ (kpLocalUpperUnipotentLift D hA (.inr w)).range,
      h * u * h⁻¹ ∈ (kpLocalUpperUnipotentLift D hA (.inr w)).range :=
    fun h hh u hu => conj_mem_kpLocalLiftedUnipotent D hA (.inr w) (hH.le_torus hh) hu
  -- the real or complex structure of `K_w`
  let : RCLike (F (.inr w)) :=
    letI := w.completion_isRCLikeNormedField
    IsRCLikeNormedField.rclike w.Completion
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp hW
  let bump : ContDiffBump (1 : Matrix (Fin r) (Fin r) (F (.inr w))) :=
    ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨fun X => bump X, bump.continuous, fun X => bump.nonneg,
    bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)), fun X hX => ?_,
    fun e g => ?_⟩
  · have hX' : X ∈ Function.support bump := hX
    rw [bump.support_eq] at hX'
    exact hεW (Metric.ball_subset_ball (by show ε / 2 ≤ ε; linarith) hX')
  · obtain ⟨k, hk, hev⟩ := exists_contDiff_cellFactor_slice hπ hsurj hcen hpow hHt hH2
      (kpLocalUpperUnipotentLift D hA (.inr w)) hũ hHN w₀ hw hw' hμ (β := fun X => (bump X : ℂ))
      (Complex.ofRealCLM.contDiff.comp bump.contDiff)
      (bump.hasCompactSupport.comp_left Complex.ofReal_zero) e g
    refine ⟨_, mem_smoothFunctions_of_contDiff_map (kpInfiniteAdeleEval w)
      (continuous_kpInfiniteAdeleEval w) hk, ?_⟩
    filter_upwards [hev] with y hy x hx
    exact hy.trans (by rw [hx])

end Place

end Langlands.KazhdanPatterson
