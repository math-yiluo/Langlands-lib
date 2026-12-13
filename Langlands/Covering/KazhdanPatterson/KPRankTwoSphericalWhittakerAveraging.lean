import Langlands.Covering.KazhdanPatterson.KPRankTwoRadicalWhittakerInvariance
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentStatement
import Langlands.Representation.Compact.ProjectionProof
import Langlands.Representation.Jacquet.BlockCompressionProof
import Langlands.Covering.KazhdanPatterson.BorelWhittakerSpan

/-! # Whittaker coefficients and averages over the integral unipotent radical -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)
open IsDedekindDomain NumberField _root_.MeasureTheory
open GeneralLinear (BlockShape)

attribute [local instance] trivialCoefficientAction

universe u

section Adeles

variable {K : Type u} [Field K] [NumberField K]

/-- If `‖a / d‖_v ≤ 1`, `d d' = 1` and `‖t‖_v ≤ 1`, then `‖a t d'‖_v ≤ 1`, for elements of the
completion of `K` at a finite place `v`. -/
theorem norm_finitePlaceCompletionRingEquiv_mul_le_one (v : HeightOneSpectrum (𝓞 K))
    {a d d' t : KTheory.placeCompletion K (.inl v)} (hd : d * d' = 1)
    (hc : ‖finitePlaceCompletionRingEquiv v (a / d)‖ ≤ 1)
    (ht : ‖finitePlaceCompletionRingEquiv v t‖ ≤ 1) :
    ‖finitePlaceCompletionRingEquiv v (a * t * d')‖ ≤ 1 := by
  let e : KTheory.placeCompletion K (.inl v) ≃+* FiniteCompletion K v :=
    finitePlaceCompletionRingEquiv v
  change ‖e (a / d)‖ ≤ 1 at hc
  change ‖e t‖ ≤ 1 at ht
  change ‖e (a * t * d')‖ ≤ 1
  have hd' : e d' = (e d)⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← map_mul, hd, map_one])
  rw [map_div₀, norm_div] at hc
  rw [map_mul, map_mul, hd', norm_mul, norm_mul, norm_inv]
  calc ‖e a‖ * ‖e t‖ * ‖e d‖⁻¹ = ‖e a‖ / ‖e d‖ * ‖e t‖ := by ring
    _ ≤ 1 * 1 := mul_le_mul hc ht (norm_nonneg _) zero_le_one
    _ = 1 := mul_one 1

end Adeles

section Unramified

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {E : Type*} [Group E] [TopologicalSpace E] [ContinuousMul E]
  {p : E →* AdelicGL K 2} {s : RationalGL K 2 →* E}

/-- **Integral unipotent translations at an unramified place.** Let `ψ` be trivial on `K` and on
the adeles supported at the finite place `v` with integral component. Let `h` have diagonal
projection `P` with `‖P₀₀,v / P₁₁,v‖_v ≤ 1`. Then for integral `t ∈ K_v` and every `φ` left
invariant under `s`, right translation of `φ` by the lift of the unipotent matrix whose upper
entry is the adele supported at `v` with component `t` does not change the Whittaker coefficient
of `φ` at `h`. -/
theorem borelWhittakerCoefficient_rightTranslate_single_eq_of_norm_le_one
    (U : UnipotentLiftFamily p s)
    (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {n : ℕ} (hn : 0 < n)
    (hker : ∀ x, p x = 1 → x ^ n = 1)
    (ψ : AddChar (Adeles K) Circle) (hψK : ∀ c : K, ψ (diagonal K c) = 1)
    (v : HeightOneSpectrum (𝓞 K))
    (hψO : ∀ y : (HeightOneSpectrum.adicAbv K v).Completion, ‖y‖ ≤ 1 →
      ψ (kpAdeleSingle (.inl v) y) = 1)
    (h : E) (h01 : (p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 1 = 0)
    (h10 : (p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 0 = 0)
    (hle : ‖finitePlaceCompletionRingEquiv v
      (kpAdeleEval (.inl v) ((p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 0) /
        kpAdeleEval (.inl v) ((p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 1))‖ ≤ 1)
    (t : (HeightOneSpectrum.adicAbv K v).Completion) (ht : ‖t‖ ≤ 1)
    (φ : E → ℂ) (hφ : ∀ γ e, φ (s γ * e) = φ e) :
    borelWhittakerCoefficient U ψ
        (fun x => φ (x * U.lift (show 1 + 1 = 2 from rfl)
          (Multiplicative.ofAdd (Matrix.of fun _ _ => kpAdeleSingle (.inl v) t)))) h =
      borelWhittakerCoefficient U ψ φ h := by
  refine borelWhittakerCoefficient_rankTwo_rightTranslate_lift_eq U hcent hn hker hφ ψ hψK h h01
    h10 _ ?_
  have hinv := (diagonal_mul_inv_diagonal_entries (p h) h01 h10).2
  have hmul : ∀ (a d : Adeles K) (y : KTheory.placeCompletion K (.inl v)),
      a * kpAdeleSingle (.inl v) y * d =
        kpAdeleSingle (.inl v) (kpAdeleEval (.inl v) a * y * kpAdeleEval (.inl v) d) :=
    fun a d y => by rw [mul_kpAdeleSingle, kpAdeleSingle_mul]
  refine (congrArg ψ (hmul _ _ t)).trans ?_
  apply hψO
  have hiso : ∀ y : (HeightOneSpectrum.adicAbv K v).Completion,
      ‖finitePlaceCompletionRingEquiv v y‖ = ‖y‖ :=
    (finitePlaceCompletionRingHom_isometry v).norm_map_of_map_zero (map_zero _)
  refine le_of_eq_of_le (hiso _).symm ?_
  have hd := (map_mul (kpAdeleEval (K := K) (.inl v)) _ _).symm.trans
    ((congrArg (kpAdeleEval (K := K) (.inl v)) hinv).trans (map_one _))
  exact norm_finitePlaceCompletionRingEquiv_mul_le_one v hd hle ((hiso t).trans_le ht)

end Unramified

section FixedDecomposition

variable {G X V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group X]
  [AddCommGroup V] [Module ℂ V]

/-- **Invariant elements of an isotypic space are spanned by images of fixed vectors.** Let the
space `W` of functions on `X`, on which `G` acts by right translation through `j`, be isotypic of
type the smooth representation `ρ` (`IsRightTranslationIsotypic`), and let `L` be a compact open
subgroup of `G`. If `φ ∈ W` is right invariant under `j(L)`, then `φ` lies in the span of the
images `T(V^L)` of the `L`-fixed vectors under the `G`-equivariant linear maps `T` from `ρ` into
`W`. -/
theorem mem_iSup_map_fixedVectors_of_isRightTranslationIsotypic
    (ρ : Representation ℂ G V) (hρ : IsSmooth ρ) (j : G →* X) {W : Submodule ℂ (X → ℂ)}
    (hW : IsRightTranslationIsotypic ρ j W) (L : OpenSubgroup G) (hL : IsCompact (L : Set G))
    {φ : X → ℂ} (hφ : φ ∈ W) (hinv : ∀ k ∈ L, ∀ x, φ (x * j k) = φ x) :
    φ ∈ ⨆ (T : V →ₗ[ℂ] (X → ℂ)) (_ : (∀ x, T x ∈ W) ∧
        ∀ g x, T (ρ g x) = Whittaker.rightTranslation ℂ X (j g) (T x)),
      (fixedVectors ρ L.toSubgroup).map T := by
  classical
  let Hom : Set (V →ₗ[ℂ] (X → ℂ)) := {T | (∀ x, T x ∈ W) ∧
    ∀ g x, T (ρ g x) = Whittaker.rightTranslation ℂ X (j g) (T x)}
  have hmem : φ ∈ ⨆ T : Hom, LinearMap.range (T : V →ₗ[ℂ] (X → ℂ)) := by
    have h := hW.2 hφ
    rwa [iSup_subtype'] at h
  obtain ⟨t, ht⟩ := Submodule.mem_iSup_iff_exists_finset.mp hmem
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ φ).mp ht
  choose x hx using fun T : Hom => LinearMap.mem_range.mp (μ T).property
  -- The diagonal action of `G` on `t → V` is smooth.
  let ρ' : Representation ℂ G (t → V) :=
    { toFun := fun g => LinearMap.pi fun i => ρ g ∘ₗ LinearMap.proj i
      map_one' := LinearMap.ext fun z => funext fun i => by simp
      map_mul' := fun g g' => LinearMap.ext fun z => funext fun i => by simp }
  have hρ'_apply : ∀ g z i, ρ' g z i = ρ g (z i) := fun _ _ _ => rfl
  have hρ' : IsSmooth ρ' := by
    intro z
    choose U hU using fun i => hρ (z i)
    refine ⟨Finset.univ.inf U, ?_⟩
    refine (Representation.mem_invariants _ _).mpr fun k => funext fun i => ?_
    change ρ k.val (z i) = z i
    exact (Representation.mem_invariants _ _).mp (hU i)
      ⟨k.val, Finset.inf_le (f := U) (Finset.mem_univ i) k.property⟩
  let f : (t → V) →ₗ[ℂ] (X → ℂ) :=
    ∑ i : t, ((i.val : Hom) : V →ₗ[ℂ] (X → ℂ)) ∘ₗ LinearMap.proj i
  have hf_apply : ∀ z, f z = ∑ i : t, ((i.val : Hom) : V →ₗ[ℂ] (X → ℂ)) (z i) := by
    intro z
    simp [f]
  let z : t → V := fun i => x i.val
  have hfz : f z = φ := by
    rw [hf_apply, ← hμ, ← Finset.sum_coe_sort t]
    exact Finset.sum_congr rfl fun i _ => hx i.val
  have hf : ∀ k : L, f (ρ' k.val z) = φ := by
    intro k
    rw [hf_apply]
    have : ∀ i : t, ((i.val : Hom) : V →ₗ[ℂ] (X → ℂ)) (ρ' k.val z i) =
        Whittaker.rightTranslation ℂ X (j k.val) (((i.val : Hom) : V →ₗ[ℂ] (X → ℂ)) (z i)) :=
      fun i => (i.val.property.2 k.val (z i))
    rw [Finset.sum_congr rfl fun i _ => this i, ← map_sum, ← hf_apply, hfz]
    funext y
    exact hinv k.val k.property y
  have havg := Jacquet.map_averageMap_of_forall_eq ρ' hρ' L hL f z φ hf
  have hfix := Compact.averageMap_mem_fixedVectors ρ' hρ' L hL z
  rw [← havg, hf_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  refine Submodule.mem_iSup_of_mem ((i.val : Hom) : V →ₗ[ℂ] (X → ℂ))
    (Submodule.mem_iSup_of_mem i.val.property ⟨_, ?_, rfl⟩)
  refine (Representation.mem_invariants _ _).mpr fun k => ?_
  exact congrFun ((Representation.mem_invariants _ _).mp hfix k) i

end FixedDecomposition

section Average

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {E : Type u} [Group E] [TopologicalSpace E] [ContinuousMul E] {p : E →* AdelicGL K 2}
  {s : RationalGL K 2 →* E} (U : UnipotentLiftFamily p s) (l : upperUnipotent 2 (Adeles K) →* E)
  (hc : Continuous l) (hl : IsCompatibleBorelLift U l)
  (hlrat : ∀ x : upperUnipotent 2 K, l (rationalUpperUnipotent x) = s x.val)
  (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
  (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1)

include hc hl hlrat hψ hψK in
/-- **Whittaker coefficients of a vector with a known average.** Let `V` be a genuine smooth
representation of a cover of `GL₂(F_v)` and let `T` carry `V` into continuous functions on `E`,
left invariant under `s`, intertwining `V` with right translation through `j`. Let `ψ` be trivial
on the adeles supported at the finite place `v` with integral component. Let `N₀` be a subgroup
of the cover with a probability measure `μN`, such that `j` sends each element of `N₀` to the lift
of the unipotent matrix whose upper entry is the adele supported at `v` with some integral
component. Suppose that `∫_{N₀} ℓ(π(k g) y) dk = κ ℓ(y)` for every linear functional `ℓ` on `V`.
Then `W(T y)(h j(g)) = κ W(T y)(h)` for every `h` with diagonal projection `P` and
`‖P₀₀,v / P₁₁,v‖_v ≤ 1`, where `W` is the Whittaker coefficient. -/
theorem borelWhittakerCoefficient_mul_eq_of_integral_eq
    (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {N : ℕ} (hN : 0 < N)
    (hker : ∀ x, p x = 1 → x ^ N = 1) (v : HeightOneSpectrum (𝓞 K))
    (hψO : ∀ y : (HeightOneSpectrum.adicAbv K v).Completion, ‖y‖ ≤ 1 →
      ψ (kpAdeleSingle (.inl v) y) = 1)
    {Fv : Type u} [Field Fv] [ValuativeRel Fv] [TopologicalSpace Fv]
    [IsNonarchimedeanLocalField Fv]
    {m : ℕ} {σ : CentralTwoCocycle (GeneralLinear 2 Fv) (rootsOfUnity m Fv)}
    {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity m Fv)}
    (V : KPGenuineSmoothRep.{u, u} σ D.topology ε)
    (j : σ.Extension →* E) (T : (letI := D.topology; V.obj) →ₗ[ℂ] (E → ℂ))
    (hT : letI := D.topology; ∀ g x,
      T (V.obj.representation g x) = Whittaker.rightTranslation ℂ E (j g) (T x))
    (hTs : ∀ x, T x ∈ continuousRationalInvariantFunctions s)
    (N₀ : Subgroup σ.Extension) [MeasurableSpace N₀] (μN : Measure N₀)
    (hμN : IsProbabilityMeasure μN)
    (hjN : ∀ a ∈ N₀, ∃ t : (HeightOneSpectrum.adicAbv K v).Completion, ‖t‖ ≤ 1 ∧
      j a = U.lift (show 1 + 1 = 2 from rfl)
        (Multiplicative.ofAdd (Matrix.of fun _ _ => kpAdeleSingle (.inl v) t)))
    (g : σ.Extension) (κ : ℂ) (y : letI := D.topology; V.obj)
    (havg : letI := D.topology; ∀ ℓ : Module.Dual ℂ V.obj,
      ∫ k : N₀, ℓ (V.obj.representation ((k : σ.Extension) * g) y) ∂μN = κ * ℓ y)
    (h : E) (h01 : (p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 1 = 0)
    (h10 : (p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 0 = 0)
    (hle : ‖finitePlaceCompletionRingEquiv v
      (kpAdeleEval (.inl v) ((p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 0) /
        kpAdeleEval (.inl v) ((p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 1))‖ ≤ 1) :
    borelWhittakerCoefficient U ψ (T y) (h * j g) =
      κ * borelWhittakerCoefficient U ψ (T y) h := by
  let _ : TopologicalSpace σ.Extension := D.topology
  have hψK' : ∀ c : K, ψ (diagonal K c) = 1 := hψK
  -- Translating by `j k`, `k ∈ N₀`, does not change the Whittaker coefficient at `h`.
  have hshift : ∀ k : N₀,
      borelWhittakerCoefficient U ψ (T (V.obj.representation ((k : σ.Extension) * g) y)) h =
        borelWhittakerCoefficient U ψ (T y) (h * j g) := by
    intro k
    obtain ⟨t, ht, hjk⟩ := hjN k.val k.property
    have e1 : borelWhittakerCoefficient U ψ (T (V.obj.representation ((k : σ.Extension) * g) y)) h =
        borelWhittakerCoefficient U ψ
          (fun x => (fun x' => T y (x' * j g)) (x * U.lift (show 1 + 1 = 2 from rfl)
            (Multiplicative.ofAdd (Matrix.of fun _ _ => kpAdeleSingle (.inl v) t)))) h := by
      rw [hT, ← hjk]
      congr 1
      funext x
      change T y (x * j ((k : σ.Extension) * g)) = T y (x * j k * j g)
      rw [map_mul, mul_assoc]
    have hφs : ∀ γ e, (fun x' => T y (x' * j g)) (s γ * e) = (fun x' => T y (x' * j g)) e :=
      fun γ e => by
        change T y (s γ * e * j g) = T y (e * j g)
        rw [mul_assoc]
        exact (mem_continuousRationalInvariantFunctions.mp (hTs y)).2 γ _
    exact e1.trans ((borelWhittakerCoefficient_rightTranslate_single_eq_of_norm_le_one U hcent
      hN hker ψ hψK' v hψO h h01 h10 hle t ht _ hφs).trans
      (borelWhittakerCoefficient_mul_right U ψ (T y) (j g) h))
  -- The Whittaker coefficient at `h` of `T x` is a linear functional of `x`.
  let ℓ : Module.Dual ℂ V.obj :=
    { toFun := fun x => borelWhittakerCoefficient U ψ (T x) h
      map_add' := fun x x' => by
        change borelWhittakerCoefficient U ψ (T (x + x')) h =
          borelWhittakerCoefficient U ψ (T x) h + borelWhittakerCoefficient U ψ (T x') h
        rw [map_add, borelWhittakerCoefficient_add U l hc hl hlrat ψ hψ hψK (hTs x) (hTs x')]
        rfl
      map_smul' := fun a x => by
        change borelWhittakerCoefficient U ψ (T (a • x)) h =
          a • borelWhittakerCoefficient U ψ (T x) h
        rw [map_smul, borelWhittakerCoefficient_smul U l hc hl hlrat ψ hψ hψK (hTs x) a]
        rfl }
  have hconst : (fun k : N₀ => ℓ (V.obj.representation ((k : σ.Extension) * g) y)) =
      fun _ => borelWhittakerCoefficient U ψ (T y) (h * j g) := funext hshift
  have h1 := havg ℓ
  rw [hconst, integral_const, probReal_univ, one_smul] at h1
  exact h1

include hc hl hlrat hψ hψK in
/-- **Whittaker coefficients of an invariant function in an isotypic space with known averages.**
In the setting of `borelWhittakerCoefficient_mul_eq_of_integral_eq`, let `W'` be a space of
continuous functions on `E` left invariant under `s`, isotypic of type `V` under right
translation through `j`, and let `L` be a compact open subgroup of the cover. Suppose that
`∫_{N₀} ℓ(π(k g) y) dk = κ ℓ(y)` for every `L`-fixed vector `y` of `V` and every linear functional
`ℓ`. Then every `φ ∈ W'` right invariant under `j(L)` satisfies `W φ (h j(g)) = κ W φ (h)` for
every `h` with diagonal projection `P` and `‖P₀₀,v / P₁₁,v‖_v ≤ 1`: such a `φ` is a sum of images
of `L`-fixed vectors under equivariant maps into `W'`
(`mem_iSup_map_fixedVectors_of_isRightTranslationIsotypic`). -/
theorem borelWhittakerCoefficient_mul_eq_of_isRightTranslationIsotypic
    (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {N : ℕ} (hN : 0 < N)
    (hker : ∀ x, p x = 1 → x ^ N = 1) (v : HeightOneSpectrum (𝓞 K))
    (hψO : ∀ y : (HeightOneSpectrum.adicAbv K v).Completion, ‖y‖ ≤ 1 →
      ψ (kpAdeleSingle (.inl v) y) = 1)
    {Fv : Type u} [Field Fv] [ValuativeRel Fv] [TopologicalSpace Fv]
    [IsNonarchimedeanLocalField Fv]
    {m : ℕ} {σ : CentralTwoCocycle (GeneralLinear 2 Fv) (rootsOfUnity m Fv)}
    {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity m Fv)}
    (V : KPGenuineSmoothRep.{u, u} σ D.topology ε)
    (j : σ.Extension →* E) (W' : Submodule ℂ (E → ℂ))
    (hW : W' ≤ continuousRationalInvariantFunctions s)
    (hiso : letI := D.topology; IsRightTranslationIsotypic V.obj.representation j W')
    (L : Subgroup σ.Extension) (hLo : letI := D.topology; IsOpen (L : Set σ.Extension))
    (hLc : letI := D.topology; IsCompact (L : Set σ.Extension))
    (N₀ : Subgroup σ.Extension) [MeasurableSpace N₀] (μN : Measure N₀)
    (hμN : IsProbabilityMeasure μN)
    (hjN : ∀ a ∈ N₀, ∃ t : (HeightOneSpectrum.adicAbv K v).Completion, ‖t‖ ≤ 1 ∧
      j a = U.lift (show 1 + 1 = 2 from rfl)
        (Multiplicative.ofAdd (Matrix.of fun _ _ => kpAdeleSingle (.inl v) t)))
    (g : σ.Extension) (κ : ℂ)
    (havg : letI := D.topology; ∀ y ∈ fixedVectors V.obj.representation L,
      ∀ ℓ : Module.Dual ℂ V.obj,
        ∫ k : N₀, ℓ (V.obj.representation ((k : σ.Extension) * g) y) ∂μN = κ * ℓ y)
    {φ : E → ℂ} (hφ : φ ∈ W') (hinv : ∀ k ∈ L, ∀ x, φ (x * j k) = φ x)
    (h : E) (h01 : (p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 1 = 0)
    (h10 : (p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 0 = 0)
    (hle : ‖finitePlaceCompletionRingEquiv v
      (kpAdeleEval (.inl v) ((p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 0) /
        kpAdeleEval (.inl v) ((p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 1))‖ ≤ 1) :
    borelWhittakerCoefficient U ψ φ (h * j g) = κ * borelWhittakerCoefficient U ψ φ h := by
  classical
  let _ : TopologicalSpace σ.Extension := D.topology
  have _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let L' : OpenSubgroup σ.Extension := ⟨L, hLo⟩
  have hmem := mem_iSup_map_fixedVectors_of_isRightTranslationIsotypic V.obj.representation
    V.obj.isSmooth j hiso L' hLc hφ hinv
  rw [iSup_subtype'] at hmem
  have key : φ ∈ continuousRationalInvariantFunctions s ∧
      borelWhittakerCoefficient U ψ φ (h * j g) = κ * borelWhittakerCoefficient U ψ φ h := by
    refine Submodule.iSup_induction _
      (motive := fun f => f ∈ continuousRationalInvariantFunctions s ∧
        borelWhittakerCoefficient U ψ f (h * j g) = κ * borelWhittakerCoefficient U ψ f h)
      hmem ?_ ?_ ?_
    · rintro T _ ⟨y, hy, rfl⟩
      exact ⟨hW (T.2.1 y), borelWhittakerCoefficient_mul_eq_of_integral_eq U l hc hl hlrat ψ hψ
        hψK hcent hN hker v hψO V j T.val T.2.2 (fun x => hW (T.2.1 x)) N₀ μN hμN hjN g κ y
        (havg y hy) h h01 h10 hle⟩
    · have h0 := borelWhittakerCoefficient_smul U l hc hl hlrat ψ hψ hψK
        (zero_mem (continuousRationalInvariantFunctions s)) 0
      rw [zero_smul, zero_smul] at h0
      exact ⟨zero_mem _, by simp [h0]⟩
    · rintro x y ⟨hx, ex⟩ ⟨hy, ey⟩
      refine ⟨add_mem hx hy, ?_⟩
      rw [borelWhittakerCoefficient_add U l hc hl hlrat ψ hψ hψK hx hy, Pi.add_apply,
        Pi.add_apply, ex, ey, mul_add]
  exact key.2

end Average

end Langlands.KazhdanPatterson
