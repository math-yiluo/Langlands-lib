import Langlands.Covering.KazhdanPatterson.KPRankTwoPowerCenterWhittakerEquivariance
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentStatement
import Langlands.Covering.KazhdanPatterson.BorelWhittakerSpan

/-! # Power-centre equivariance of Whittaker coefficients on an isotypic space -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)
open IsDedekindDomain NumberField
open GeneralLinear (BlockShape)

attribute [local instance] trivialCoefficientAction

universe u

section Span

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  {E : Type u} [Group E] [TopologicalSpace E] [ContinuousMul E] {p : E →* AdelicGL K r}
  {s : RationalGL K r →* E} (U : UnipotentLiftFamily p s) (l : upperUnipotent r (Adeles K) →* E)
  (hc : Continuous l) (hl : IsCompatibleBorelLift U l)
  (hlrat : ∀ x : upperUnipotent r K, l (rationalUpperUnipotent x) = s x.val)
  (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
  (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1)

include hc hl hlrat hψ hψK in
/-- **Regional equivariance passes to spans.** Let `g i` be elements of `E` and `κ i` complex
numbers, indexed by `i : ι`, and let `R i` and `N i` be a condition and a weight on `E`. Let `S`
be a set of continuous functions left invariant under `s` such that for each `φ ∈ S` there is
`c > 0` with `W φ (h * g i) = κ i * W φ h` whenever `R i h` and `N i h ≤ c`, where `W` is the
Whittaker coefficient. Then every function in the span of `S` has the same property, with its
own constant. -/
theorem exists_pos_borelWhittakerCoefficient_mul_of_mem_span {ι : Type*} (g : ι → E)
    (κ : ι → ℂ) (R : ι → E → Prop) (N : ι → E → ℝ) {S : Set (E → ℂ)}
    (hS : S ⊆ continuousRationalInvariantFunctions s)
    (hS' : ∀ φ ∈ S, ∃ c > 0, ∀ i h, R i h → N i h ≤ c →
      borelWhittakerCoefficient U ψ φ (h * g i) = κ i * borelWhittakerCoefficient U ψ φ h)
    {φ : E → ℂ} (hφ : φ ∈ Submodule.span ℂ S) :
    ∃ c > 0, ∀ i h, R i h → N i h ≤ c →
      borelWhittakerCoefficient U ψ φ (h * g i) = κ i * borelWhittakerCoefficient U ψ φ h := by
  have hle : Submodule.span ℂ S ≤ continuousRationalInvariantFunctions s :=
    Submodule.span_le.mpr hS
  induction hφ using Submodule.span_induction with
  | mem x hx => exact hS' x hx
  | zero =>
    have h0 := borelWhittakerCoefficient_smul U l hc hl hlrat ψ hψ hψK
      (zero_mem (continuousRationalInvariantFunctions s)) 0
    rw [zero_smul, zero_smul] at h0
    exact ⟨1, one_pos, fun i h _ _ => by simp [h0]⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨c₁, hc₁, h₁⟩ := ihx
    obtain ⟨c₂, hc₂, h₂⟩ := ihy
    refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun i h hR hN => ?_⟩
    rw [borelWhittakerCoefficient_add U l hc hl hlrat ψ hψ hψK (hle hx) (hle hy), Pi.add_apply,
      Pi.add_apply, h₁ i h hR (hN.trans (min_le_left _ _)),
      h₂ i h hR (hN.trans (min_le_right _ _)), mul_add]
  | smul a x hx ihx =>
    obtain ⟨c₁, hc₁, h₁⟩ := ihx
    refine ⟨c₁, hc₁, fun i h hR hN => ?_⟩
    rw [borelWhittakerCoefficient_smul U l hc hl hlrat ψ hψ hψK (hle hx), Pi.smul_apply,
      Pi.smul_apply, h₁ i h hR hN, smul_eq_mul, smul_eq_mul, mul_left_comm]

include hc hl hlrat hψ hψK in
/-- **Regional equivariance on an isotypic space.** Let `W'` be a space of continuous functions
left invariant under `s`, isotypic of type `ρ` under right translation through `j`. If the
image `T x` of every vector under every equivariant map `T` into `W'` has the regional
equivariance property of `exists_pos_borelWhittakerCoefficient_mul_of_mem_span`, then so does
every function in `W'`. -/
theorem exists_pos_borelWhittakerCoefficient_mul_of_isRightTranslationIsotypic {G V : Type*}
    [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (j : G →* E)
    {ι : Type*} (g : ι → E) (κ : ι → ℂ) (R : ι → E → Prop) (N : ι → E → ℝ)
    (W' : Submodule ℂ (E → ℂ)) (hW : W' ≤ continuousRationalInvariantFunctions s)
    (hiso : IsRightTranslationIsotypic ρ j W')
    (hT : ∀ T : V →ₗ[ℂ] (E → ℂ), (∀ x, T x ∈ W') →
      (∀ a x, T (ρ a x) = Whittaker.rightTranslation ℂ E (j a) (T x)) →
      ∀ x, ∃ c > 0, ∀ i h, R i h → N i h ≤ c →
        borelWhittakerCoefficient U ψ (T x) (h * g i) =
          κ i * borelWhittakerCoefficient U ψ (T x) h)
    {φ : E → ℂ} (hφ : φ ∈ W') :
    ∃ c > 0, ∀ i h, R i h → N i h ≤ c →
      borelWhittakerCoefficient U ψ φ (h * g i) = κ i * borelWhittakerCoefficient U ψ φ h := by
  let S : Set (E → ℂ) := {φ | ∃ T : V →ₗ[ℂ] (E → ℂ), (∀ x, T x ∈ W') ∧
    (∀ a x, T (ρ a x) = Whittaker.rightTranslation ℂ E (j a) (T x)) ∧ ∃ x, T x = φ}
  have hS : S ⊆ continuousRationalInvariantFunctions s := by
    rintro _ ⟨T, hTW, -, x, rfl⟩
    exact hW (hTW x)
  have hS' : ∀ φ ∈ S, ∃ c > 0, ∀ i h, R i h → N i h ≤ c →
      borelWhittakerCoefficient U ψ φ (h * g i) = κ i * borelWhittakerCoefficient U ψ φ h := by
    rintro _ ⟨T, hTW, hTe, x, rfl⟩
    exact hT T hTW hTe x
  refine exists_pos_borelWhittakerCoefficient_mul_of_mem_span U l hc hl hlrat ψ hψ hψK g κ R N
    hS hS' ?_
  refine hiso.2.trans (iSup₂_le fun T hT' => ?_) hφ
  rintro _ ⟨x, rfl⟩
  exact Submodule.subset_span ⟨T, hT'.1, hT'.2, x, rfl⟩

end Span

section PowerCenter

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {E : Type u} [Group E] [TopologicalSpace E] [ContinuousMul E] {p : E →* AdelicGL K 2}
  {s : RationalGL K 2 →* E} (U : UnipotentLiftFamily p s) (l : upperUnipotent 2 (Adeles K) →* E)
  (hc : Continuous l) (hl : IsCompatibleBorelLift U l)
  (hlrat : ∀ x : upperUnipotent 2 K, l (rationalUpperUnipotent x) = s x.val)
  (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
  (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1)

include hc hl hlrat hψ hψK in
/-- **Power-centre equivariance near a wall on an isotypic space.** In the setting of
`exists_pos_borelWhittakerCoefficient_mul_powerCenter`, let `W'` be a space of continuous
functions on `E` left invariant under `s`, isotypic of type `V` under right translation through
`j`. Then for every `φ ∈ W'` there is one `c > 0` such that
`W φ (h j(z)) = ω(z) δ_B^{1/2}(z) W φ (h)` for every central element `z` of the covered torus
lying over a diagonal matrix of `m`-th powers and every `h` with diagonal projection, whenever
the ratio of the diagonal entries at `v` has absolute value at most `c` both at `h` and at
`h j(z)`. -/
theorem exists_pos_borelWhittakerCoefficient_mul_powerCenter_of_isotypic
    (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {N : ℕ} (hN : 0 < N)
    (hker : ∀ x, p x = 1 → x ^ N = 1) (v : HeightOneSpectrum (𝓞 K))
    {Fv : Type u} [Field Fv] [ValuativeRel Fv] [TopologicalSpace Fv]
    [IsNonarchimedeanLocalField Fv]
    {m : ℕ} {σ : CentralTwoCocycle (GeneralLinear 2 Fv) (rootsOfUnity m Fv)}
    {D : LocalSplitData (projection σ)} (hm : (m : Fv) ≠ 0)
    {ε : FaithfulCoefficientCharacter (rootsOfUnity m Fv)}
    (V : KPGenuineSmoothRep.{u, u} σ D.topology ε) (P : KPPrincipalSeriesCharacter σ D ε)
    (e : (kpNormalizedJacquet σ D hm ε (BlockShape.singletons 2)).obj V ≅ P.torusRepresentation)
    (j : σ.Extension →* E)
    (hj : ∀ a ∈ kpBorelRadical D hm, ∃ t : (HeightOneSpectrum.adicAbv K v).Completion,
      j a = U.lift (show 1 + 1 = 2 from rfl)
        (Multiplicative.ofAdd (Matrix.of fun _ _ => kpAdeleSingle (.inl v) t)))
    (hjd : ∀ g : leviPreimage (BlockShape.singletons 2) σ,
      (p (j g) : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 1 = 0 ∧
        (p (j g) : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 0 = 0)
    (W' : Submodule ℂ (E → ℂ)) (hW : W' ≤ continuousRationalInvariantFunctions s)
    (hiso : letI := D.topology; IsRightTranslationIsotypic V.obj.representation j W')
    {φ : E → ℂ} (hφ : φ ∈ W') :
    ∃ c > 0, ∀ (z : Subgroup.center (leviPreimage (BlockShape.singletons 2) σ))
      (t : Fin 2 → Fvˣ), t ^ m = torusUnits σ z.val → ∀ h : E,
      (p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 1 = 0 →
      (p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 0 = 0 →
      ‖finitePlaceCompletionRingEquiv v
          (kpAdeleEval (.inl v) ((p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 0) /
            kpAdeleEval (.inl v) ((p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 1))‖ ≤ c →
      ‖finitePlaceCompletionRingEquiv v
          (kpAdeleEval (.inl v) ((p (h * j z.val) : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 0) /
            kpAdeleEval (.inl v)
              ((p (h * j z.val) : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 1))‖ ≤ c →
      borelWhittakerCoefficient U ψ φ (h * j z.val) =
        ((P.centralCharacter z : ℂ) * (kpBorelHalfModulus D hm z.val : ℂ)) *
          borelWhittakerCoefficient U ψ φ h := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let Z := Subgroup.center (leviPreimage (BlockShape.singletons 2) σ)
  let ι := {zt : Z × (Fin 2 → Fvˣ) // zt.2 ^ m = torusUnits σ zt.1.val}
  let Nv : E → ℝ := fun h => ‖finitePlaceCompletionRingEquiv v
    (kpAdeleEval (.inl v) ((p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 0) /
      kpAdeleEval (.inl v) ((p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 1))‖
  let g : ι → E := fun i => j i.val.1.val
  let κ : ι → ℂ := fun i =>
    (P.centralCharacter i.val.1 : ℂ) * (kpBorelHalfModulus D hm i.val.1.val : ℂ)
  let R : ι → E → Prop := fun _ h => (p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 1 = 0 ∧
    (p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 0 = 0
  let Nι : ι → E → ℝ := fun i h => max (Nv h) (Nv (h * g i))
  obtain ⟨c, hc0, hcφ⟩ := exists_pos_borelWhittakerCoefficient_mul_of_isRightTranslationIsotypic
    U l hc hl hlrat ψ hψ hψK V.obj.representation j g κ R Nι W' hW hiso
    (fun T hTW hTe x => by
      obtain ⟨c, hc0, hcT⟩ := exists_pos_borelWhittakerCoefficient_mul_powerCenter U l hc hl hlrat
        ψ hψ hψK hcent hN hker v hm V P e j hj hjd T hTe
        (fun x => hW (hTW x)) x
      exact ⟨c, hc0, fun i h hR hN => hcT i.val.1 i.val.2 i.property h hR.1 hR.2
        ((le_max_left _ _).trans hN) ((le_max_right _ _).trans hN)⟩)
    hφ
  exact ⟨c, hc0, fun z t ht h h01 h10 hh hhz =>
    hcφ ⟨(z, t), ht⟩ h ⟨h01, h10⟩ (max_le hh hhz)⟩

end PowerCenter

end Langlands.KazhdanPatterson
