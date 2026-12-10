import Batteries.Tactic.OpenPrivate
import Langlands.Covering.KazhdanPatterson.AdelicSemilocalVanishing
import Langlands.Covering.KazhdanPatterson.KPLocalCuspidalWhittakerNonvanishing
import Langlands.Covering.KazhdanPatterson.KPWhittakerCuspidalPieceProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalLocalComponentProof
import Langlands.Representation.Smooth.Admissibility.Extension

/-! # Local Whittaker forms vanish where the global Whittaker coefficient vanishes on `P_S · G^S`

Let `v` be a finite place of a number field `K`, let `S` be a finite set of places containing `v`,
and let `T` send the vectors of a smooth representation `π` of the preimage `P̃_v` of the mirabolic
subgroup in the local cover at `v` to continuous functions on the adelic cover of Kazhdan and
Patterson, left invariant under the rational points and intertwining `π` with right translation.

* `borelWhittakerCoefficient_mul_right`: the Whittaker coefficient commutes with right translation.
* `kpFinitePlaceAdelicEmbedding_mem_kpPlacesMirabolicPreimage`: the local mirabolic preimage at `v`
  lies in `kpPlacesMirabolicPreimage D S`.
* `kpPlacesWhittakerKernel`: the vectors `x` such that the Whittaker coefficient of `T x` vanishes on
  `kpPlacesMirabolicPreimage D S`, the elements whose coordinates at the places of `S` are
  mirabolic; it is stable under `π`.
* `whittakerForm_eq_zero_of_mem_kpPlacesWhittakerKernel`: every Whittaker form `ℓ` of `π` (for any
  nontrivial character of `K_v`) that vanishes on the kernel of `T` vanishes on
  `kpPlacesWhittakerKernel`. Otherwise the mirabolic rank argument produces a vector of the kernel
  on which `ℓ` is nonzero and whose translates span a cuspidal piece; the vanishing theorem for a
  cuspidal piece and the semilocal density kill its image under `T`.
* `kpWhittakerFunctional_eq_zero_of_mem_kpPlacesWhittakerKernel`: the same for a smooth
  representation of the whole local cover and a functional in `kpWhittakerFunctionals`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open Langlands.Automorphic.CuspidalWhittaker
open NormalizedTwoCocycle.Extension (projection)
open IsDedekindDomain NumberField GlobalClassFieldTheory.Reciprocity
open Jacquet.Localization (IsLimitOfCompactSubgroups relations mem_inf_sup_relations)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

section RightTranslation

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  {E : Type*} [Group E] [TopologicalSpace E] {p : E →* AdelicGL K r} {s : RationalGL K r →* E}
  (U : UnipotentLiftFamily p s)

/-- The Whittaker coefficient commutes with right translation. -/
theorem borelWhittakerCoefficient_mul_right (ψ : AddChar (Adeles K) Circle) (φ : E → ℂ)
    (h e : E) :
    borelWhittakerCoefficient U ψ (fun x => φ (x * h)) e =
      borelWhittakerCoefficient U ψ φ (e * h) := by
  have key : ∀ (l : List (Fin r)) (Φ : E → ℂ),
      l.foldl (fun Φ k => blockWhittakerAverage (U.lift (Nat.sub_add_cancel k.isLt.le)) ψ Φ)
          (fun x => Φ (x * h)) =
        fun x => l.foldl
          (fun Φ k => blockWhittakerAverage (U.lift (Nat.sub_add_cancel k.isLt.le)) ψ Φ) Φ
          (x * h) := by
    intro l
    induction l with
    | nil => intro Φ; rfl
    | cons k l ih =>
      intro Φ
      simp only [List.foldl_cons]
      rw [← ih]
      congr 1
      funext x
      simp only [blockWhittakerAverage, constantTermIntegrand, mul_assoc]
  exact congrFun (key _ φ) e

end RightTranslation

open private cut_eq_subgroupOf cut_isLimitOfCompactSubgroups from
  Langlands.Covering.KazhdanPatterson.KPWhittakerCuspidalPieceProof

section Local

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- Let `π` be a smooth representation of the preimage `P̃` of the mirabolic subgroup in the cover
and `ℓ` a nonzero Whittaker form of `π` on the canonical lift of the upper unipotent group. Some
vector `x` with `ℓ x ≠ 0` spans under `P̃` a subspace that is contained, for every proper two-block
shape, in the span of the vectors `π u w - w` with `w` in it and `u` in the lifted radical of that
shape. -/
theorem exists_whittakerForm_ne_zero_cuspidal_span
    (ψ : HarmonicAnalysis.UnitaryAdditiveCharacter F) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (kpMirabolicPreimage σ) V) (hsm : letI := D.topology; IsSmooth π)
    (ℓ : V →ₗ[ℂ] ℂ) (hℓ0 : ℓ ≠ 0)
    (hℓ : letI := D.topology; MirabolicRank.IsWhittakerForm (kpMirabolicCover σ D hn) π ψ ℓ) :
    ∃ x, ℓ x ≠ 0 ∧
      (∀ g, ∀ w ∈ Submodule.span ℂ (Set.range fun g : kpMirabolicPreimage σ => π g x),
        π g w ∈ Submodule.span ℂ (Set.range fun g : kpMirabolicPreimage σ => π g x)) ∧
      ∀ {a b : ℕ} (h : a + b = r + 1), 0 < a → 0 < b →
        Submodule.span ℂ (Set.range fun g : kpMirabolicPreimage σ => π g x) ≤
          Submodule.span ℂ {y | ∃ u ∈ (kpTwoBlockRadicalOfShape σ D hn h).subgroupOf
            (kpMirabolicPreimage σ), ∃ w ∈ Submodule.span ℂ
              (Set.range fun g : kpMirabolicPreimage σ => π g x), y = π u w - w} := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let P := kpMirabolicPreimage σ
  let C := kpMirabolicCover σ D hn
  obtain ⟨x, hx, hcuts⟩ := MirabolicRank.exists_translatesInCuts ψ r C π hsm ℓ hℓ0 hℓ
  let W := Submodule.span ℂ (Set.range fun g : P => π g x)
  have hW (g : P) : W ≤ W.comap (π g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z, rfl⟩
    change π g (π z x) ∈ W
    rw [← Module.End.mul_apply, ← map_mul]
    exact Submodule.subset_span ⟨g * z, rfl⟩
  refine ⟨x, hx, fun g w hw => hW g hw, ?_⟩
  intro a b h ha hb w hw
  have hab : a < r + 1 := by omega
  let Uc := C.cut a ha hab
  have hle : W ≤ relations π Uc 1 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    exact hcuts a ha hab g
  have hrel := mem_inf_sup_relations Uc (cut_isLimitOfCompactSubgroups σ D hn a ha hab)
    π hsm W ⊥ hW (fun _ => bot_le) hw (by simpa only [bot_sup_eq] using hle hw)
  rw [inf_bot_eq, bot_sup_eq] at hrel
  apply (Submodule.map_le_iff_le_comap.mpr ?_) hrel
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨u, y⟩, rfl⟩
  apply Submodule.subset_span
  have hu : u.val ∈ C.cut a ha hab := u.property
  change u.val ∈ (kpMirabolicCover σ D hn).cut a ha hab at hu
  rw [cut_eq_subgroupOf] at hu
  refine ⟨u.val, ?_, y.val, y.property, ?_⟩
  · rw [kpTwoBlockRadicalOfShape_of_pos σ D hn h ha hb]
    exact hu
  · change π u.val y.val - (↑((1 : Uc →* ℂˣ) u) : ℂ) • y.val = π u.val y.val - y.val
    simp only [MonoidHom.one_apply, Units.val_one, one_smul]

end Local

section Global

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ}
  [NeZero n] (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K)) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (KTheory.placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (KTheory.placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (KTheory.placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1 + 1)) (KTheory.placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K,
    J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "σv" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ

set_option hygiene false in
local notation "jv" => WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs

omit [CompactSpace (AdeleQuotient K)] in
/-- The inclusion of the local cover at the finite place `v` sends the preimage of the mirabolic
subgroup into `kpPlacesMirabolicPreimage D S`, for every finite set `S` of places. -/
theorem kpFinitePlaceAdelicEmbedding_mem_kpPlacesMirabolicPreimage
    (S : Finset (KTheory.NumberFieldPlace K)) {g : (σv).Extension}
    (hg : g ∈ kpMirabolicPreimage σv) :
    jv g ∈ kpPlacesMirabolicPreimage D₀ S := by
  rw [mem_kpPlacesMirabolicPreimage]
  intro w _
  rw [mem_kpPlaceMirabolicPreimage, RestrictedProductCocycleData.placeCoordinate_apply]
  by_cases hw : w = .inl v
  · subst hw
    rw [kpFinitePlaceAdelicEmbedding_right_self]
    exact hg
  · rw [kpFinitePlaceAdelicEmbedding_right_of_ne hζ c hc ρ hJ s hs v g hw]
    exact one_mem _

variable [∀ w, TopologicalSpace ((D₀).localCocycle w).Extension]
  [∀ w, IsTopologicalGroup ((D₀).localCocycle w).Extension]
  (hOpen : ∀ᶠ w in Filter.cofinite,
    IsOpen ((D₀).liftedLevel w : Set ((D₀).localCocycle w).Extension))
  (hπ : ∀ w, IsLocalHomeomorph (projection ((D₀).localCocycle w)))
  (σ : RationalGL K (r + 1) →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K (r + 1) γ)
  (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)

/-- The Whittaker coefficient is additive and homogeneous on the images of a linear map `T` to
continuous functions on the adelic cover that are left invariant under `σ`. -/
private theorem borelWhittakerCoefficient_map_linear (ψ : AddChar (Adeles K) Circle)
    (hψc : Continuous ψ) (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (T : V →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ))
    (hTc : ∀ x, @Continuous _ _ (D₀).adelicTopology _ (T x))
    (hTs : ∀ x γ e, T x (σ γ * e) = T x e) :
    (∀ x y e, (letI := (D₀).adelicTopology;
      borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ
        (T (x + y)) e) =
      (letI := (D₀).adelicTopology;
        borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ
          (T x) e) +
      (letI := (D₀).adelicTopology;
        borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ
          (T y) e)) ∧
    (∀ (a : ℂ) x e, (letI := (D₀).adelicTopology;
      borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ
        (T (a • x)) e) =
      a * (letI := (D₀).adelicTopology;
        borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ
          (T x) e)) := by
  let := (D₀).adelicTopology
  have := (D₀).adelic_isTopologicalGroup hOpen
  set U := kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ
  have hn0 := Nat.pos_of_neZero n
  have hcent := kpNumberFieldAdelicProjection_ker_le_center D₀
  have hpow : ∀ z ∈ (kpNumberFieldAdelicProjection D₀).ker, z ^ n = 1 :=
    fun z hz => kpNumberFieldAdelicProjection_ker_pow D₀ hA z hz
  have hsurj := kpNumberFieldAdelicProjection_surjective D₀
  have hl := continuous_borelUnipotentSplitting hn0 hcent hpow hsurj
    (kpNumberFieldAdelicProjection_isLocalHomeomorph D₀ hOpen hπ)
  have hinv : ∀ x, T x ∈ continuousRationalInvariantFunctions σ := fun x => ⟨hTc x, hTs x⟩
  refine ⟨fun x y e => ?_, fun a x e => ?_⟩
  · rw [map_add, borelWhittakerCoefficient_add U (borelUnipotentSplitting hcent hpow hn0 hsurj).val
      hl (isCompatibleBorelLift_splitting U hn0 hcent hpow hsurj)
      (borelUnipotentSplitting_rational hn0 hcent hpow U hsurj) ψ hψc hψK (hinv x) (hinv y)]
    rfl
  · rw [map_smul, borelWhittakerCoefficient_smul U
      (borelUnipotentSplitting hcent hpow hn0 hsurj).val
      hl (isCompatibleBorelLift_splitting U hn0 hcent hpow hsurj)
      (borelUnipotentSplitting_rational hn0 hcent hpow U hsurj) ψ hψc hψK (hinv x) a]
    rfl

/-- For a finite set `S` of places and a linear map `T` to continuous functions on the adelic
cover that are left invariant under `σ`, the subspace of the vectors `x` such that the Whittaker
coefficient of `T x` vanishes on `kpPlacesMirabolicPreimage D S`, the elements of the adelic cover
whose coordinates at the places of `S` are mirabolic. -/
def kpPlacesWhittakerKernel (S : Finset (KTheory.NumberFieldPlace K))
    (ψ : AddChar (Adeles K) Circle) (hψc : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (T : V →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ))
    (hTc : ∀ x, @Continuous _ _ (D₀).adelicTopology _ (T x))
    (hTs : ∀ x γ e, T x (σ γ * e) = T x e) : Submodule ℂ V where
  carrier := {x | ∀ e ∈ kpPlacesMirabolicPreimage D₀ S, (letI := (D₀).adelicTopology;
    borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ (T x) e)
      = 0}
  add_mem' {x y} hx hy e he := by
    rw [(borelWhittakerCoefficient_map_linear hζ c hc ρ hJ s hs hOpen hπ σ hσ hA ψ hψc hψK T hTc
      hTs).1 x y e, hx e he, hy e he, add_zero]
  zero_mem' e _ := by
    have h := (borelWhittakerCoefficient_map_linear hζ c hc ρ hJ s hs hOpen hπ σ hσ hA ψ hψc hψK
      T hTc hTs).2 0 0 e
    rw [zero_smul, zero_mul] at h
    exact h
  smul_mem' a x hx e he := by
    rw [(borelWhittakerCoefficient_map_linear hζ c hc ρ hJ s hs hOpen hπ σ hσ hA ψ hψc hψK T hTc
      hTs).2 a x e, hx e he, mul_zero]

theorem mem_kpPlacesWhittakerKernel {S : Finset (KTheory.NumberFieldPlace K)}
    {ψ : AddChar (Adeles K) Circle} {hψc : Continuous ψ}
    {hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1}
    {V : Type*} [AddCommGroup V] [Module ℂ V] {T : V →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ)}
    {hTc : ∀ x, @Continuous _ _ (D₀).adelicTopology _ (T x)}
    {hTs : ∀ x γ e, T x (σ γ * e) = T x e} {x : V} :
    x ∈ kpPlacesWhittakerKernel hζ c hc ρ hJ s hs hOpen hπ σ hσ hA S ψ hψc hψK T hTc hTs ↔
      ∀ e ∈ kpPlacesMirabolicPreimage D₀ S, (letI := (D₀).adelicTopology;
        borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ
          (T x) e) = 0 :=
  Iff.rfl

/-- `kpPlacesWhittakerKernel` is stable under every representation `π` of the mirabolic preimage
of the local cover at a finite place `v` that `T` intertwines with right translation through
`j_v`. -/
theorem kpPlacesWhittakerKernel_stable (S : Finset (KTheory.NumberFieldPlace K))
    (ψ : AddChar (Adeles K) Circle) (hψc : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (kpMirabolicPreimage σv) V)
    (T : V →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ))
    (hTc : ∀ x, @Continuous _ _ (D₀).adelicTopology _ (T x))
    (hTs : ∀ x γ e, T x (σ γ * e) = T x e) (hTπ : ∀ g x e, T (π g x) e = T x (e * jv g))
    (g : kpMirabolicPreimage σv) {x : V}
    (hx : x ∈ kpPlacesWhittakerKernel hζ c hc ρ hJ s hs hOpen hπ σ hσ hA S ψ hψc hψK T hTc hTs) :
    π g x ∈ kpPlacesWhittakerKernel hζ c hc ρ hJ s hs hOpen hπ σ hσ hA S ψ hψc hψK T hTc hTs := by
  let := (D₀).adelicTopology
  intro e he
  have hfun : T (π g x) = fun e' => T x (e' * jv g) := funext (hTπ g x)
  change borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ
      (T (π g x)) e = 0
  rw [hfun, borelWhittakerCoefficient_mul_right]
  exact hx _ (mul_mem he
    (kpFinitePlaceAdelicEmbedding_mem_kpPlacesMirabolicPreimage hζ v c hc ρ hJ s hs S g.property))

/-- Let `S` be a finite set of places containing the finite place `v`, let `π` be a smooth
representation of the preimage of the mirabolic subgroup in the local cover at `v`, and let `T` map
it to continuous functions on the adelic cover, left invariant under `σ`, with
`T (π g x) e = T x (e * j_v g)`. Let `ℓ` be a Whittaker form of `π` for a nontrivial character
`ψ_v` of `K_v` that vanishes on the kernel of `T`. Then `ℓ` vanishes on every `x` such that, for a
nontrivial continuous character `ψ` of `𝔸_K` trivial on `K`, the Whittaker coefficient of `T x`
vanishes on the elements whose coordinates at all places of `S` are mirabolic. -/
theorem whittakerForm_eq_zero_of_mem_kpPlacesWhittakerKernel
    (Dv : LocalSplitData (projection σv)) (S : Finset (KTheory.NumberFieldPlace K))
    (hvS : (.inl v : KTheory.NumberFieldPlace K) ∈ S)
    (ψ : AddChar (Adeles K) Circle) (hψc : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (hψ1 : ∃ x, ψ x ≠ 1)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (kpMirabolicPreimage σv) V)
    (hsm : letI := Dv.topology; IsSmooth π)
    (T : V →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ))
    (hTc : ∀ x, @Continuous _ _ (D₀).adelicTopology _ (T x))
    (hTs : ∀ x γ e, T x (σ γ * e) = T x e) (hTπ : ∀ g x e, T (π g x) e = T x (e * jv g))
    (ψv : HarmonicAnalysis.UnitaryAdditiveCharacter (HeightOneSpectrum.adicAbv K v).Completion)
    (ℓ : V →ₗ[ℂ] ℂ)
    (hℓ : letI := Dv.topology
      MirabolicRank.IsWhittakerForm (kpMirabolicCover σv Dv (kpFinitePlace_natCast_ne_zero v)) π
        ψv ℓ)
    (hℓT : LinearMap.ker T ≤ LinearMap.ker ℓ) {x : V}
    (hx : x ∈ kpPlacesWhittakerKernel hζ c hc ρ hJ s hs hOpen hπ σ hσ hA S ψ hψc hψK T hTc hTs) :
    ℓ x = 0 := by
  classical
  let := (D₀).adelicTopology
  have := (D₀).adelic_isTopologicalGroup hOpen
  let : TopologicalSpace (σv).Extension := Dv.topology
  have : IsTopologicalGroup (σv).Extension := Dv.isTopologicalGroup
  have hn := kpFinitePlace_natCast_ne_zero (K := K) (n := n) v
  set U := kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ
  let L : CompatibleBorelLift U := CompatibleBorelLift.ofSplitting (Nat.pos_of_neZero n)
    (kpNumberFieldAdelicProjection_ker_le_center D₀)
    (fun z hz => kpNumberFieldAdelicProjection_ker_pow D₀ hA z hz)
    (kpNumberFieldAdelicProjection_surjective D₀)
  let P := kpMirabolicPreimage σv
  let C := kpMirabolicCover σv Dv hn
  let Kw := kpPlacesWhittakerKernel hζ c hc ρ hJ s hs hOpen hπ σ hσ hA S ψ hψc hψK T hTc hTs
  let Ksub : Subrepresentation π :=
    ⟨Kw, fun g _ hy => kpPlacesWhittakerKernel_stable hζ v c hc ρ hJ s hs hOpen hπ σ hσ hA S ψ hψc
      hψK π T hTc hTs hTπ g hy⟩
  let ρK := Ksub.toRepresentation
  have hsmK : IsSmooth ρK := isSmooth_subrepresentation hsm Ksub
  by_contra hℓx
  let ℓK : Kw →ₗ[ℂ] ℂ := ℓ.comp Kw.subtype
  have hℓK0 : ℓK ≠ 0 := fun h => hℓx (by simpa [ℓK] using LinearMap.congr_fun h ⟨x, hx⟩)
  have hcovK : MirabolicRank.IsWhittakerForm C ρK ψv ℓK := fun u y => hℓ u y
  obtain ⟨x', hx', hWP, hWR⟩ :=
    exists_whittakerForm_ne_zero_cuspidal_span σv Dv hn ψv ρK hsmK ℓK hℓK0 hcovK
  let W := Submodule.span ℂ (Set.range fun g : P => ρK g x')
  have hxW : x' ∈ W := Submodule.subset_span ⟨1, by simp⟩
  let R : ∀ {a b : ℕ}, a + b = r + 1 → Subgroup P := fun h =>
    (kpTwoBlockRadicalOfShape σv Dv hn h).subgroupOf P
  let j : P →* (D₀).cocycle.Extension := (jv).comp P.subtype
  have hR : ∀ {a b : ℕ} (h : a + b = r + 1), 0 < a → 0 < b →
      ∀ u ∈ R h, ∃ Y, j u = U.lift h (Multiplicative.ofAdd Y) := by
    intro a b h ha hb u hu
    have hab : 0 < a ∧ a < r + 1 := ⟨ha, by omega⟩
    change u.val ∈ kpTwoBlockRadicalOfShape σv Dv hn h at hu
    rw [kpTwoBlockRadicalOfShape_of_pos σv Dv hn h ha hb] at hu
    exact exists_kpFinitePlaceAdelicEmbedding_eq_of_mem_kpParabolicTriple_U hζ v c hc ρ hJ s hs
      hn ha hab.2 h Dv (U.isUnipotentLift h) hu
  have hH : ∀ u, L.toHom u ∈ kpPlacesMirabolicPreimage D₀ S := fun u =>
    mem_kpPlacesMirabolicPreimage_of_mem_upperUnipotent D₀ S ((L.proj u).symm ▸ u.property)
  have hHs : ∀ γ : RationalGL K (r + 1), IsMir r γ.val → σ γ ∈ kpPlacesMirabolicPreimage D₀ S :=
    fun γ hγ => mem_kpPlacesMirabolicPreimage_of_isMir D₀ S (hσ γ) hγ
  have hHdec : ∀ e ∈ kpPlacesMirabolicPreimage D₀ S, ∃ y, (∀ g, y * j g = j g * y) ∧
      ∃ g ∈ (⊤ : Subgroup P), e = y * j g := by
    intro e he
    obtain ⟨y, g', hy, hg', rfl⟩ :=
      exists_eq_mul_localEmbedding_of_mem_kpPlaceMirabolicPreimage D₀
        (kpPlacesMirabolicPreimage_le D₀ hvS he)
    let eq := WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs
    have hj : ∀ g, jv g = (D₀).localEmbedding (.inl v) (eq.symm g) := fun _ => rfl
    have hgP : eq g' ∈ P := by
      change ((eq g').right) ∈ GeneralLinear.mirabolic r _
      rw [WeilHilbertSymbol.kpFinitePlaceCoverEquiv_right]
      exact hg'
    refine ⟨y, fun g => ?_, ⟨eq g', hgP⟩, Subgroup.mem_top _, ?_⟩
    · change y * jv g.val = jv g.val * y
      rw [hj]
      exact (D₀).mul_localEmbedding_comm_of_placeCoordinate_eq_one hy _
    · change y * (D₀).localEmbedding (.inl v) g' = y * jv (eq g')
      rw [hj, MulEquiv.symm_apply_apply]
  have key := CompatibleBorelLift.eq_zero_of_cuspidalPiece (j := j) (ρ := ρK)
    (T := T.comp Kw.subtype) L hH hHs ψ hψc hψK hψ1 (fun y => hTc y.val) (fun y => hTs y.val)
    (fun g y e => hTπ g y.val e) ⊤ R hR hHdec W (fun g _ w hw => hWP g w hw) hWR
    (fun y e he => y.property e he)
  have hT0 : T x'.val = 0 :=
    kpNumberField_eq_zero_of_forall_placeCoordinate_eq_one_of_finset D₀ hOpen S
      (fun w _ => (hπ w).isOpenMap) σ hσ (hTc x'.val) (hTs x'.val)
      (fun y hy => key x' hxW y
        (mem_kpPlacesMirabolicPreimage_of_forall_placeCoordinate_eq_one D₀ hy))
  exact hx' (LinearMap.mem_ker.mp (hℓT (LinearMap.mem_ker.mpr hT0)))

/-- The form of `whittakerForm_eq_zero_of_mem_kpPlacesWhittakerKernel` for a smooth representation
`ρ_v` of the whole local cover at `v` and a `ψ_v`-Whittaker functional
(`kpWhittakerFunctionals`) of `ρ_v` that vanishes on the kernel of `T`. -/
theorem kpWhittakerFunctional_eq_zero_of_mem_kpPlacesWhittakerKernel
    (Dv : LocalSplitData (projection σv)) (S : Finset (KTheory.NumberFieldPlace K))
    (hvS : (.inl v : KTheory.NumberFieldPlace K) ∈ S)
    (ψ : AddChar (Adeles K) Circle) (hψc : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (hψ1 : ∃ x, ψ x ≠ 1)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρv : Representation ℂ (σv).Extension V)
    (hsm : letI := Dv.topology; IsSmooth ρv)
    (T : V →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ))
    (hTc : ∀ x, @Continuous _ _ (D₀).adelicTopology _ (T x))
    (hTs : ∀ x γ e, T x (σ γ * e) = T x e) (hTπ : ∀ g x e, T (ρv g x) e = T x (e * jv g))
    (ψv : HarmonicAnalysis.UnitaryAdditiveCharacter (HeightOneSpectrum.adicAbv K v).Completion)
    {ℓ : Module.Dual ℂ V}
    (hℓ : ℓ ∈ kpWhittakerFunctionals σv Dv (kpFinitePlace_natCast_ne_zero v) ψv ρv)
    (hℓT : LinearMap.ker T ≤ LinearMap.ker ℓ) {x : V}
    (hx : x ∈ kpPlacesWhittakerKernel hζ c hc ρ hJ s hs hOpen hπ σ hσ hA S ψ hψc hψK T hTc hTs) :
    ℓ x = 0 := by
  let : TopologicalSpace (σv).Extension := Dv.topology
  exact whittakerForm_eq_zero_of_mem_kpPlacesWhittakerKernel hζ v c hc ρ hJ s hs hOpen hπ σ hσ hA
    Dv S hvS ψ hψc hψK hψ1 (ρv.comp (kpMirabolicPreimage σv).subtype)
    (isSmooth_comp (kpMirabolicPreimage σv).subtype continuous_subtype_val hsm) T hTc hTs
    (fun g x e => hTπ g x e) ψv ℓ (kpMirabolicCover_isWhittakerForm σv Dv _ ψv ρv hℓ) hℓT hx

end Global

end Langlands.KazhdanPatterson
