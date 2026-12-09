import Langlands.Covering.GenuineCuspidalWhittaker.LocalCuspidalPiece
import Langlands.Covering.KazhdanPatterson.AdelicPlaceVanishing
import Langlands.Covering.KazhdanPatterson.KPTwoBlockRadicalAdelicLift
import Langlands.Covering.KazhdanPatterson.KPWhittakerCuspidalPieceStatement
import Langlands.Covering.KazhdanPatterson.BorelWhittakerSpan
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentStatement

/-! # Nonvanishing Whittaker coefficients from a local cuspidal piece

Let `v` be a finite place of a number field `K` and let `T` be a nonzero map from an irreducible
representation `π` of the local cover of `GL_{r+1}(K_v)` to continuous functions on the adelic
cover of Kazhdan and Patterson, left invariant under the rational points and intertwining `π` with
right translation. If `π` has a cuspidal piece on the mirabolic cover
(`KPWhittakerCuspidalPiece`), then some `T x` has a Whittaker coefficient that is not identically
zero. Consequently, if a span of continuous automorphic functions `θ f` is isotypic of type `π`
under right translation through the local cover (`IsRightTranslationIsotypic`), some `θ f` has a
Whittaker coefficient that is not identically zero.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open Langlands.Automorphic.CuspidalWhittaker
open NormalizedTwoCocycle.Extension (projection)
open IsDedekindDomain NumberField GlobalClassFieldTheory.Reciprocity
open Classical

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

section Local

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The lifted unipotent radical of the standard parabolic of block shape `(a, b)`,
`a + b = r + 1`, when both blocks are nonempty; the trivial subgroup when one block is empty. -/
def kpTwoBlockRadicalOfShape {a b : ℕ} (_h : a + b = r + 1) : Subgroup σ.Extension :=
  if ha : 0 < a ∧ a < r + 1 then kpTwoBlockRadical σ D hn a ha.1 ha.2 else ⊥

theorem kpTwoBlockRadicalOfShape_of_pos {a b : ℕ} (h : a + b = r + 1) (ha : 0 < a)
    (hb : 0 < b) :
    kpTwoBlockRadicalOfShape σ D hn h = kpTwoBlockRadical σ D hn a ha (by omega) :=
  dite_eq_left_of_eq_true (eq_true ⟨ha, by omega⟩)

end Local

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

variable [∀ w, TopologicalSpace ((D₀).localCocycle w).Extension]
  [∀ w, IsTopologicalGroup ((D₀).localCocycle w).Extension]
  (hOpen : ∀ᶠ w in Filter.cofinite,
    IsOpen ((D₀).liftedLevel w : Set ((D₀).localCocycle w).Extension))
  (hπ : ∀ w, IsLocalHomeomorph (projection ((D₀).localCocycle w)))
  (σ : RationalGL K (r + 1) →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K (r + 1) γ)
  (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)

/-- Let `π` be an irreducible representation of the local cover at the finite place `v` with a
cuspidal piece on the mirabolic cover, and `T` a nonzero linear map from `π` to continuous
functions on the adelic cover, left invariant under the lift `σ` of the rational points, with
`T (π g x) e = T x (e * j_v g)`. Then for every nontrivial continuous character `ψ` of `𝔸_K`
trivial on `K`, some `T x` has a Whittaker coefficient that is not identically zero. -/
theorem exists_borelWhittakerCoefficient_ne_zero_of_kpWhittakerCuspidalPiece
    (Dv : LocalSplitData (projection σv)) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (σv).Extension V)
    (hirr : ∀ W : Submodule ℂ V, (∀ g, ∀ w ∈ W, π g w ∈ W) → W ≠ ⊥ → W = ⊤)
    (hcusp : KPWhittakerCuspidalPiece σv Dv (kpFinitePlace_natCast_ne_zero v) π)
    (T : V →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ)) (hT : T ≠ 0)
    (hTc : ∀ x, @Continuous _ _ (D₀).adelicTopology _ (T x))
    (hTs : ∀ x γ e, T x (σ γ * e) = T x e)
    (hTπ : ∀ g x e, T (π g x) e = T x (e * jv g))
    (ψ : AddChar (Adeles K) Circle) (hψc : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (hψ1 : ∃ x, ψ x ≠ 1) :
    ∃ x, (letI := (D₀).adelicTopology
      borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ (T x))
        ≠ 0 := by
  let := (D₀).adelicTopology
  have := (D₀).adelic_isTopologicalGroup hOpen
  by_contra hall
  push Not at hall
  set U := kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ
  let L : CompatibleBorelLift U := CompatibleBorelLift.ofSplitting (Nat.pos_of_neZero n)
    (kpNumberFieldAdelicProjection_ker_le_center D₀)
    (fun z hz => kpNumberFieldAdelicProjection_ker_pow D₀ hA z hz)
    (kpNumberFieldAdelicProjection_surjective D₀)
  have hn := kpFinitePlace_natCast_ne_zero (K := K) (n := n) v
  obtain ⟨W, hW0, hWP, hWR⟩ := hcusp
  let H := kpPlaceMirabolicPreimage D₀ (.inl v)
  let R : ∀ {a b : ℕ}, a + b = r + 1 → Subgroup (σv).Extension := fun h =>
    kpTwoBlockRadicalOfShape σv Dv hn h
  have hH : ∀ u, L.toHom u ∈ H := fun u =>
    mem_kpPlaceMirabolicPreimage_of_mem_upperUnipotent D₀ (.inl v)
      ((L.proj u).symm ▸ u.property)
  have hHs : ∀ γ : RationalGL K (r + 1), IsMir r γ.val → σ γ ∈ H := fun γ hγ =>
    mem_kpPlaceMirabolicPreimage_of_isMir D₀ (.inl v) (hσ γ) hγ
  have hR : ∀ {a b : ℕ} (h : a + b = r + 1), 0 < a → 0 < b →
      ∀ u ∈ R h, ∃ Y, jv u = U.lift h (Multiplicative.ofAdd Y) := by
    intro a b h ha hb u hu
    have hab : 0 < a ∧ a < r + 1 := ⟨ha, by omega⟩
    change u ∈ kpTwoBlockRadicalOfShape σv Dv hn h at hu
    rw [kpTwoBlockRadicalOfShape_of_pos σv Dv hn h ha hb] at hu
    exact exists_kpFinitePlaceAdelicEmbedding_eq_of_mem_kpParabolicTriple_U hζ v c hc ρ hJ s hs
      hn ha hab.2 h Dv (U.isUnipotentLift h) hu
  have hHdec : ∀ e ∈ H, ∃ y, (∀ g, y * jv g = jv g * y) ∧
      ∃ g ∈ kpMirabolicPreimage σv, e = y * jv g := by
    intro e he
    obtain ⟨y, g', hy, hg', rfl⟩ :=
      exists_eq_mul_localEmbedding_of_mem_kpPlaceMirabolicPreimage D₀ he
    let eq := WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs
    have hj : ∀ g, jv g = (D₀).localEmbedding (.inl v) (eq.symm g) := fun _ => rfl
    refine ⟨y, fun g => ?_, eq g', ?_, ?_⟩
    · rw [hj]
      exact (D₀).mul_localEmbedding_comm_of_placeCoordinate_eq_one hy _
    · change ((eq g').right) ∈ GeneralLinear.mirabolic r _
      rw [WeilHilbertSymbol.kpFinitePlaceCoverEquiv_right]
      exact hg'
    · rw [hj, MulEquiv.symm_apply_apply]
  have hWR' : ∀ {a b : ℕ} (h : a + b = r + 1), 0 < a → 0 < b →
      W ≤ Submodule.span ℂ {x | ∃ u ∈ R h, ∃ w ∈ W, x = π u w - w} := by
    intro a b h ha hb
    change W ≤ Submodule.span ℂ {x | ∃ u ∈ kpTwoBlockRadicalOfShape σv Dv hn h, ∃ w ∈ W,
      x = π u w - w}
    rw [kpTwoBlockRadicalOfShape_of_pos σv Dv hn h ha hb]
    exact hWR a ha (by omega)
  have key := CompatibleBorelLift.eq_zero_of_cuspidalPiece (j := jv) (ρ := π) (T := T) L hH hHs
    ψ hψc hψK hψ1 hTc hTs hTπ (kpMirabolicPreimage σv) R hR hHdec W hWP hWR'
    (fun x e _ => by rw [hall x]; rfl)
  have hTW : ∀ w ∈ W, T w = 0 := fun w hw =>
    kpNumberField_eq_zero_of_forall_placeCoordinate_eq_one D₀ hOpen (.inl v)
      (hπ (.inl v)).isOpenMap σ hσ (hTc w) (hTs w)
      (fun y hy => key w hw y (mem_kpPlaceMirabolicPreimage_of_placeCoordinate_eq_one D₀ hy))
  have hker : LinearMap.ker T = ⊤ := by
    refine hirr _ (fun g x hx => ?_) ?_
    · rw [LinearMap.mem_ker] at hx ⊢
      funext e
      rw [hTπ, hx]
      rfl
    · intro hbot
      apply hW0
      rw [eq_bot_iff, ← hbot]
      exact fun w hw => LinearMap.mem_ker.mpr (hTW w hw)
  exact hT (LinearMap.ker_eq_top.mp hker)

/-- Let `θ f` (`f ∈ S`) be continuous functions on the adelic cover, left invariant under the lift
`σ` of the rational points, and let `π` be an irreducible representation of the local cover at the
finite place `v` with a cuspidal piece on the mirabolic cover. If the span of the `θ f`, with the
local cover acting by right translation through `j_v`, is isotypic of type `π`, then for every
nontrivial continuous character `ψ` of `𝔸_K` trivial on `K` some `θ f` has a Whittaker coefficient
that is not identically zero. -/
theorem exists_borelWhittakerCoefficient_ne_zero_of_isRightTranslationIsotypic
    (Dv : LocalSplitData (projection σv)) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (σv).Extension V)
    (hirr : ∀ W : Submodule ℂ V, (∀ g, ∀ w ∈ W, π g w ∈ W) → W ≠ ⊥ → W = ⊤)
    (hcusp : KPWhittakerCuspidalPiece σv Dv (kpFinitePlace_natCast_ne_zero v) π)
    (S : Set ((D₀).cocycle.Extension → ℂ))
    (θ : ((D₀).cocycle.Extension → ℂ) → (D₀).cocycle.Extension → ℂ)
    (hθc : ∀ f ∈ S, @Continuous _ _ (D₀).adelicTopology _ (θ f))
    (hθs : ∀ f ∈ S, ∀ γ e, θ f (σ γ * e) = θ f e)
    (hiso : IsRightTranslationIsotypic π jv (Submodule.span ℂ (θ '' S)))
    (ψ : AddChar (Adeles K) Circle) (hψc : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (hψ1 : ∃ x, ψ x ≠ 1) :
    ∃ f ∈ S, (letI := (D₀).adelicTopology
      borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ (θ f))
        ≠ 0 := by
  let := (D₀).adelicTopology
  have := (D₀).adelic_isTopologicalGroup hOpen
  set U := kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ
  obtain ⟨⟨T, ⟨hTmem, hTeq⟩, hT0⟩, -⟩ := hiso
  have hSsub : θ '' S ⊆ continuousRationalInvariantFunctions σ := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨hθc f hf, hθs f hf⟩
  have hspan : Submodule.span ℂ (θ '' S) ≤ continuousRationalInvariantFunctions σ :=
    Submodule.span_le.mpr hSsub
  have hTπ : ∀ g x e, T (π g x) e = T x (e * jv g) := fun g x e => by
    rw [hTeq g x]
    rfl
  obtain ⟨x, hx⟩ := exists_borelWhittakerCoefficient_ne_zero_of_kpWhittakerCuspidalPiece hζ v c
    hc ρ hJ s hs hOpen hπ σ hσ hA Dv π hirr hcusp T hT0 (fun x => (hspan (hTmem x)).1)
    (fun x => (hspan (hTmem x)).2) hTπ ψ hψc hψK hψ1
  by_contra hall
  push Not at hall
  have hn0 := Nat.pos_of_neZero n
  have hcent := kpNumberFieldAdelicProjection_ker_le_center D₀
  have hpow : ∀ z ∈ (kpNumberFieldAdelicProjection D₀).ker, z ^ n = 1 :=
    fun z hz => kpNumberFieldAdelicProjection_ker_pow D₀ hA z hz
  have hsurj := kpNumberFieldAdelicProjection_surjective D₀
  exact hx (borelWhittakerCoefficient_eq_zero_of_mem_span U
    (borelUnipotentSplitting hcent hpow hn0 hsurj).val
    (continuous_borelUnipotentSplitting hn0 hcent hpow hsurj
      (kpNumberFieldAdelicProjection_isLocalHomeomorph D₀ hOpen hπ))
    (isCompatibleBorelLift_splitting U hn0 hcent hpow hsurj)
    (borelUnipotentSplitting_rational hn0 hcent hpow U hsurj) ψ hψc hψK hSsub
    (by
      rintro _ ⟨f, hf, rfl⟩
      exact hall f hf)
    (hTmem x))

end Langlands.KazhdanPatterson
