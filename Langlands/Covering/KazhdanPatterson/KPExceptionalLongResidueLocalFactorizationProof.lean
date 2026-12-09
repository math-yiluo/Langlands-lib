import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueIntertwinerKernel
import Langlands.Covering.KazhdanPatterson.KPPlaceSplitIntertwiners
import Langlands.Covering.KazhdanPatterson.KPStarCharacterExistence
import Langlands.Covering.KazhdanPatterson.KPFactorizableSectionsProof
import Langlands.Covering.KazhdanPatterson.KPAdelicLocalCenter
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesCentralCharacterIso
import Langlands.Covering.KazhdanPatterson.KPIntertwinerNonvanishing
import Langlands.Covering.KazhdanPatterson.KPRootPowerCharacter

/-!
# Proof of the local factorization of the normalized long intertwining operator

This module proves `KPExceptionalLongResidueLocalFactorizationStatement`
(`kpExceptionalLongResidueLocalFactorizationStatement_holds`): at a finite place `v`, the
sections `𝓕₀(ω)` of the Eisenstein series of an exceptional character lie in the span of the
ranges of the linear maps `T : V(P) → 𝓕₀(ω)` that intertwine the principal series `V(P)` with
right translation through `j_v` and satisfy `Ĩ (T x) = 0` whenever the long intertwining integral
`I` kills `x` (Kazhdan and Patterson, *Metaplectic forms*, §II.1, p. 114).

The proof has two halves.

* **Every local intertwining map satisfies the kernel condition**
  (`kpLongResidue_eq_zero_of_hasKPIntertwiningIntegral`). For `r ≠ 0` the long intertwining
  integral of a Haar measure is nonzero (`HasKPIntertwiningIntegral.ne_zero_of_rank_ne_zero`) and
  `kpLongResidue_eq_zero_of_kpIntertwiningIntegral_eq_zero` applies; for `r = 0` the integral is a
  positive multiple of a translation of the scalar values, so `I` is injective
  (`HasKPIntertwiningIntegral.eq_zero_of_rank_eq_zero`) and `Ĩ 0 = 0`.
* **`𝓕₀(ω)` is spanned by the images of local intertwining maps**
  (`exists_sum_kpEisensteinSections`, `kpEisensteinSections_le_iSup_range`). For `f ≠ 0` choose a
  family `H` of local maximal commutative subgroups of the torus preimages containing the lifted
  integral tori (`exists_isKPLocalMaximalAbelianFamily`), a quasicharacter `ω_*` of the restricted
  product `H̃_{*,𝔸}` as in `IsKPStarCharacter` (`exists_isKPStarCharacter`), and an invariant
  probability measure on the quotient of `H̃_{*,𝔸}` (`kpAdelicStoneVonNeumann`); the averaging
  isomorphism `𝓕₀(ω) ≅ 𝓕_*(ω_*)` of `kpFactorizableSectionsStatement_holds` commutes with right
  translations (`exists_kpStarRealization`). In `𝓕_*(ω_*)` every function is a finite sum of values
  of intertwining maps from the principal series of the inducing data attached to `H` and `ω_*`
  at `v` (`RestrictedProductCocycleData.exists_sum_rightTranslationIntertwiners`), which has the
  same central character as `P` and is therefore isomorphic to `V(P)`
  (`KPPrincipalSeriesCharacter.nonempty_principalSeries_iso`). Transporting back
  (`exists_sum_rightTranslationIntertwiners_transport`) gives the expansion in `𝓕₀(ω)`.

The facts about the local cover at `v` used to build the inducing data (identification of the
torus preimages, of the unipotent radicals and of the half moduli, the coefficient condition and
the inclusion of the centre of the covered torus in `H̃_{n,𝔸} Z̃_𝔸`) are proved here as well.
-/
noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open GeneralLinear (BlockShape permutation)
open GeneralLinear.BlockShape (singletons singletonLevi singletonLeviUnits)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Manifold NNReal commutatorElement

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

section Torus

variable {L A : Type*} [Field L] [CommGroup A] {r : ℕ}

/-- An element of a cover of `GL_r(L)` lies in the preimage of the diagonal torus exactly when its
image is a diagonal matrix. -/
theorem mem_leviPreimage_singletons_iff (σ : CentralTwoCocycle (GeneralLinear r L) A)
    (x : σ.Extension) :
    x ∈ leviPreimage (singletons r) σ ↔
      x.right ∈ (GroupScheme.GeneralLinear.diagonalMatrixUnits L).range := by
  have hdiag (t : Fin r → Lˣ) : GroupScheme.GeneralLinear.diagonalMatrixUnits L t = diagonalUnits t :=
    Units.ext rfl
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨singletonLeviUnits L m, ?_⟩
    rw [hdiag, ← leviEmbedding_singletonLevi_eq_diagonalUnits,
      GeneralLinear.BlockShape.singletonLevi_singletonLeviUnits]
    exact hm
  · rintro ⟨t, ht⟩
    exact ⟨singletonLevi L t, (leviEmbedding_singletonLevi_eq_diagonalUnits t).trans
      ((hdiag t).symm.trans ht)⟩

end Torus

section Transport

variable {G X V V' : Type*} [Group G] [Group X] [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
  [Module ℂ V'] {ρ : Representation ℂ G V} {ρ' : Representation ℂ G V'} (j : G →* X)
  {W₀ W : Submodule ℂ (X → ℂ)}

/-- **Transport of finite expansions.** Let `e : W₀ ≃ W` be a linear isomorphism of spaces of
functions on `X` commuting with right translation by `j(g)`, and `ι` an equivalence of
representations `ρ ≃ ρ'`. If `e f` is a finite sum `∑ T'_y (x'_y)` of values of linear maps
`T'_y` intertwining `ρ'` with right translation through `j` and with values in `W`, then `f` is a
finite sum of values of the maps `e⁻¹ ∘ T'_y ∘ ι`, which intertwine `ρ` with right translation
through `j` and have values in `W₀`. -/
theorem exists_sum_rightTranslationIntertwiners_transport (ι : ρ.Equiv ρ') (e : W₀ ≃ₗ[ℂ] W)
    (hW₀ : ∀ F ∈ W₀, ∀ g, Whittaker.rightTranslation ℂ X (j g) F ∈ W₀)
    (he : ∀ (F : W₀) (g : G) (hF : Whittaker.rightTranslation ℂ X (j g) (F : X → ℂ) ∈ W₀),
      (e ⟨_, hF⟩ : X → ℂ) = Whittaker.rightTranslation ℂ X (j g) (e F))
    {I : Type*} (Y : Finset I) (T' : I → (V' →ₗ[ℂ] (X → ℂ))) (x' : I → V')
    (hT' : ∀ y, T' y ∈ rightTranslationIntertwiners ρ' j W) (f : W₀)
    (hsum : (e f : X → ℂ) = ∑ y ∈ Y, T' y (x' y)) :
    ∃ (T : I → (V →ₗ[ℂ] (X → ℂ))) (x : I → V),
      (∀ y, T y ∈ rightTranslationIntertwiners ρ j W₀) ∧ (f : X → ℂ) = ∑ y ∈ Y, T y (x y) := by
  let Tc (y : I) : V' →ₗ[ℂ] W := LinearMap.codRestrict W (T' y) (hT' y).1
  let T (y : I) : V →ₗ[ℂ] (X → ℂ) :=
    W₀.subtype ∘ₗ (e.symm.toLinearMap ∘ₗ (Tc y ∘ₗ ι.toLinearEquiv.toLinearMap))
  have hsymm : ∀ (F : W) (g : G) (hF : Whittaker.rightTranslation ℂ X (j g) (F : X → ℂ) ∈ W),
      (e.symm ⟨_, hF⟩ : X → ℂ) = Whittaker.rightTranslation ℂ X (j g) (e.symm F) := by
    intro F g hF
    have hmem := hW₀ _ (e.symm F).2 g
    have h1 := he (e.symm F) g hmem
    rw [LinearEquiv.apply_symm_apply] at h1
    have h2 : e ⟨_, hmem⟩ = ⟨_, hF⟩ := Subtype.ext h1
    rw [← h2, LinearEquiv.symm_apply_apply]
  refine ⟨T, fun y => ι.toLinearEquiv.symm (x' y), fun y => ⟨fun x => (e.symm _).2, fun g x => ?_⟩,
    ?_⟩
  · have hι : ι.toLinearEquiv (ρ g x) = ρ' g (ι.toLinearEquiv x) :=
      Representation.IntertwiningMap.isIntertwining ρ ρ' ι.toIntertwiningMap g x
    have hTc : Tc y (ρ' g (ι.toLinearEquiv x)) =
        ⟨Whittaker.rightTranslation ℂ X (j g) (T' y (ι.toLinearEquiv x)), by
          rw [← (hT' y).2 g]
          exact (hT' y).1 _⟩ :=
      Subtype.ext ((hT' y).2 g _)
    change (e.symm (Tc y (ι.toLinearEquiv (ρ g x))) : X → ℂ) =
      Whittaker.rightTranslation ℂ X (j g) (e.symm (Tc y (ι.toLinearEquiv x)) : X → ℂ)
    rw [hι, hTc]
    exact hsymm (Tc y (ι.toLinearEquiv x)) g _
  · have hsum' : ∑ y ∈ Y, Tc y (x' y) = e f :=
      Subtype.ext (by rw [Submodule.coe_sum]; exact hsum.symm)
    calc (f : X → ℂ) = (e.symm (e f) : X → ℂ) := by rw [LinearEquiv.symm_apply_apply]
      _ = (e.symm (∑ y ∈ Y, Tc y (x' y)) : X → ℂ) := by rw [hsum']
      _ = ∑ y ∈ Y, T y (ι.toLinearEquiv.symm (x' y)) := by
        rw [map_sum, Submodule.coe_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        change _ = (e.symm (Tc y (ι.toLinearEquiv (ι.toLinearEquiv.symm (x' y)))) : X → ℂ)
        rw [LinearEquiv.apply_symm_apply]

/-- A finite sum of elements of a submodule lies in it (stated for an equation `f = ∑ g y`). -/
theorem mem_of_eq_sum_of_forall_mem {R M I : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {p : Submodule R M} {f : M} {Y : Finset I} {g : I → M} (h : f = ∑ y ∈ Y, g y)
    (hg : ∀ y, g y ∈ p) : f ∈ p :=
  h ▸ Submodule.sum_mem _ fun y _ => hg y

/-- An element equal to zero lies in every submodule. -/
theorem mem_of_eq_zero {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {p : Submodule R M} {f : M} (h : f = 0) : f ∈ p :=
  h ▸ p.zero_mem

end Transport

section RankZero

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [NeZero n] {σ : CentralTwoCocycle (GeneralLinear 0 F) (rootsOfUnity n F)}

/-- For `GL_0` the covered torus is killed by `n`, so its half modulus is trivial. -/
theorem kpBorelHalfModulus_eq_one_of_rank_zero (D : LocalSplitData (projection σ))
    (hn : (n : F) ≠ 0) (a : leviPreimage (singletons 0) σ) : kpBorelHalfModulus D hn a = 1 := by
  have hpow : a ^ n = 1 := by
    apply Subtype.ext
    rw [SubgroupClass.coe_pow, OneMemClass.coe_one]
    have ha : (a : σ.Extension) = inl σ (a : σ.Extension).left :=
      NormalizedTwoCocycle.Extension.ext rfl (Subsingleton.elim _ _)
    rw [ha, ← map_pow, ← map_one (inl σ)]
    congr 1
    exact Subtype.ext ((mem_rootsOfUnity n _).mp ((a : σ.Extension).left).property)
  have h1 : kpBorelHalfModulus D hn a ^ n = 1 := by rw [← map_pow, hpow, map_one]
  let _ := D.topology
  let _ := D.isTopologicalGroup
  let _ : LocallyCompactSpace (GeneralLinear 0 F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F 0
  let _ := D.locallyCompactSpace
  have hv : ((kpBorelHalfModulus D hn a : ℂˣ) : ℂ) =
      ((NNReal.sqrt ((kpParabolicTriple σ D hn (singletons 0)).modulus a : ℝ≥0) : ℝ) : ℂ) :=
    ClosedSemidirect.Triple.halfModulus_apply _ _
  set x : ℝ := (NNReal.sqrt ((kpParabolicTriple σ D hn (singletons 0)).modulus a : ℝ≥0) : ℝ)
  have hx : x ^ n = 1 := by
    have h2 := congrArg (fun u : ℂˣ => (u : ℂ)) h1
    simp only [Units.val_pow_eq_pow_val, hv, Units.val_one] at h2
    exact_mod_cast h2
  have hx1 : x = 1 := (pow_eq_one_iff_of_nonneg (NNReal.coe_nonneg _) (NeZero.ne n)).mp hx
  apply Units.ext
  rw [hv, hx1, Units.val_one, Complex.ofReal_one]

end RankZero

section IntertwinerRank

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

/-- For `r ≠ 0`, an absolutely convergent standard intertwining integral for a Haar measure is a
nonzero operator (`HasKPIntertwiningIntegral.ne_zero`). -/
theorem HasKPIntertwiningIntegral.ne_zero_of_rank_ne_zero {P : KPPrincipalSeriesCharacter σ D ε}
    {w : Equiv.Perm (Fin r)} {g : σ.Extension}
    {hg : projection σ g = GeneralLinear.permutation r F w}
    {μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)}
    (hμ : letI := D.topology; letI := kpIntertwiningBorel σ D hn g; μ.IsHaarMeasure)
    {I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg)}
    (hI : HasKPIntertwiningIntegral hn P hg μ I) (hr : r ≠ 0) : I ≠ 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  exact HasKPIntertwiningIntegral.ne_zero hn hμ hI

/-- For `r = 0` the lifted unipotent radical is trivial, so the standard intertwining integral is a
positive multiple of a translation of the scalar values, and the operator is injective. -/
theorem HasKPIntertwiningIntegral.eq_zero_of_rank_eq_zero {P : KPPrincipalSeriesCharacter σ D ε}
    {w : Equiv.Perm (Fin r)} {g : σ.Extension}
    {hg : projection σ g = GeneralLinear.permutation r F w}
    {μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)}
    (hμ : letI := D.topology; letI := kpIntertwiningBorel σ D hn g; μ.IsHaarMeasure)
    {I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg)}
    (hI : HasKPIntertwiningIntegral hn P hg μ I) (hr : r = 0)
    (f : letI := D.topology; (P.principalSeries hn).obj) (hf : I f = 0) : f = 0 := by
  subst hr
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : MeasurableSpace (kpIntertwiningSubgroup σ D hn g) := kpIntertwiningBorel σ D hn g
  have hU : ∀ a : kpIntertwiningSubgroup σ D hn g, a = 1 := by
    intro a
    have ha : (a : σ.Extension) ∈
        (kpRadicalSection σ hn (BlockShape.singletons 0)).range := a.2.1
    obtain ⟨b, hb⟩ := ha
    apply Subtype.ext
    rw [← hb, Subsingleton.elim b 1, map_one]
    rfl
  let _ : Unique (kpIntertwiningSubgroup σ D hn g) := ⟨⟨1⟩, hU⟩
  have hμ0 : μ Set.univ ≠ 0 := isOpen_univ.measure_ne_zero μ Set.univ_nonempty
  have hμt : μ Set.univ ≠ ⊤ := (Set.finite_univ.isCompact.measure_lt_top).ne
  have hμr : μ.real Set.univ ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hμ0, hμt⟩
  apply P.scalarValue_injective hn
  funext y
  have h := (hI f (g * y)).2
  rw [hf, KPPrincipalSeriesCharacter.scalarValue_zero, integral_unique] at h
  have h1 : ((default : kpIntertwiningSubgroup σ D hn g) : σ.Extension) = 1 := by
    rw [hU default]
    rfl
  rw [h1, mul_one, inv_mul_cancel_left, Complex.real_smul] at h
  rw [KPPrincipalSeriesCharacter.scalarValue_zero]
  exact ((mul_eq_zero.mp h.symm).resolve_left (Complex.ofReal_ne_zero.mpr hμr))

end IntertwinerRank

section FinitePlace

open scoped Classical

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1))
    (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "σv" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ

set_option hygiene false in
local notation "Φv" => WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "jv" => WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion

set_option hygiene false in
local notation "hA₀" =>
  (fun a : rootsOfUnity n K => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))

include hcoeff in
/-- `H̃_{n,𝔸} Z̃_𝔸` is central in `H̃_𝔸` for the cover of Kazhdan and Patterson. -/
theorem kpPowerCenterPreimage_commute_of_hcoeff :
    ∀ m ∈ kpPowerCenterPreimage D₀ c, ∀ x ∈ kpAdelicTorusPreimage D₀, m * x = x * m := by
  have hskew (a b : _root_.IdeleGroup K) :
      (ideleHilbertPairing hζ)⁻¹ b a = ((ideleHilbertPairing hζ)⁻¹ a b)⁻¹ := by
    simp only [MonoidHom.inv_apply, ideleHilbertPairing_swap hζ a b]
  intro a ha b hb
  refine kpPowerCenterPreimage_central D₀ c (ideleHilbertPairing hζ)⁻¹ hskew hA₀ ?_ ha hb
  intro x y t w hx hy
  exact kpIdelicDiagonal_commute_iff hζ c D₀ hc ρ s
    (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ) (ideleHilbertPairing hζ)⁻¹
    (Or.inr ⟨rfl, rfl⟩) (fun _ => rfl) hcoeff hx hy

variable (v : HeightOneSpectrum (𝓞 K))

/-- The local cover equivalence at `v` identifies the torus preimages. -/
theorem mem_kpLocalTorusPreimage_iff_kpFinitePlaceCoverEquiv
    (x : ((D₀).localCocycle (.inl v)).Extension) :
    x ∈ kpLocalTorusPreimage D₀ (.inl v) ↔ Φv x ∈ leviPreimage (singletons r) σv :=
  (mem_leviPreimage_singletons_iff σv (Φv x)).trans (by
    rw [WeilHilbertSymbol.kpFinitePlaceCoverEquiv_right]
    rfl) |>.symm

/-- The local cover equivalence at `v` carries the canonical lift of the upper unipotent group into
the lifted unipotent radical of the covered Borel subgroup. Both are homomorphic sections over the
upper unipotent group, which are unique. -/
theorem kpFinitePlaceCoverEquiv_mem_kpBorelRadical (Dv : LocalSplitData (projection σv))
    {y : ((D₀).localCocycle (.inl v)).Extension}
    (hy : y ∈ kpLocalLiftedUnipotent D₀ hA₀ (.inl v)) :
    Φv y ∈ kpBorelRadical Dv (kpFinitePlace_natCast_ne_zero v) := by
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := hA₀
  obtain ⟨u, rfl⟩ := hy
  let q := projection ((D₀).localCocycle (.inl v))
  have hF : (n : KTheory.placeCompletion K (.inl v)) ≠ 0 := kpFinitePlace_natCast_ne_zero v
  let inst := blockUnipotentSplitting (BlockShape.singletons r) n hF q
    (NormalizedTwoCocycle.Extension.projection_surjective _)
    ((D₀).localCocycle (.inl v)).ker_projection_le_center
    (((D₀).localCocycle (.inl v)).ker_projection_pow n hA)
  let s₁ : {s : (BlockShape.singletons r).unipotentSubgroup (KTheory.placeCompletion K (.inl v)) →*
      ((D₀).localCocycle (.inl v)).Extension // ∀ a, q (s a) = a.val} :=
    ⟨(Φv).symm.toMonoidHom.comp
        (kpRadicalSection σv (kpFinitePlace_natCast_ne_zero v) (BlockShape.singletons r)),
      fun a => by
        change ((Φv).symm _).right = _
        rw [kpFinitePlaceCoverEquiv_symm_right]
        exact projection_kpRadicalSection σv (kpFinitePlace_natCast_ne_zero v) _ a⟩
  let s₂ : {s : (BlockShape.singletons r).unipotentSubgroup (KTheory.placeCompletion K (.inl v)) →*
      ((D₀).localCocycle (.inl v)).Extension // ∀ a, q (s a) = a.val} :=
    ⟨(kpLocalUpperUnipotentLift D₀ hA (.inl v)).comp (Subgroup.inclusion
        ((BlockShape.singletons r).unipotentSubgroup_le_upperUnipotent
          (F := KTheory.placeCompletion K (.inl v)))),
      fun a => projection_kpLocalUpperUnipotentLift D₀ hA (.inl v) _⟩
  have key : s₁ = s₂ := (inst.uniq s₁).trans (inst.uniq s₂).symm
  let a : (BlockShape.singletons r).unipotentSubgroup (KTheory.placeCompletion K (.inl v)) :=
    ⟨u.val, by rw [GeneralLinear.BlockShape.singletons_unipotentSubgroup]; exact u.2⟩
  have h := congrArg (fun s => s.val a) key
  change (Φv).symm (kpRadicalSection σv (kpFinitePlace_natCast_ne_zero v) _ a) =
    kpLocalUpperUnipotentLift D₀ hA (.inl v) _ at h
  refine ⟨a, ?_⟩
  change kpRadicalSection σv (kpFinitePlace_natCast_ne_zero v) _ a = Φv (kpLocalUpperUnipotentLift D₀ hA _ u)
  rw [← (show (Subgroup.inclusion ((BlockShape.singletons r).unipotentSubgroup_le_upperUnipotent
      (F := KTheory.placeCompletion K (.inl v))) a) = u from Subtype.ext rfl), ← h,
    MulEquiv.apply_symm_apply]

/-- **The local and the global half modulus agree.** At an element `a` of the covered torus at
`v`, the half modulus of the covered Borel subgroup of the local cover equals the half modulus of
the adelic Borel subgroup at `j_v(a)`. For `r ≠ 0` both are `∏ i, |t i| ^ ρ i` over `diag(t)`; for
`r = 0` the covered torus is killed by `n` and both are `1`. -/
theorem kpBorelHalfModulus_eq_borelHalfModulus (Dv : LocalSplitData (projection σv))
    (a : leviPreimage (singletons r) σv)
    (h : jv (a : (σv).Extension) ∈ borelPreimage (kpNumberFieldAdelicProjection D₀)) :
    (kpBorelHalfModulus Dv (kpFinitePlace_natCast_ne_zero v) a : ℂ) =
      (borelHalfModulus (kpNumberFieldAdelicProjection D₀) ⟨_, h⟩ : ℂ) := by
  refine Exists.elim ((mem_leviPreimage_singletons_iff σv a.val).mp a.2) fun t ht => ?_
  have hdiag : ((projection σv a.val : GeneralLinear r Fv) : Matrix (Fin r) (Fin r) Fv) =
      Matrix.diagonal fun i => (t i : Fv) := by
    change ((a.val.right : GeneralLinear r Fv) : Matrix (Fin r) (Fin r) Fv) = _
    rw [← ht]
    rfl
  refine Eq.trans ?_ (borelHalfModulus_kpFinitePlaceAdelicEmbedding_of_diagonal hζ c hc ρ hJ s hs v
    a.val t hdiag h).symm
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    rw [kpBorelHalfModulus_eq_one_of_rank_zero, Units.val_one, Fin.prod_univ_zero,
      Complex.ofReal_one]
  · have hinv := kpParabolicTriple_inverseHalfModulus_of_diagonal hr.ne' Dv
      (kpFinitePlace_natCast_ne_zero v) a t hdiag
    exact inv_injective ((Units.val_inv_eq_inv_val
      (kpBorelHalfModulus Dv (kpFinitePlace_natCast_ne_zero v) a)).symm.trans hinv)

/-- The inclusion of the local cover at `v` carries the coefficients of the cover of the local
theory to the coefficients of the adelic cover, through the identification of the roots of unity. -/
theorem localEmbedding_kpFinitePlaceCoverEquiv_symm_inl (a : rootsOfUnity n Fv) :
    (D₀).localEmbedding (.inl v) ((Φv).symm (inl σv a)) =
      inl (D₀).cocycle ((kpFinitePlaceCoefficientEquiv hζ v).symm a) := by
  have h : (Φv).symm (inl σv a) =
      inl _ ((kpFinitePlaceCoefficientEquiv hζ v).symm a) := by
    rw [MulEquiv.symm_apply_eq, WeilHilbertSymbol.kpFinitePlaceCoverEquiv_inl, MulEquiv.apply_symm_apply]
  rw [h, RestrictedProductCocycleData.localEmbedding_inl]

include hcoeff in
/-- `j_v` carries the centre of the covered torus at `v` into `H̃_{n,𝔸} Z̃_𝔸`. -/
theorem kpFinitePlaceAdelicEmbedding_center_mem_kpPowerCenterPreimage
    (z : Subgroup.center (leviPreimage (singletons r) σv)) :
    jv z.1.1 ∈ kpPowerCenterPreimage D₀ c := by
  let e := WeilHilbertSymbol.kpNumberFieldLocalBruhatEquiv hζ c hc ρ hJ s hs (.inl v)
  have he (w : ((D₀).localCocycle (.inl v)).Extension) : (e w).right = w.right :=
    kpLevelNormalizedBruhatEquiv_right (hc (.inl v)) (ρ (.inl v)) (s (.inl v))
      (kpFinitePlace_natCast_ne_zero v) hA₀ (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ (.inl v))
      c w
  have he' (w) : (e.symm w).right = w.right := by
    rw [← he (e.symm w), MulEquiv.apply_symm_apply]
  have hmem : e ((Φv).symm z.1.1) ∈ leviPreimage (singletons r)
      (WeilHilbertSymbol.kpNumberFieldLocalBruhatCocycle hζ c hc ρ (.inl v)) := by
    rw [mem_leviPreimage_singletons_iff, he, kpFinitePlaceCoverEquiv_symm_right]
    exact (mem_leviPreimage_singletons_iff σv _).mp z.1.2
  have hcent : (⟨_, hmem⟩ : leviPreimage (singletons r)
      (WeilHilbertSymbol.kpNumberFieldLocalBruhatCocycle hζ c hc ρ (.inl v))) ∈
        Subgroup.center _ := by
    rw [Subgroup.mem_center_iff]
    intro y
    have hy : Φv (e.symm y.1) ∈ leviPreimage (singletons r) σv := by
      rw [mem_leviPreimage_singletons_iff, WeilHilbertSymbol.kpFinitePlaceCoverEquiv_right, he']
      exact (mem_leviPreimage_singletons_iff _ _).mp y.2
    have h1 := Subgroup.mem_center_iff.mp z.2 ⟨_, hy⟩
    have h2 := congrArg (fun x : leviPreimage (singletons r) σv => e ((Φv).symm x.1)) h1
    simp only [Subgroup.coe_mul, map_mul, MulEquiv.symm_apply_apply, MulEquiv.apply_symm_apply] at h2
    exact Subtype.ext h2
  have hrad := WeilHilbertSymbol.kpNumberFieldPlacePairing_radical_inl hζ v
  have hz := (WeilHilbertSymbol.kpNumberFieldLocalCenterToAdelic hζ c hc ρ hJ s hs hcoeff (.inl v)
    hrad ⟨_, hcent⟩).2
  have hval : (((WeilHilbertSymbol.kpNumberFieldLocalCenterToAdelic hζ c hc ρ hJ s hs hcoeff
      (.inl v) hrad ⟨_, hcent⟩ : kpPowerCenterPreimage D₀ c)) : (D₀).cocycle.Extension) =
      jv z.1.1 := by
    change (D₀).localEmbedding (.inl v) (e.symm (e ((Φv).symm z.1.1))) = _
    rw [MulEquiv.symm_apply_apply]
    rfl
  exact hval ▸ hz

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]

/-- The coefficient condition for the inducing data at `v` attached to a star character. -/
theorem starCharacter_localEmbedding_inl {ε : rootsOfUnity n K →* ℂˣ} (hε : Function.Injective ε)
    {σ : RationalGL K r →* (D₀).cocycle.Extension} {ω : kpPowerCenterPreimage D₀ c →* ℂˣ}
    (hω : IsKPEisensteinCharacter D₀ c σ ε ω) {Hs : Subgroup (D₀).cocycle.Extension}
    {hc' : kpPowerCenterPreimage D₀ c ≤ Hs} {ω' : Hs →* ℂˣ}
    (hω' : IsKPStarCharacter D₀ c σ Hs hc' ω ω') (a : rootsOfUnity n Fv)
    (h : (D₀).localEmbedding (.inl v) ((Φv).symm (inl σv a)) ∈ Hs) :
    ω' ⟨_, h⟩ = (kpFinitePlaceCoefficientCharacter hζ v ε hε).val a := by
  have he := localEmbedding_kpFinitePlaceCoverEquiv_symm_inl hζ c hc ρ hJ s hs v a
  have hm := inl_mem_kpPowerCenterPreimage D₀ c ((kpFinitePlaceCoefficientEquiv hζ v).symm a)
  have h1 : (⟨_, h⟩ : Hs) = ⟨_, hc' hm⟩ := Subtype.ext he
  rw [h1, hω'.2.1 ⟨_, hm⟩, hω.2.1]
  rfl

variable (hTor : Function.Injective (typeATorusQuotientProjection r K))
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
  {ε : rootsOfUnity n K →* ℂˣ} (hε : Function.Injective ε)

set_option hygiene false in
local notation "σR" => WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor

set_option hygiene false in
local notation "hσR" =>
  WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor

set_option hygiene false in
local notation "𝓕₀" => kpEisensteinSections D₀ c σR hOpen hπ hA₀ hσR

include hcoeff hε in
/-- **The data of the realization through `H̃_{*,𝔸}`.** For a nonzero `f ∈ 𝓕₀(ω)` there are a
family `H` of local maximal commutative subgroups whose restricted product `H̃_{*,𝔸}` contains
`H̃_{n,𝔸} Z̃_𝔸`, a quasicharacter `ω_*` of `H̃_{*,𝔸}` as in `IsKPStarCharacter`, and a linear
isomorphism from `𝓕₀(ω)` onto `𝓕_*(ω_*)` commuting with right translations. -/
theorem exists_kpStarRealization {ω : kpPowerCenterPreimage D₀ c →* ℂˣ}
    (hω : IsKPEisensteinCharacter D₀ c σR ε ω) {f : (D₀).cocycle.Extension → ℂ}
    (hf : f ∈ 𝓕₀ ω) (hf0 : f ≠ 0) :
    letI := (D₀).adelicTopology
    ∃ (H : ∀ w, Subgroup ((D₀).localCocycle w).Extension) (hH : IsKPLocalMaximalAbelianFamily D₀ H)
      (hc' : kpPowerCenterPreimage D₀ c ≤ kpAdelicLocalProduct D₀ H)
      (ω' : kpAdelicLocalProduct D₀ H →* ℂˣ),
      IsKPStarCharacter D₀ c σR (kpAdelicLocalProduct D₀ H) hc' ω ω' ∧
      ∃ e : 𝓕₀ ω ≃ₗ[ℂ] borelInducedFunctions (kpNumberFieldAdelicProjection D₀)
          (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σR hA₀ hσR) (kpAdelicLocalProduct D₀ H)
          ((kpAdelicLocalProduct_le_kpAdelicTorusPreimage D₀ H hH.1).trans
            (kpAdelicTorusPreimage_le_borelPreimage D₀)) ω',
        ∀ (F : 𝓕₀ ω) (h : (D₀).cocycle.Extension)
          (hF : Whittaker.rightTranslation ℂ (D₀).cocycle.Extension h (F : (D₀).cocycle.Extension → ℂ) ∈
            𝓕₀ ω),
          (e ⟨_, hF⟩ : (D₀).cocycle.Extension → ℂ) =
            Whittaker.rightTranslation ℂ (D₀).cocycle.Extension h (e F) := by
  let _ := (D₀).adelicTopology
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.mp hf0
  have hcent := kpPowerCenterPreimage_commute_of_hcoeff hζ c hc ρ hJ s hs hcoeff
  obtain ⟨H, hH, -⟩ := exists_isKPLocalMaximalAbelianFamily (K := K) (n := n) (r := r) D₀
  have hc' := kpPowerCenterPreimage_le_kpAdelicLocalProduct D₀ c hH hcent
  have hT := kpAdelicLocalProduct_le_kpAdelicTorusPreimage D₀ H hH.1
  have hSvN : KPAdelicStoneVonNeumannProperties D₀ c hOpen σR hσR ε :=
    kpAdelicStoneVonNeumann.{u} K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε
  obtain ⟨ω₀, hω₀⟩ := (hSvN ω hω).1
  obtain ⟨ω', hω'⟩ := exists_isKPStarCharacter D₀ c hOpen hπ hA₀ σR hσR hcent hω₀ hH hc' hf hg₀
  obtain ⟨-, ⟨μs, hμs1, hμs2⟩, -⟩ := (hSvN ω hω).2 ω₀ hω₀ H hH hc' hT ω' hω'
  have hFS : KPFactorizableSectionsProperties D₀ c hOpen hπ hA₀ σR hσR ε :=
    kpFactorizableSectionsStatement_holds.{u} K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε
  obtain ⟨-, ⟨e, he⟩, hR, -⟩ := hFS ω hω H hH hc' hT ω' hω' μs hμs1 hμs2
  refine ⟨H, hH, hc', ω', hω', e, fun F h hF => ?_⟩
  funext g
  rw [he]
  exact (hR _ h g).trans (congrFun (he F) (g * h)).symm

include hcoeff hε in
/-- **`𝓕₀(ω)` is spanned by images of the local principal series at `v`.** Every nonzero
`f ∈ 𝓕₀(ω)` is a finite sum `∑ T_y (x_y)` of values of linear maps `T_y : V(P) → 𝓕₀(ω)`
intertwining the principal series of `P` with right translation through `j_v`. -/
theorem exists_sum_kpEisensteinSections {ω : kpPowerCenterPreimage D₀ c →* ℂˣ}
    (hω : IsKPEisensteinCharacter D₀ c σR ε ω)
    (Dv : LocalSplitData (projection σv)) (hDv : @IsHomeomorph _ _ _ Dv.topology Φv)
    (P : KPPrincipalSeriesCharacter σv Dv (kpFinitePlaceCoefficientCharacter hζ v ε hε))
    (hP : ∀ (z : Subgroup.center (leviPreimage (BlockShape.singletons r) σv))
      (hz : jv z.1.1 ∈ kpPowerCenterPreimage D₀ c), P.centralCharacter z = ω ⟨_, hz⟩)
    {f : (D₀).cocycle.Extension → ℂ} (hf : f ∈ 𝓕₀ ω) (hf0 : f ≠ 0) :
    letI := Dv.topology
    ∃ (T : (σv).Extension → ((P.principalSeries (kpFinitePlace_natCast_ne_zero v)).obj →ₗ[ℂ]
        ((D₀).cocycle.Extension → ℂ)))
      (x : (σv).Extension → (P.principalSeries (kpFinitePlace_natCast_ne_zero v)).obj)
      (X : Finset (σv).Extension),
      (∀ y, T y ∈ rightTranslationIntertwiners
        (P.principalSeries (kpFinitePlace_natCast_ne_zero v)).obj.representation jv (𝓕₀ ω)) ∧
      f = ∑ y ∈ X, T y (x y) :=
  letI := Dv.topology
  letI := (D₀).adelicTopology
  (exists_kpStarRealization hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ hε hω hf hf0).elim
    fun H h1 => h1.elim fun hH h2 => h2.elim fun hc' h3 => h3.elim fun ω' h4 => h4.2.elim
    fun e he => by
  have hΦT := mem_kpLocalTorusPreimage_iff_kpFinitePlaceCoverEquiv hζ c hc ρ hJ s hs v
  have hΦc : Continuous Φv := hDv.continuous
  have hΦs : Continuous (Φv).symm := by
    have h : ((Φv).symm : _ → _) = (hDv.homeomorph Φv).symm := by
      funext y
      apply (Φv).injective
      rw [MulEquiv.apply_symm_apply]
      exact ((hDv.homeomorph Φv).apply_symm_apply y).symm
    rw [h]
    exact (hDv.homeomorph Φv).continuous_symm
  have hB : kpAdelicLocalProduct D₀ H ≤ borelPreimage (kpNumberFieldAdelicProjection D₀) :=
    (kpAdelicLocalProduct_le_kpAdelicTorusPreimage D₀ H hH.1).trans
      (kpAdelicTorusPreimage_le_borelPreimage D₀)
  let P' := starPrincipalSeriesCharacter (Dσ := Dv) (εσ := kpFinitePlaceCoefficientCharacter hζ v ε hε)
    hH hΦT hOpen hΦs ω' h4.1.1 (starCharacter_localEmbedding_inl hζ c hc ρ hJ s hs v hε hω h4.1)
  have hcc : P.centralCharacter = P'.centralCharacter := MonoidHom.ext fun z =>
    (hP z (kpFinitePlaceAdelicEmbedding_center_mem_kpPowerCenterPreimage hζ c hc ρ hJ s hs hcoeff
      v z)).trans (h4.1.2.1 ⟨_, kpFinitePlaceAdelicEmbedding_center_mem_kpPowerCenterPreimage hζ c
        hc ρ hJ s hs hcoeff v z⟩).symm
  have hH' : ∀ z ∈ H (.inl v), ∃ a : P'.subgroup,
      ((a : leviPreimage (BlockShape.singletons r) σv) : (σv).Extension) = Φv z :=
    fun z hz => ⟨⟨⟨Φv z, (hΦT z).mp (hH.1 _ hz)⟩, by
      change (Φv).symm (Φv z) ∈ H _
      rw [MulEquiv.symm_apply_apply]
      exact hz⟩, rfl⟩
  have hchar : ∀ a : P'.subgroup,
      (kpBorelHalfModulus Dv (kpFinitePlace_natCast_ne_zero v) a : ℂ) * (P'.character a : ℂ) =
        (ω' ⟨_, localEmbedding_mem_kpAdelicLocalProduct D₀ H _ a.2⟩ : ℂ) *
          (borelHalfModulus (kpNumberFieldAdelicProjection D₀)
            ⟨_, hB (localEmbedding_mem_kpAdelicLocalProduct D₀ H _ a.2)⟩ : ℂ) :=
    fun a => (congrArg (· * (P'.character a : ℂ)) (kpBorelHalfModulus_eq_borelHalfModulus hζ c hc
      ρ hJ s hs v Dv a.1 _)).trans (mul_comm _ _)
  exact (RestrictedProductCocycleData.exists_sum_rightTranslationIntertwiners
    (kpFinitePlace_natCast_ne_zero v) P' hOpen hA₀
    (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σR hA₀ hσR) hB ω' hΦc hΦs
    (fun u hu => kpFinitePlaceCoverEquiv_symm_mem_kpLocalLiftedUnipotent hζ c hc ρ hJ s hs v Dv hu)
    (fun y hy => kpFinitePlaceCoverEquiv_mem_kpBorelRadical hζ c hc ρ hJ s hs v Dv hy) hH'
    (fun a => a.2) hchar (center_le_of_isKPLocalMaximalAbelianFamily hH (.inl v))
    (e ⟨f, hf⟩).2).elim fun X h5 => h5.elim fun T' h6 => h6.elim fun x' h7 =>
    (KPPrincipalSeriesCharacter.nonempty_principalSeries_iso (kpFinitePlace_natCast_ne_zero v) P P'
      hcc).elim fun iso =>
    (exists_sum_rightTranslationIntertwiners_transport jv (SmoothRep.equivOfIso iso) e
      (fun F hF g => rightTranslation_mem_kpEisensteinSections D₀ c hOpen hπ hA₀ σR hσR hF (jv g))
      (fun F g hF => he F (jv g) hF) X T' x' h7.1 ⟨f, hf⟩ h7.2).elim fun T h8 =>
      h8.elim fun x h9 => ⟨T, x, X, h9⟩

include hcoeff hε in
/-- **`𝓕₀(ω)` is spanned by images of the local principal series at `v`**, in the form used by
`KPExceptionalLongResidueLocalFactorizationProperties`: for every set `S` of linear maps
`V(P) → (cover → ℂ)` containing the maps that intertwine `V(P)` with right translation through `j_v`
and take values in `𝓕₀(ω)`, `𝓕₀(ω)` lies in the span of the ranges of the maps in `S`. -/
theorem kpEisensteinSections_le_iSup_range {ω : kpPowerCenterPreimage D₀ c →* ℂˣ}
    (hω : IsKPEisensteinCharacter D₀ c σR ε ω)
    (Dv : LocalSplitData (projection σv)) (hDv : @IsHomeomorph _ _ _ Dv.topology Φv)
    (P : KPPrincipalSeriesCharacter σv Dv (kpFinitePlaceCoefficientCharacter hζ v ε hε))
    (hP : ∀ (z : Subgroup.center (leviPreimage (BlockShape.singletons r) σv))
      (hz : jv z.1.1 ∈ kpPowerCenterPreimage D₀ c), P.centralCharacter z = ω ⟨_, hz⟩)
    {S : Set _}
    (hS : letI := Dv.topology
      ∀ T ∈ rightTranslationIntertwiners
        (P.principalSeries (kpFinitePlace_natCast_ne_zero v)).obj.representation jv (𝓕₀ ω), T ∈ S) :
    ∀ f ∈ 𝓕₀ ω, f ∈ ⨆ T ∈ S, LinearMap.range T := fun f hf =>
  letI := Dv.topology
  if hf0 : f = 0 then mem_of_eq_zero hf0 else
    (exists_sum_kpEisensteinSections hζ c hc ρ hJ s hs hcoeff v hTor hOpen hπ hε hω Dv hDv P hP hf
      hf0).elim fun T h1 => h1.elim fun _ h2 => h2.elim fun _ h3 =>
      mem_of_eq_sum_of_forall_mem h3.2 fun y => Submodule.mem_iSup_of_mem (T y)
        (Submodule.mem_iSup_of_mem (hS _ (h3.1 y)) (LinearMap.mem_range_self _ _))

include hcoeff in
/-- **The kernel condition for every local intertwining map**, for the long intertwining integral
`I` of a Haar measure: for `r ≠ 0` this is
`kpLongResidue_eq_zero_of_kpIntertwiningIntegral_eq_zero` with `I ≠ 0`
(`HasKPIntertwiningIntegral.ne_zero_of_rank_ne_zero`); for `r = 0` the operator `I` is injective
(`HasKPIntertwiningIntegral.eq_zero_of_rank_eq_zero`) and `Ĩ 0 = 0`. -/
theorem kpLongResidue_eq_zero_of_hasKPIntertwiningIntegral
    {μA : @Measure (Adeles K) (borel (Adeles K))} (hμA : IsCovolumeOneAdeleHaar μA)
    {ω : kpPowerCenterPreimage D₀ c →* ℂˣ}
    (hω : IsKPEisensteinCharacter D₀ c σR ε ω) {l : Fin r → ℝ}
    (hl : IsKPEisensteinExponent D₀ c ω l) (hexc : IsKPAdelicExceptionalCharacter D₀ c ω)
    {Λ : Fin r → Fin r → ℂ → ℂ} (hΛ : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ)
    {Iw : (Fin r → ℂ) → ((D₀).cocycle.Extension → ℂ) → (D₀).cocycle.Extension → ℂ}
    {V : Set (Fin r → ℂ)}
    (hchamber : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ 𝓕₀ ω, ∀ (g : (D₀).cocycle.Extension) (t : Fin r → Ideles K),
        IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D₀ g) t →
        letI := (D₀).adelicTopology
        borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σR hA₀ hσR) μA
            Fin.revPerm (flatBorelFamily (kpNumberFieldAdelicProjection D₀) f ν) g =
          borelHeightCharacter (fun i => ν (Fin.rev i)) t * Iw ν f g)
    (hmero : ∀ f ∈ 𝓕₀ ω, ∀ g : (D₀).cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Iw ν f g) V)
    {Ĩ : ((D₀).cocycle.Extension → ℂ) → (D₀).cocycle.Extension → ℂ}
    (hres : IsKPExceptionalResidue D₀ (𝓕₀ ω) Λ Iw V Ĩ)
    (Dv : LocalSplitData (projection σv))
    (P : KPPrincipalSeriesCharacter σv Dv (kpFinitePlaceCoefficientCharacter hζ v ε hε))
    (hP : ∀ (z : Subgroup.center (leviPreimage (BlockShape.singletons r) σv))
        (hz : jv z.1.1 ∈ kpPowerCenterPreimage D₀ c), P.centralCharacter z = ω ⟨_, hz⟩)
    {g : (σv).Extension} (hg : projection σv g = GeneralLinear.permutation r Fv Fin.revPerm)
    {μ : @Measure (kpIntertwiningSubgroup σv Dv (kpFinitePlace_natCast_ne_zero v) g)
      (kpIntertwiningBorel σv Dv (kpFinitePlace_natCast_ne_zero v) g)}
    (hμ : letI := Dv.topology
      letI := kpIntertwiningBorel σv Dv (kpFinitePlace_natCast_ne_zero v) g
      μ.IsHaarMeasure)
    {I : KPPrincipalSeriesIntertwiner (kpFinitePlace_natCast_ne_zero v) P (P.weylTwist hg)}
    (hI : HasKPIntertwiningIntegral (kpFinitePlace_natCast_ne_zero v) P hg μ I)
    {T : (letI := Dv.topology; (P.principalSeries (kpFinitePlace_natCast_ne_zero v)).obj) →ₗ[ℂ]
      ((D₀).cocycle.Extension → ℂ)}
    (hT : letI := Dv.topology
      T ∈ rightTranslationIntertwiners
        (P.principalSeries (kpFinitePlace_natCast_ne_zero v)).obj.representation jv (𝓕₀ ω))
    {x : letI := Dv.topology; (P.principalSeries (kpFinitePlace_natCast_ne_zero v)).obj}
    (hx : I x = 0) : Ĩ (T x) = 0 := by
  by_cases hr : r = 0
  · have hzero : Ĩ 0 = 0 := by
      have h := kpLongResidue_add_smul D₀ c hOpen hπ hA₀ σR hσR ω hμA hω hl hΛ hchamber hmero hres
        (Submodule.zero_mem _) (Submodule.zero_mem _) 0 0
      simpa using h
    exact ((congrArg (fun w => Ĩ (T w)) (HasKPIntertwiningIntegral.eq_zero_of_rank_eq_zero
      (kpFinitePlace_natCast_ne_zero v) hμ hI hr x hx)).trans (congrArg Ĩ (map_zero T))).trans hzero
  · exact kpLongResidue_eq_zero_of_kpIntertwiningIntegral_eq_zero hζ c hc ρ hJ s hs hOpen hπ σR hσR ω
      hμA hε hω hl hexc hΛ hchamber hmero hres v Dv P hP hg I
      (HasKPIntertwiningIntegral.ne_zero_of_rank_ne_zero (kpFinitePlace_natCast_ne_zero v) hμ hI hr)
      hT hx

end FinitePlace

section Statement

set_option maxRecDepth 2000 in
/-- **The normalized long intertwining operator factors locally at a finite place**
(Kazhdan–Patterson, §II.1, p. 114): `KPExceptionalLongResidueLocalFactorizationStatement` holds. -/
theorem kpExceptionalLongResidueLocalFactorizationStatement_holds :
    KPExceptionalLongResidueLocalFactorizationStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε μA hμA ω l hω hl hexc χ hχ Λ
    hΛ Iw V hchamber hmero Ĩ hres v Dv hDv P hP g hg
  -- the subgroup of the measure is a `let` in the statement; introducing the measure through
  -- `fun` keeps the subgroup itself in its type
  refine fun μ hμ I hI f hf => ?_
  have hA₀ : ∀ a : rootsOfUnity n K, a ^ n = 1 :=
    fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  have hΛm : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ := fun i j hij => (hΛ i j hij).1
  have hchamber' := fun (ν : Fin r → ℂ) (hν : IsKPEisensteinDominant (fun i => l i + (ν i).re))
      (f : _) (hf : f ∈ _) (g : _) (t : Fin r → Ideles K) (ht : IsBorelIwasawaDiagonal _ t) =>
    hchamber ν hν f hf (flatBorelFamily (kpNumberFieldAdelicProjection _) f)
      (isFlatBorelFamily_flatBorelFamily _ f) g t ht
  refine kpEisensteinSections_le_iSup_range hζ c hc ρ hJ s hs hcoeff v hTor hOpen hπ hε hω Dv hDv
    P hP ?_ f hf
  intro T hT
  refine ⟨hT, fun z hz => ?_⟩
  -- The hypotheses of the statement and those of the lemma are equal up to unfolding of reducible
  -- definitions and instances; unifying at that transparency avoids unfolding the local cocycle.
  with_reducible
    exact (kpLongResidue_eq_zero_of_hasKPIntertwiningIntegral hζ c hc ρ hJ s hs hcoeff
      v hTor hOpen hπ hε hμA hω hl hexc hΛm hchamber' hmero hres Dv P hP hg (μ := μ) hμ (I := I) hI
      (T := T) hT (x := z) hz)

end Statement

end Langlands.KazhdanPatterson
