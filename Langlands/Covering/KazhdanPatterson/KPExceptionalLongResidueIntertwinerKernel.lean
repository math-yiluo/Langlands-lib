import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesJacquetFunctional
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResiduePlacePlumbing
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueInducedLaw
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueLinearity
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueLocalFactorizationStatement

/-!
# Local intertwining maps into `𝓕₀(ω)` and the kernel of the long intertwining integral

Kazhdan and Patterson (§II.1, p. 114, using Proposition II.1.2, p. 110) write the normalized long
intertwining operator `Ĩ_{w₀}` on a pure tensor as a scalar times the tensor product of the local
long intertwining operators. This module proves, by a derived argument through the Jacquet module
(Proposition I.2.1 and Lemma I.2.7 of the same paper), the consequence of that factorization which
concerns a single local intertwining map: if `T : V(P) → 𝓕₀(ω)` intertwines the principal series
`V(P)` of the
local cover at `v` with right translation through `j_v`, then `Ĩ (T x) = 0` for every `x` killed by
a nonzero intertwining map `I : V(P) → V(^{w₀}P)`, such as the long intertwining integral
(`kpLongResidue_eq_zero_of_kpIntertwiningIntegral_eq_zero`).

The proof first isolates an abstract form (`apply_eq_zero_of_mem_ker_of_rightTranslationIntertwiners`)
over any nonarchimedean local field: for a map `Φ` on a space `S` of functions on a group `E`
which is linear, commutes with right translation by `j(k)`, and whose values are left invariant
under `j` of the lifted unipotent radical and transform under `j` of a separating set `Z` of central
torus elements by the `w₀`-twisted central character, the functional `x ↦ Φ (T x) y` at a point `y`
commuting with the image of `j` factors through the Jacquet module and kills `ker I`
(`kpPrincipalSeries_functional_eq_zero_of_mem_ker`). Every point of `E` is `y * j(k)`, and right
translation by `j(k)` moves `ker I` into itself.

For the Kazhdan–Patterson cover, the hypotheses on `Φ = Ĩ` are linearity
(`kpLongResidue_add_smul`), equivariance under elements with trivial archimedean component
(`kpLongResidue_rightTranslation_of_infinite_eq_one`) and the left transformation law under the
conjugate character `ʷ⁰ω` (`isBorelInducedLaw_kpLongResidue`), transported to the local cover by
the facts about `j_v` in `KPExceptionalLongResiduePlacePlumbing`. The set `Z` consists of the
central torus elements `z` with `j_v(z)` in the power-centre preimage at which the local and global
half moduli cancel; it separates the Weyl twists because the exponent of an exceptional character
has distinct coordinates (`exists_kpWeylTwist_ne_of_isKPAdelicExceptionalCharacter`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open GeneralLinear (BlockShape permutation)
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold NNReal

attribute [local instance] trivialCoefficientAction

universe u

section Generic

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- **Intertwining maps and the kernel of the long intertwiner, abstractly.** Let `j` map the
local cover to a group `E`, let `S` be a space of functions on `E` and `Φ` a map on functions which
is linear on `S` and commutes on `S` with right translation by every `j(k)`. Suppose every point of
`E` is `y * j(k)` with `y` commuting with the image of `j`; the functions `Φ f`, `f ∈ S`, are left
invariant under `j` of the lifted unipotent radical; and, for `z` in a set `Z` of central torus
elements separating the Weyl twists of the central character of `R`,
`δ^{-1/2}(z) Φ f (j(z) e) = ʷ⁰ω(z) Φ f (e)`. Then for every linear map `T : V(R) → S`
intertwining `V(R)` with right translation through `j`, `Φ (T x) = 0` whenever the nonzero
intertwiner `I : V(R) → V(ʷ⁰R)` kills `x`. -/
theorem apply_eq_zero_of_mem_ker_of_rightTranslationIntertwiners
    {E : Type*} [Group E] (j : σ.Extension →* E) (S : Submodule ℂ (E → ℂ))
    (Φ : (E → ℂ) → E → ℂ)
    (hlin : ∀ f ∈ S, ∀ f' ∈ S, ∀ a b : ℂ, Φ (a • f + b • f') = a • Φ f + b • Φ f')
    (hequiv : ∀ f ∈ S, ∀ k : σ.Extension,
      Φ (Whittaker.rightTranslation ℂ E (j k) f) = Whittaker.rightTranslation ℂ E (j k) (Φ f))
    (hsplit : ∀ e : E, ∃ y : E, (∀ k, j k * y = y * j k) ∧ ∃ k, e = y * j k)
    (R : KPPrincipalSeriesCharacter σ D ε)
    (hU : letI := D.topology
      ∀ f ∈ S, ∀ u ∈ (kpParabolicTriple σ D hn (BlockShape.singletons r)).U, ∀ e : E,
        Φ f (j u * e) = Φ f e)
    (Z : Set (Subgroup.center (leviPreimage (BlockShape.singletons r) σ)))
    (hZ : ∀ (w w' : Equiv.Perm (Fin r)) (g g' : σ.Extension)
      (hg : projection σ g = permutation r F w) (hg' : projection σ g' = permutation r F w'),
      w ≠ w' → ∃ z ∈ Z,
        kpWeylTwist σ hg R.centralCharacter z ≠ kpWeylTwist σ hg' R.centralCharacter z)
    {w₀ : Equiv.Perm (Fin r)} {g₀ : σ.Extension} (hg₀ : projection σ g₀ = permutation r F w₀)
    (hZΦ : letI := D.topology
      letI : LocallyCompactSpace (GeneralLinear r F) :=
        LocalFieldTopology.generalLinear_locallyCompactSpace F r
      letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
      ∀ f ∈ S, ∀ z ∈ Z, ∀ e : E,
        ((kpParabolicTriple σ D hn (BlockShape.singletons r)).inverseHalfModulus
            (z : leviPreimage (BlockShape.singletons r) σ) : ℂ) *
          Φ f (j ((z : leviPreimage (BlockShape.singletons r) σ) : σ.Extension) * e) =
        (kpWeylTwist σ hg₀ R.centralCharacter z : ℂ) * Φ f e)
    (I : KPPrincipalSeriesIntertwiner hn R (R.weylTwist hg₀)) (hI : I ≠ 0)
    {T : (letI := D.topology; (R.principalSeries hn).obj) →ₗ[ℂ] (E → ℂ)}
    (hT : letI := D.topology
      T ∈ rightTranslationIntertwiners (R.principalSeries hn).obj.representation j S)
    {x : letI := D.topology; (R.principalSeries hn).obj} (hx : I x = 0) : Φ (T x) = 0 := by
  let _ := D.topology
  have hT' : (∀ x, T x ∈ S) ∧ ∀ k x, T ((R.principalSeries hn).obj.representation k x) =
      Whittaker.rightTranslation ℂ E (j k) (T x) := hT
  have hrep : ∀ x k y, Φ (T ((R.principalSeries hn).obj.representation k x)) y =
      Φ (T x) (y * j k) := by
    intro x k y
    rw [hT'.2, hequiv _ (hT'.1 x)]
    rfl
  have key : ∀ y : E, (∀ k, j k * y = y * j k) → ∀ x', I x' = 0 → Φ (T x') y = 0 := by
    intro y hy x' hx'
    let Λ : (R.principalSeries hn).obj →ₗ[ℂ] ℂ :=
      { toFun := fun x => Φ (T x) y
        map_add' := fun a b => by
          show Φ (T (a + b)) y = Φ (T a) y + Φ (T b) y
          have h := hlin _ (hT'.1 a) _ (hT'.1 b) 1 1
          simp only [one_smul] at h
          rw [map_add, h, Pi.add_apply]
        map_smul' := fun a b => by
          show Φ (T (a • b)) y = a • Φ (T b) y
          have h := hlin _ (hT'.1 b) _ (hT'.1 b) a 0
          simp only [zero_smul, add_zero] at h
          rw [map_smul, h, Pi.smul_apply] }
    refine kpPrincipalSeries_functional_eq_zero_of_mem_ker σ D hn ε R (R.weylTwist hg₀) Z hZ hg₀
      rfl I hI Λ ?_ ?_ hx'
    · intro u x
      change Φ (T _) y = Φ (T x) y
      rw [hrep, ← hy, hU _ (hT'.1 x) u.1 u.2]
    · intro z hz x
      change _ * Φ (T _) y = _ * Φ (T x) y
      rw [hrep, ← hy]
      exact hZΦ _ (hT'.1 x) z hz y
  funext e
  obtain ⟨y, hy, k, rfl⟩ := hsplit e
  rw [← hrep]
  exact key y hy _ (by rw [Representation.IntertwiningMap.isIntertwining, hx, map_zero])

end Generic

/-- An arithmetic step: `a (c b y) = d y` when `a b = 1` and `c = d`. -/
private theorem mul_mul_mul_eq_of_mul_eq_one {a b c d x y : ℂ} (hab : a * b = 1) (hcd : c = d)
    (hx : x = c * b * y) : a * x = d * y := by
  rw [hx, ← hcd]
  linear_combination (c * y) * hab

section FinitePlace

open scoped Classical

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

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

/-- Every element of the adelic cover is `y * j_v(k)` with `y` commuting with the image of `j_v`. -/
theorem exists_eq_mul_kpFinitePlaceAdelicEmbedding (v : HeightOneSpectrum (𝓞 K))
    (e : (D₀).cocycle.Extension) :
    ∃ y : (D₀).cocycle.Extension, (∀ k, jv k * y = y * jv k) ∧ ∃ k, e = y * jv k := by
  obtain ⟨y, hy, x, he, -⟩ := (D₀).exists_eq_localCommutant_mul_localEmbedding (.inl v) e
  refine ⟨y, fun k => ?_, Φv x, ?_⟩
  · rw [kpFinitePlaceAdelicEmbedding_apply]
    exact (D₀).mem_localCommutant.mp hy _
  · rw [kpFinitePlaceAdelicEmbedding_apply, MulEquiv.symm_apply_apply]
    exact he

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
  (σ : RationalGL K r →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K r γ)
  (ω : kpPowerCenterPreimage D₀ c →* ℂˣ)

set_option hygiene false in
local notation "S" => kpEisensteinSections D₀ c σ hOpen hπ hA₀ hσ ω

/-- **Local intertwining maps respect the kernel of the long intertwining integral.** In the
setting of `KPExceptionalLongResidueLocalFactorizationProperties`, with an exceptional character
`ω`, the continued long intertwining integral `Iw` and its normalized limit `Ĩ` at `0`, a finite
place `v`, inducing data `P` whose central character agrees with `ω` through `j_v`, a lift `g` of
the longest permutation and a nonzero intertwiner `I : V(P) → V(^{w₀}P)`: for every linear map
`T : V(P) → 𝓕₀(ω)` intertwining `V(P)` with right translation through `j_v`, `Ĩ (T x) = 0` for
every `x` with `I x = 0`. -/
theorem kpLongResidue_eq_zero_of_kpIntertwiningIntegral_eq_zero
    {μA : @Measure (Adeles K) (borel (Adeles K))} (hμA : IsCovolumeOneAdeleHaar μA)
    {ε : rootsOfUnity n K →* ℂˣ} (hε : Function.Injective ε)
    (hω : IsKPEisensteinCharacter D₀ c σ ε ω) {l : Fin r → ℝ}
    (hl : IsKPEisensteinExponent D₀ c ω l) (hexc : IsKPAdelicExceptionalCharacter D₀ c ω)
    {Λ : Fin r → Fin r → ℂ → ℂ} (hΛ : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ)
    {Iw : (Fin r → ℂ) → ((D₀).cocycle.Extension → ℂ) → (D₀).cocycle.Extension → ℂ}
    {V : Set (Fin r → ℂ)}
    (hchamber : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ S, ∀ (g : (D₀).cocycle.Extension) (t : Fin r → Ideles K),
        IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D₀ g) t →
        letI := (D₀).adelicTopology
        borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA₀ hσ) μA
            Fin.revPerm (flatBorelFamily (kpNumberFieldAdelicProjection D₀) f ν) g =
          borelHeightCharacter (fun i => ν (Fin.rev i)) t * Iw ν f g)
    (hmero : ∀ f ∈ S, ∀ g : (D₀).cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Iw ν f g) V)
    {Ĩ : ((D₀).cocycle.Extension → ℂ) → (D₀).cocycle.Extension → ℂ}
    (hres : IsKPExceptionalResidue D₀ S Λ Iw V Ĩ)
    (v : HeightOneSpectrum (𝓞 K)) (Dv : LocalSplitData (projection σv))
    (P : KPPrincipalSeriesCharacter σv Dv (kpFinitePlaceCoefficientCharacter hζ v ε hε))
    (hP : ∀ (z : Subgroup.center (leviPreimage (BlockShape.singletons r) σv))
        (hz : jv z.1.1 ∈ kpPowerCenterPreimage D₀ c), P.centralCharacter z = ω ⟨_, hz⟩)
    {g : (σv).Extension} (hg : projection σv g = GeneralLinear.permutation r Fv Fin.revPerm)
    (I : KPPrincipalSeriesIntertwiner (kpFinitePlace_natCast_ne_zero v) P (P.weylTwist hg))
    (hI : I ≠ 0)
    {T : (letI := Dv.topology; (P.principalSeries (kpFinitePlace_natCast_ne_zero v)).obj) →ₗ[ℂ]
      ((D₀).cocycle.Extension → ℂ)}
    (hT : letI := Dv.topology
      T ∈ rightTranslationIntertwiners
        (P.principalSeries (kpFinitePlace_natCast_ne_zero v)).obj.representation jv S)
    {x : letI := Dv.topology; (P.principalSeries (kpFinitePlace_natCast_ne_zero v)).obj}
    (hx : I x = 0) : Ĩ (T x) = 0 := by
  let _ := (D₀).adelicTopology
  -- Tactics re-checking the type of the goal (`obtain`, `rw`) compare the two ring structures of
  -- the completion carried by `σv` and are slow here, so the hypotheses of the abstract form are
  -- assembled in term mode.
  have hfilter := neBot_nhdsWithin_kpExceptionalResidueDomain n hΛ
    (hmero 0 (Submodule.zero_mem _) 1).2.1
  have hω₁ : IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm)) ω
      (kpEisensteinWeylCharacter D₀ c σ hσ Fin.revPerm ω) :=
    (isConjugateCharacter_iff_kpEisensteinWeylCharacter D₀ c σ hσ Fin.revPerm ω _).mpr rfl
  let Z : Set (Subgroup.center (leviPreimage (BlockShape.singletons r) σv)) :=
    letI := Dv.topology
    letI : LocallyCompactSpace (GeneralLinear r Fv) :=
      LocalFieldTopology.generalLinear_locallyCompactSpace Fv r
    letI : LocallyCompactSpace (σv).Extension := Dv.locallyCompactSpace
    {z | ∃ hz : jv z.1.1 ∈ kpPowerCenterPreimage D₀ c,
      ((kpParabolicTriple σv Dv (kpFinitePlace_natCast_ne_zero v)
          (BlockShape.singletons r)).inverseHalfModulus
          (z : leviPreimage (BlockShape.singletons r) σv) : ℂ) *
        (borelHalfModulus (kpNumberFieldAdelicProjection D₀)
          ⟨jv z.1.1, kpPowerCenterPreimage_le_borelPreimage D₀ c hz⟩ : ℂ) = 1}
  have hU : letI := Dv.topology
      ∀ f ∈ S, ∀ u ∈ (kpParabolicTriple σv Dv (kpFinitePlace_natCast_ne_zero v)
          (BlockShape.singletons r)).U, ∀ e : (D₀).cocycle.Extension,
        Ĩ f (jv u * e) = Ĩ f e :=
    fun f hf u hu e => apply_localEmbedding_mul_of_mem_kpLocalLiftedUnipotent D₀ hA₀
      (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA₀ hσ).lift
      (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA₀ hσ).isUnipotentLift
      (isBorelInducedLaw_kpLongResidue D₀ c hOpen hπ hA₀ σ hσ ω hμA hω₁ hchamber hmero hfilter
        hres hf).2
      (.inl v) (kpFinitePlaceCoverEquiv_symm_mem_kpLocalLiftedUnipotent hζ c hc ρ hJ s hs v Dv hu) e
  have hZ : ∀ (w w' : Equiv.Perm (Fin r)) (g g' : (σv).Extension)
      (hg : projection σv g = permutation r Fv w) (hg' : projection σv g' = permutation r Fv w'),
      w ≠ w' → ∃ z ∈ Z,
        kpWeylTwist σv hg P.centralCharacter z ≠ kpWeylTwist σv hg' P.centralCharacter z := by
    intro w w' g g' hg hg' hww
    have hr : r ≠ 0 := fun h => hww (Equiv.ext fun i => absurd i.isLt (by omega))
    refine Exists.elim (exists_kpWeylTwist_ne_of_isKPAdelicExceptionalCharacter hζ c hc ρ hJ s hs v
      ω hexc hl P.centralCharacter hP hww hg hg') fun z hz => ?_
    refine Exists.elim hz fun t ht => ⟨z, Exists.intro ht.2.1 ?_, ht.2.2⟩
    refine (congrArg₂ (· * ·)
      (kpParabolicTriple_inverseHalfModulus_of_diagonal hr Dv (kpFinitePlace_natCast_ne_zero v)
        z.1 t ht.1)
      (borelHalfModulus_kpFinitePlaceAdelicEmbedding_of_diagonal hζ c hc ρ hJ s hs v z.1.1 t ht.1
        _)).trans (inv_mul_cancel₀ ?_)
    exact Complex.ofReal_ne_zero.mpr (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))) _).ne'
  have hZΦ : letI := Dv.topology
      letI : LocallyCompactSpace (GeneralLinear r Fv) :=
        LocalFieldTopology.generalLinear_locallyCompactSpace Fv r
      letI : LocallyCompactSpace (σv).Extension := Dv.locallyCompactSpace
      ∀ f ∈ S, ∀ z ∈ Z, ∀ e : (D₀).cocycle.Extension,
        ((kpParabolicTriple σv Dv (kpFinitePlace_natCast_ne_zero v)
            (BlockShape.singletons r)).inverseHalfModulus
            (z : leviPreimage (BlockShape.singletons r) σv) : ℂ) *
          Ĩ f (jv ((z : leviPreimage (BlockShape.singletons r) σv) : (σv).Extension) * e) =
        (kpWeylTwist σv hg P.centralCharacter z : ℂ) * Ĩ f e :=
    fun f hf z hzZ e => Exists.elim hzZ fun hz hmod => mul_mul_mul_eq_of_mul_eq_one hmod
      (congrArg Units.val (kpWeylTwist_eq_conjugateCharacter_kpFinitePlaceAdelicEmbedding hζ c hc ρ
        hJ s hs v σ hσ ω _ hω₁ P.centralCharacter hP hg z hz))
      ((isBorelInducedLaw_kpLongResidue D₀ c hOpen hπ hA₀ σ hσ ω hμA hω₁ hchamber hmero hfilter
        hres hf).1 ⟨_, hz⟩ e)
  exact apply_eq_zero_of_mem_ker_of_rightTranslationIntertwiners σv Dv
    (kpFinitePlace_natCast_ne_zero v) (kpFinitePlaceCoefficientCharacter hζ v ε hε) jv S Ĩ
    (fun f hf f' hf' a b => kpLongResidue_add_smul D₀ c hOpen hπ hA₀ σ hσ ω hμA hω hl hΛ hchamber
      hmero hres hf hf' a b)
    (fun f hf k => kpLongResidue_rightTranslation_of_infinite_eq_one D₀ c hOpen hπ hA₀ σ hσ ω hμA
      hω hl hchamber hmero hfilter hres hf
      (infinite_kpNumberFieldAdelicProjection_localEmbedding D₀ v ((Φv).symm k)))
    (exists_eq_mul_kpFinitePlaceAdelicEmbedding hζ c hc ρ hJ s hs v) P hU Z hZ hg hZΦ I hI hT hx

end FinitePlace

end Langlands.KazhdanPatterson
