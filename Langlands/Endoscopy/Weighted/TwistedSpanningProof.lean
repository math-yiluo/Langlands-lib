import Langlands.Endoscopy.Weighted.TwistedSpanning
import Langlands.Endoscopy.Weighted.OrbitalSupportProof
import Langlands.HarmonicAnalysis.Distribution.TwistedOrbitTestsProof
import Langlands.HarmonicAnalysis.Distribution.TopologicalSupport

/-!
# Spanning by character-equivariant distributions on finitely many orbits

A nonzero distribution on a transitive space transforming by a locally constant
character forces the character to take positive rational values on stabilizers.
On a closed invariant set with finitely many orbits, the distributions
transforming by the character are spanned by generators supported on orbit
closures, one for each orbit passing the positivity test. Applied to an orbital
quotient, this places local duals and functionals supported on finitely many
orbits in the span of the generators.
-/

noncomputable section

namespace Langlands.HarmonicAnalysis.Distribution

open Set MulAction FiniteOrbitVanishingProof TwistedOrbitTestsProof Hecke.TestFunction

universe u v

namespace TwistedSpanningProof

section Positivity

variable {G : Type*} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] [SigmaCompactSpace G]
  {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [TotallyDisconnectedSpace X] [MulAction G X] [ContinuousSMul G X]

/-- On a transitive space, a nonzero distribution transforming by a locally
constant character `ω` forces `ω` to take positive rational values on each
stabilizer. Restrict to the open orbit of `ker ω` through the point, on which
`ker ω` acts transitively and the restriction is invariant and nonzero, and
compare the values on a compact open set and on its translate by a stabilizer
element. -/
theorem stabilizer_positive [IsPretransitive G X] (ω : G →* ℂˣ) (hω : IsLocallyConstant ω)
    (D : Distribution X) (hD0 : D ≠ 0)
    (hD : ∀ g : G, pushforward (Homeomorph.smul g) D = (ω g : ℂ) • D) (x : X) :
    PositiveStabilizer ω x := by
  classical
  intro g hgx
  have : BaireSpace X := BaireSpace.of_t2Space_locallyCompactSpace
  -- the open normal subgroup `N = ker ω` and its open orbit `W` through `x`
  let N : Subgroup G := ω.ker
  have hNopen : IsOpen (N : Set G) := by
    have hNeq : (N : Set G) = (ω : G → ℂˣ) ⁻¹' {1} := by
      ext k
      simp [N, MonoidHom.mem_ker]
    rw [hNeq]
    exact hω.isOpen_fiber 1
  let W : Set X := orbit N x
  have hWimage : W = (fun k : G => k • x) '' (N : Set G) := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k.val, k.property, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, hk⟩, rfl⟩
  have hWopen : IsOpen W := by
    rw [hWimage]
    exact isOpenMap_smul_of_sigmaCompact (G := G) x _ hNopen
  let e : SchwartzBruhat W →ₗ[ℂ] SchwartzBruhat X := SchwartzBruhat.extendZero hWopen
  have he (φ : SchwartzBruhat W) (a : W) : e φ a.val = φ a :=
    SchwartzBruhat.extendZero_apply_subtype hWopen φ a
  have hoff (φ : SchwartzBruhat W) (y : X) (hy : y ∉ W) : e φ y = 0 :=
    SchwartzBruhat.extendZero_apply_of_not_mem hWopen φ hy
  let F : Distribution W := D.comp e
  -- the restriction `F` is nonzero: otherwise the translates of `W` cover `X`
  -- and `D` vanishes near every point
  have hF0 : F ≠ 0 := by
    intro hF
    apply hD0
    have hDW : ∀ f : SchwartzBruhat X, (∀ y, y ∉ W → f y = 0) → D f = 0 := by
      intro f hf
      obtain ⟨φ, hφ⟩ := exists_extension_eq e he hoff f hf
      rw [← hφ]
      exact congrArg (fun E : Distribution W => E φ) hF
    have hsupp : D ∈ supportedOn (∅ : Set X) := by
      apply openRestrictionLocality X ∅ D
      intro y _
      obtain ⟨k, hk⟩ := exists_smul_eq G y x
      refine ⟨_, hWopen.preimage (continuous_const_smul k), ?_,
        restrictOpen_preimage_eq_zero ω D hD hWopen hDW k⟩
      change k • y ∈ W
      rw [hk]
      exact mem_orbit_self x
    ext f
    exact hsupp f (fun _ h => h.elim)
  -- `N` acts transitively on `W` and leaves `F` invariant
  have : NonarchimedeanGroup N := nonarchimedeanGroup_subgroup N
  have : LocallyCompactSpace N := hNopen.locallyCompactSpace
  have : SigmaCompactSpace N := (N.isClosed_of_isOpen hNopen).sigmaCompactSpace
  have : LocallyCompactSpace W := hWopen.locallyCompactSpace
  have : ContinuousSMul N W :=
    Topology.IsInducing.subtypeVal.continuousSMul continuous_subtype_val rfl
  have hFinv : ∀ k : N, pushforward (Homeomorph.smul k) F = F := by
    intro k
    have hk : ∀ a ∈ W, Homeomorph.smul (k : G) a ∈ W ∧
        (Homeomorph.smul (k : G)).symm a ∈ W :=
      fun a ha => ⟨mem_orbit_of_mem_orbit k ha, mem_orbit_of_mem_orbit k⁻¹ ha⟩
    have heq : restrictHomeomorph (Homeomorph.smul (k : G)) W hk =
        (Homeomorph.smul k : W ≃ₜ W) := by
      ext a
      rfl
    have hωk : ((ω k : ℂˣ) : ℂ) = 1 := by
      rw [MonoidHom.mem_ker.mp k.property, Units.val_one]
    have hpush := extension_dual_pushforward e he hoff D (Homeomorph.smul (k : G)) hk
      (ω k : ℂ) (hD k)
    rwa [heq, hωk, one_smul] at hpush
  -- the stabilizer element `g` preserves `W`, since `N` is normal
  have hgx' : g⁻¹ • x = x := by
    rw [inv_smul_eq_iff, hgx]
  have hgW : ∀ a ∈ W, Homeomorph.smul g a ∈ W ∧ (Homeomorph.smul g).symm a ∈ W := by
    intro a ha
    obtain ⟨k, rfl⟩ := ha
    constructor
    · refine ⟨⟨g * k * g⁻¹, (MonoidHom.normal_ker ω).conj_mem k k.property g⟩, ?_⟩
      change (g * (k : G) * g⁻¹) • x = g • ((k : G) • x)
      rw [mul_smul, mul_smul, hgx']
    · refine ⟨⟨g⁻¹ * k * g, by
        have hconj := (MonoidHom.normal_ker ω).conj_mem k k.property g⁻¹
        rwa [inv_inv] at hconj⟩, ?_⟩
      change (g⁻¹ * (k : G) * g) • x = g⁻¹ • ((k : G) • x)
      rw [mul_smul, mul_smul, hgx]
  let σ : W ≃ₜ W := restrictHomeomorph (Homeomorph.smul g) W hgW
  have hσ : pushforward σ F = (ω g : ℂ) • F :=
    extension_dual_pushforward e he hoff D (Homeomorph.smul g) hgW (ω g : ℂ) (hD g)
  -- a compact open set on which `F` does not vanish, and its translate
  obtain ⟨U, hU, hcU, hFU⟩ : ∃ (U : Set W) (hU : IsClopen U) (hcU : IsCompact U),
      F (characteristic hU hcU) ≠ 0 := by
    by_contra h
    simp only [not_exists, ne_eq, not_not] at h
    exact hF0 (eq_zero_of_characteristic_eq_zero F h)
  have hUne : U.Nonempty := by
    by_contra h
    apply hFU
    have hzero : characteristic hU hcU = 0 := by
      ext a
      simp [characteristic_apply, show a ∉ U from fun ha => h ⟨a, ha⟩]
    rw [hzero, map_zero]
  have hU' : IsClopen (σ ⁻¹' U) := hU.preimage σ.continuous
  have hcU' : IsCompact (σ ⁻¹' U) := σ.isCompact_preimage.mpr hcU
  have hU'ne : (σ ⁻¹' U).Nonempty := by
    obtain ⟨a, ha⟩ := hUne
    exact ⟨σ.symm a, by simpa using ha⟩
  have hpull : pullback σ (characteristic hU hcU) = characteristic hU' hcU' := by
    ext a
    simp only [pullback_apply, characteristic_apply, Set.indicator_apply, Set.mem_preimage]
  have hval : F (characteristic hU' hcU') = (ω g : ℂ) * F (characteristic hU hcU) := by
    have h := LinearMap.congr_fun hσ (characteristic hU hcU)
    rw [pushforward_apply, hpull, LinearMap.smul_apply, smul_eq_mul] at h
    exact h
  obtain ⟨q, hq, hqeq⟩ := homogeneousIndicatorProportionality N W F hFinv (σ ⁻¹' U) U
    hU' hcU' hU hcU hU'ne hUne
  refine ⟨q, hq, ?_⟩
  rw [hval] at hqeq
  exact mul_right_cancel₀ hFU hqeq

end Positivity

section Spanning

variable {G : Type*} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] [SigmaCompactSpace G]
  {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [TotallyDisconnectedSpace X] [MulAction G X] [ContinuousSMul G X]

/-- On a transitive space, two distributions transforming by a locally constant
character are proportional when the second is nonzero: both are determined by
their value at the single detecting test of `transitive_test`. -/
theorem exists_eq_smul_of_transforms [IsPretransitive G X] (ω : G →* ℂˣ)
    (hω : IsLocallyConstant ω) (E R : Distribution X)
    (hE : ∀ g : G, pushforward (Homeomorph.smul g) E = (ω g : ℂ) • E)
    (hR : ∀ g : G, pushforward (Homeomorph.smul g) R = (ω g : ℂ) • R) (hR0 : R ≠ 0) :
    ∃ c : ℂ, E = c • R := by
  obtain ⟨f, hf⟩ := transitive_test (G := G) (X := X) ω hω
  have hRf : R f ≠ 0 := fun h => hR0 (hf R hR h)
  refine ⟨E f / R f, sub_eq_zero.mp (hf _ (fun g => ?_) ?_)⟩
  · rw [map_sub, map_smul, hE, hR, smul_sub, smul_comm (E f / R f) (ω g : ℂ) R]
  · change E f - E f / R f * R f = 0
    rw [div_mul_cancel₀ _ hRf, sub_self]

/-- Removal of a relatively open orbit `G y` of a closed invariant set `C`. A
distribution supported on `C` and transforming by `ω` is supported on
`C \ G y` if `ω` fails the positivity test at `y`; and it becomes supported on
`C \ G y` after subtracting a multiple of any distribution with the same
properties whose support contains `y`. -/
theorem open_orbit_step (ω : G →* ℂˣ) (hω : IsLocallyConstant ω)
    {C : Set X} (hC : IsClosed C) (hinv : ∀ (g : G) (x : X), x ∈ C → g • x ∈ C)
    {y : X} (hy : y ∈ C) {V : Set X} (hV : IsOpen V) (horbit : V ∩ C = orbit G y)
    (D : Distribution X) (hD : D ∈ supportedOn C)
    (hDeq : ∀ g : G, pushforward (Homeomorph.smul g) D = (ω g : ℂ) • D) :
    (¬ PositiveStabilizer ω y → D ∈ supportedOn (C \ orbit G y)) ∧
      ∀ R ∈ supportedOn C, (∀ g : G, pushforward (Homeomorph.smul g) R = (ω g : ℂ) • R) →
        y ∈ support R → ∃ c : ℂ, D - c • R ∈ supportedOn (C \ orbit G y) := by
  let Y : SubMulAction G X := ⟨C, fun g _ hx => hinv g _ hx⟩
  let yY : Y := ⟨y, hy⟩
  let O : Set Y := orbit G yY
  have hOV : O = Subtype.val ⁻¹' V := by
    ext a
    change a ∈ orbit G yY ↔ a.val ∈ V
    rw [SubMulAction.mem_orbit_subMul_iff, ← horbit]
    exact ⟨And.left, fun h => ⟨h, a.property⟩⟩
  have hO : IsOpen O := hOV ▸ hV.preimage continuous_subtype_val
  have : LocallyCompactSpace Y := hC.locallyCompactSpace
  have : LocallyCompactSpace O := hO.locallyCompactSpace
  have : ContinuousSMul G O :=
    Topology.IsInducing.subtypeVal.continuousSMul continuous_id rfl
  let r : SchwartzBruhat X →ₗ[ℂ] SchwartzBruhat C := SchwartzBruhat.restrictClosed hC
  have hr (f : SchwartzBruhat X) (a : C) : r f a = f a.val :=
    SchwartzBruhat.restrictClosed_apply hC f a
  have hsurj : Function.Surjective r := SchwartzBruhat.closedRestrictionSurjective X C hC
  let e : SchwartzBruhat O →ₗ[ℂ] SchwartzBruhat Y := SchwartzBruhat.extendZero hO
  have he (f : SchwartzBruhat O) (a : O) : e f a.val = f a :=
    SchwartzBruhat.extendZero_apply_subtype hO f a
  have hoff (f : SchwartzBruhat O) (a : Y) (ha : a ∉ O) : e f a = 0 :=
    SchwartzBruhat.extendZero_apply_of_not_mem hO f ha
  -- descent to `C` and restriction to the orbit
  have hrestrict (W : Distribution X) (hW : W ∈ supportedOn C)
      (hWeq : ∀ g : G, pushforward (Homeomorph.smul g) W = (ω g : ℂ) • W) :
      ∃ E : Distribution Y, (∀ f, E (r f) = W f) ∧
        ∀ g : G, pushforward (Homeomorph.smul g : O ≃ₜ O) (E.comp e) =
          (ω g : ℂ) • E.comp e := by
    obtain ⟨E, hE⟩ := exists_descent r hr hsurj W hW
    refine ⟨E, hE, fun g => ?_⟩
    have hYg (x : X) (hx : x ∈ C) :
        Homeomorph.smul g x ∈ C ∧ (Homeomorph.smul g).symm x ∈ C :=
      ⟨hinv g x hx, hinv g⁻¹ x hx⟩
    have hEY : pushforward (Homeomorph.smul g : Y ≃ₜ Y) E = (ω g : ℂ) • E := by
      have heq : restrictHomeomorph (Homeomorph.smul g) C hYg =
          (Homeomorph.smul g : Y ≃ₜ Y) := by
        ext a
        rfl
      have h := descent_pushforward r hr hsurj W E hE (Homeomorph.smul g) hYg (ω g)
        (hWeq g)
      rwa [heq] at h
    have hOg (a : Y) (ha : a ∈ O) :
        Homeomorph.smul g a ∈ O ∧ (Homeomorph.smul g).symm a ∈ O :=
      ⟨mem_orbit_of_mem_orbit g ha, mem_orbit_of_mem_orbit g⁻¹ ha⟩
    have heq : restrictHomeomorph (Homeomorph.smul g) O hOg =
        (Homeomorph.smul g : O ≃ₜ O) := by
      ext a
      rfl
    have h := extension_dual_pushforward e he hoff E (Homeomorph.smul g) hOg (ω g) hEY
    rwa [heq] at h
  -- a vanishing restriction to the orbit means support off the orbit
  have hoffO (W : Distribution X) (E : Distribution Y) (hE : ∀ f, E (r f) = W f)
      (hEO : E.comp e = 0) : W ∈ supportedOn (C \ orbit G y) := by
    intro f hf
    obtain ⟨ψ, hψ⟩ := exists_extension_eq e he hoff (r f) fun a ha => by
      rw [hr]
      exact hf a.val ⟨a.property, fun ha' => ha (SubMulAction.mem_orbit_subMul_iff.mpr ha')⟩
    rw [← hE, ← hψ]
    exact congrArg (fun U : Distribution O => U ψ) hEO
  obtain ⟨ED, hED, hEDeq⟩ := hrestrict D hD hDeq
  refine ⟨fun hpos => hoffO D ED hED ?_, fun R hR hReq hyR => ?_⟩
  · by_contra hne
    apply hpos
    have hO' := stabilizer_positive (G := G) (X := O) ω hω (ED.comp e) hne hEDeq
      ⟨yY, mem_orbit_self yY⟩
    intro g hg
    apply hO' g
    apply Subtype.ext
    apply Subtype.ext
    exact hg
  · obtain ⟨ER, hER, hEReq⟩ := hrestrict R hR hReq
    have hERne : ER.comp e ≠ 0 := by
      intro heq
      apply ((not_mem_support_iff R y).2 ⟨V, hV, (horbit.symm ▸ mem_orbit_self y).1, ?_⟩) hyR
      ext f
      obtain ⟨φ, hφ⟩ := exists_extension_eq e he hoff (r (SchwartzBruhat.extendZero hV f))
        (fun a ha => by
          rw [hr]
          exact SchwartzBruhat.extendZero_apply_of_not_mem hV f (fun hv => ha (hOV ▸ hv)))
      rw [show restrictOpen hV R f = R (SchwartzBruhat.extendZero hV f) from rfl, ← hER, ← hφ]
      exact congrArg (fun U : Distribution O => U φ) heq
    obtain ⟨c, hc⟩ := exists_eq_smul_of_transforms (G := G) (X := O) ω hω (ED.comp e)
      (ER.comp e) hEDeq hEReq hERne
    refine ⟨c, hoffO (D - c • R) (ED - c • ER) (fun f => ?_) ?_⟩
    · simp only [LinearMap.sub_apply, LinearMap.smul_apply, hED, hER]
    · rw [LinearMap.sub_comp, LinearMap.smul_comp, hc, sub_self]

/-- Strong induction on the number of orbits in a closed invariant subset of `Z`,
removing a relatively open orbit at each step. -/
theorem character_spanning (ω : G →* ℂˣ) (hω : IsLocallyConstant ω)
    {Z : Set X} (hZ : IsClosed Z) (hinv : ∀ (g : G) (x : X), x ∈ Z → g • x ∈ Z)
    (hfin : (Quotient.mk (orbitRel G X) '' Z).Finite)
    (V : Submodule ℂ (Distribution X))
    (hV : ∀ x ∈ Z, PositiveStabilizer ω x → ∃ L ∈ V,
      L ∈ supportedOn (closure (orbit G x)) ∧ x ∈ support L ∧
        ∀ g : G, pushforward (Homeomorph.smul g) L = (ω g : ℂ) • L)
    (D : Distribution X) (hD : D ∈ supportedOn Z)
    (hDeq : ∀ g : G, pushforward (Homeomorph.smul g) D = (ω g : ℂ) • D) : D ∈ V := by
  classical
  suffices ∀ (n : ℕ) (C : Set X), C ⊆ Z → IsClosed C →
      (∀ (g : G) (x : X), x ∈ C → g • x ∈ C) →
      (Quotient.mk (orbitRel G X) '' C).ncard = n →
      ∀ E ∈ supportedOn C,
        (∀ g : G, pushforward (Homeomorph.smul g) E = (ω g : ℂ) • E) → E ∈ V from
    this _ Z Subset.rfl hZ hinv rfl D hD hDeq
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro C hCZ hC hCinv hn E hE hEeq
    rcases C.eq_empty_or_nonempty with rfl | hne
    · have hzero : E = 0 := by
        ext f
        exact hE f (by simp)
      rw [hzero]
      exact V.zero_mem
    have hCfin := hfin.subset (image_mono hCZ)
    obtain ⟨y, hy, W, hW, hWO⟩ := exists_relOpen_orbit_of_finite_image hC hCinv hCfin hne
    obtain ⟨hclosed, hinv', hlt⟩ := remove_relOpen_orbit hC hCinv hCfin hy hW hWO
    obtain ⟨hzero, hsub⟩ := open_orbit_step ω hω hC hCinv hy hW hWO E hE hEeq
    by_cases hpos : PositiveStabilizer ω y
    · obtain ⟨L, hLV, hLsupp, hyL, hLeq⟩ := hV y (hCZ hy) hpos
      have hLmem : L ∈ supportedOn C :=
        supportedOn_mono (closure_minimal (orbit_subset_of_invariant hCinv hy) hC) hLsupp
      obtain ⟨c, hc⟩ := hsub L hLmem hLeq hyL
      have hrest := ih _ (hn ▸ hlt) _ (sdiff_subset.trans hCZ) hclosed hinv' rfl
        (E - c • L) hc (fun g => by
          rw [map_sub, map_smul, hEeq, hLeq, smul_sub, smul_comm c (ω g : ℂ) L])
      have hadd := V.add_mem hrest (V.smul_mem c hLV)
      rwa [sub_add_cancel] at hadd
    · exact ih _ (hn ▸ hlt) _ (sdiff_subset.trans hCZ) hclosed hinv' rfl E (hzero hpos) hEeq

end Spanning

end TwistedSpanningProof

open TwistedSpanningProof in
/-- A nonzero distribution on a transitive space transforming by a locally
constant character forces positive rational values of the character on
stabilizers. -/
theorem stabilizerPositivity : StabilizerPositivityStatement.{u, v} := by
  intro G _ _ _ _ _ X _ _ _ _ _ _ _ ω hω D hD0 hD x
  exact stabilizer_positive ω hω D hD0 hD x

open TwistedSpanningProof in
/-- Distributions transforming by a locally constant character and supported on
a closed invariant set with finitely many orbits lie in any subspace containing
generators for the orbits that pass the positivity test. -/
theorem characterSpanning : CharacterSpanningStatement.{u, v} := by
  intro G _ _ _ _ _ X _ _ _ _ _ _ ω hω Z hZ hinv hfin V hV D hD hDeq
  exact character_spanning ω hω hZ hinv hfin V hV D hD hDeq

end Langlands.HarmonicAnalysis.Distribution

namespace Langlands.Endoscopy.Weighted.OrbitalGerm

open Langlands.HarmonicAnalysis Langlands.HarmonicAnalysis.Distribution
open Langlands.Endoscopy.SimultaneousTransfer

universe u v s

namespace OrbitalSpace

variable {A : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y] {p : A.Index → Y}
  (P : OrbitalSpace A p)

/-- The pullback of a functional on the orbital quotient transforms by `P.ω`. -/
theorem comp_test_transforms (τ : Dist A) (g : P.G) :
    pushforward (Homeomorph.smul g) (τ.comp P.test) = (P.ω g : ℂ) • τ.comp P.test := by
  ext f
  change τ (P.test (Hecke.TestFunction.pullback (Homeomorph.smul g) f)) =
    (P.ω g : ℂ) * τ (P.test f)
  rw [P.transforms, map_smul, smul_eq_mul]

/-- Precomposition with the surjective test quotient is injective. -/
theorem comp_test_injective {τ σ : Dist A} (h : τ.comp P.test = σ.comp P.test) : τ = σ := by
  refine LinearMap.ext fun q => ?_
  obtain ⟨f, rfl⟩ := P.onto q
  exact LinearMap.congr_fun h f

/-- If `U` covers the fiber over `c`, the local dual at `c` lies in the span of `U`:
apply `character_spanning` to the fiber with the image of the span under
precomposition by the test quotient. -/
theorem geometricAt_le_span [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    {c : Y} {U : Set (Dist A)} (hU : P.CoversFiber c U) :
    geometricAt A (classFilter p c) ≤ Submodule.span ℂ U := by
  intro τ hτ
  have hτ' : τ ∈ ⨆ c' ∈ ({c} : Set Y), geometricAt A (classFilter p c') := by
    rw [iSup_singleton]
    exact hτ
  have hsupp : τ.comp P.test ∈ Distribution.supportedOn (P.π ⁻¹' {c}) :=
    (P.fiberSupport (Set.finite_singleton c) τ).mp hτ'
  have hZ : IsClosed (P.π ⁻¹' {c}) := isClosed_singleton.preimage P.cont
  have hinv : ∀ (g : P.G) (x : P.X), x ∈ P.π ⁻¹' {c} → g • x ∈ P.π ⁻¹' {c} := by
    intro g x hx
    rw [Set.mem_preimage, P.invariant]
    exact hx
  let V : Submodule ℂ (Distribution P.X) := (Submodule.span ℂ U).map P.test.dualMap
  have hmem : τ.comp P.test ∈ V := by
    refine TwistedSpanningProof.character_spanning P.ω P.smooth hZ hinv (P.finite c) V ?_
      _ hsupp (P.comp_test_transforms τ)
    intro x hx hpos
    obtain ⟨τ', hτ'U, hsupp', hx'⟩ := hU x hx hpos
    exact ⟨τ'.comp P.test, ⟨τ', Submodule.subset_span hτ'U, rfl⟩, hsupp', hx',
      P.comp_test_transforms τ'⟩
  obtain ⟨σ, hσ, hστ⟩ := hmem
  have h : σ.comp P.test = τ.comp P.test := hστ
  rwa [← P.comp_test_injective h]

/-- If `U` covers every fiber, every functional supported on finitely many orbits
lies in the span of `U`: it lies in the sum of the local duals. -/
theorem mem_span_of_onFiniteOrbits [T2Space Y] [LocallyCompactSpace Y]
    [TotallyDisconnectedSpace Y] {U : Set (Dist A)} (hU : ∀ c, P.CoversFiber c U)
    {τ : Dist A} (hτ : P.OnFiniteOrbits τ) : τ ∈ Submodule.span ℂ U := by
  have h : τ ∈ geometric A (classFilter p) := (P.finiteOrbitSupport τ).mpr hτ
  have hle : geometric A (classFilter p) ≤ Submodule.span ℂ U :=
    iSup_le fun c => P.geometricAt_le_span (hU c)
  exact hle h

end OrbitalSpace

/-- The local and the global spanning assertions for an orbital quotient. -/
theorem orbitalSpanning : OrbitalSpanningStatement.{u,v,s} := by
  intro A Y _ _ _ _ p P U
  exact ⟨fun c hc => P.geometricAt_le_span hc,
    fun hU τ hτ => P.mem_span_of_onFiniteOrbits hU hτ⟩

/-- Positivity on stabilizers, spanning on finitely many orbits and spanning of
the local and finitely supported orbital duals. -/
theorem twistedSpanning : TwistedSpanningStatement.{u,v,s} :=
  ⟨stabilizerPositivity, characterSpanning, orbitalSpanning⟩

end Langlands.Endoscopy.Weighted.OrbitalGerm
