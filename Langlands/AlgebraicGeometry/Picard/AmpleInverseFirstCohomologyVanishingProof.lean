import Langlands.AlgebraicGeometry.Picard.AmpleInverseFirstCohomologyVanishingStatement
import Langlands.AlgebraicGeometry.Modules.PowerContractionPencil
import Langlands.AlgebraicGeometry.Picard.InverseSectionContraction
import Langlands.AlgebraicGeometry.Picard.AmpleFiniteSetSectionProof
import Langlands.AlgebraicGeometry.Picard.PowerSectionDegreeGrowth
import Langlands.AlgebraicGeometry.Modules.SmoothProperLineBundleFiniteCohomologyProof
import Langlands.AlgebraicGeometry.SmoothAlgClosedFactorialStalksProof
import Langlands.AlgebraicGeometry.FieldSmoothClosedPointStalkDimensionProof
import Langlands.AlgebraicGeometry.ProperConnectedAffineConstancy
import Langlands.GroupScheme.Rational.CharacterLatticeProof

/-!
# Enriques–Severi–Zariski vanishing of `H¹(X, L⁻ᵐ)`

Let `K` be an algebraically closed field, `f : X ⟶ Spec K` smooth of relative dimension `d + 2`
and proper with `X` connected, and `L` an ample line bundle on `X`. Then `H¹(X, L⁻ᵐ) = 0` for
`m ≫ 0` (`ampleInverseFirstCohomologyVanishing`; Stacks Project, Lemma 33.48.2, tag 0FD8, for
`F = 𝒪_X`).

Unlike the Stacks proof, which embeds `X` in projective space, the proof works on `X` itself.
Sections of `Lⁿ` are viewed as maps `L⁻ⁿ ⟶ 𝒪_X` (`sectionContraction`), which act on
`H¹(X, L⁻ᵏ)` by contraction (module `PowerContractionPencil`); the pencil lemma applied there
compares dimensions along a positive shift and then counts eigenvalues. The abstract part `eventually_subsingleton` assumes that `X` is
integral and Noetherian with factorial stalks, that closed points have coheight at least two,
that `Γ(X, L⁻ᵏ) = 0` for `k > 0` and that the spaces `H¹(X, L⁻ᵏ)` are finite-dimensional;
the final theorem checks these hypotheses for smooth proper connected `X`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
open Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.AlgebraicGeometry.Modules.DerivedSections
open Langlands.AlgebraicGeometry.Modules.PowerContraction
open Langlands.AlgebraicGeometry.Picard.InverseSectionContraction

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Picard.AmpleInverseFirstCohomologyVanishing

variable {X : Scheme.{u}} (L : LineBundle X)

/-- Frames of the inverse of a line bundle around every point. -/
lemma exists_isFrameOn_inverse (x : X) :
    ∃ (W : X.Opens) (e : Γ(L.inverse.obj, W)), x ∈ W ∧ Scheme.Modules.IsFrameOn e W := by
  obtain ⟨W, hxW, e, he⟩ := OpenImmersionIdeal.exists_isFrameOn_of_isLocallyFreeRankOne
    L.inverse.property x
  exact ⟨W, e, hxW, he⟩

/-- A section `s` of `Lⁿ` as the map `L⁻ⁿ ⟶ 𝒪_X`, `q ↦ ε(s ⊗ q)`, where
`ε : Lⁿ ⊗ L⁻ⁿ ≅ 𝒪_X` is the pairing `tensorPowInverseIso`. -/
def sectionContraction {n : ℕ} (s : L.powSections n) :
    tensorPow L.inverse.obj n ⟶ structureSheaf X :=
  pairingContraction (tensorPowInverseIso L.obj L.inverse.obj L.tensorInverseIso n).hom s

/-- The nonvanishing locus of `sectionContraction s` is the generation locus `X_s`. -/
lemma nonvanishing_sectionContraction {n : ℕ} (s : L.powSections n) :
    nonvanishing (sectionContraction L s) = L.sectionOpen s :=
  nonvanishing_pairingContraction (exists_isFrameOn_inverse L) (exists_isFrameOn_tensorPow L n)
    (tensorPowInverseIso L.obj L.inverse.obj L.tensorInverseIso n) s

/-- Two sections of positive degrees give maps `L⁻ᵃ ⟶ 𝒪_X` of one common positive degree `a`
with the same nonvanishing loci. -/
lemma exists_common_degree {n₀ n₁ : ℕ} (hn₀ : 1 ≤ n₀) (hn₁ : 1 ≤ n₁)
    (s₀ : L.powSections n₀) (s₁ : L.powSections n₁) :
    ∃ a, 0 < a ∧ ∃ g₀ g₁ : tensorPow L.inverse.obj a ⟶ structureSheaf X,
      nonvanishing g₀ = L.sectionOpen s₀ ∧ nonvanishing g₁ = L.sectionOpen s₁ := by
  have h₁ : ∃ g₁ : tensorPow L.inverse.obj (n₁ * n₀) ⟶ structureSheaf X,
      nonvanishing g₁ = L.sectionOpen s₁ :=
    ⟨sectionContraction L (L.multiplySectionDegree s₁ n₀), by
      rw [nonvanishing_sectionContraction, L.sectionOpen_multiplySectionDegree s₁ hn₀]⟩
  rw [Nat.mul_comm] at h₁
  obtain ⟨g₁, hg₁⟩ := h₁
  exact ⟨n₀ * n₁, Nat.mul_pos hn₀ hn₁, sectionContraction L (L.multiplySectionDegree s₀ n₁),
    g₁, by rw [nonvanishing_sectionContraction, L.sectionOpen_multiplySectionDegree s₀ hn₁],
    hg₁⟩

/-- Over a field, the image of a scalar in the global functions is zero or a unit. -/
lemma scalarsFromBase_eq_zero_or_isUnit {K : Type u} [Field K]
    (f : X ⟶ Spec (CommRingCat.of K)) (c : K) :
    scalarsFromBase f c = 0 ∨ IsUnit (scalarsFromBase f c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact Or.inl (map_zero _)
  · exact Or.inr ((Ne.isUnit hc).map (scalarsFromBase f))

/-- In a quasi-compact scheme every point specializes to a closed point. -/
lemma exists_closed_specialization [CompactSpace X] (x : X) :
    ∃ z, x ⤳ z ∧ IsClosed ({z} : Set X) := by
  obtain ⟨z, hz, hzc⟩ := (isClosed_closure (s := ({x} : Set X))).exists_closed_singleton
    ⟨x, subset_closure rfl⟩
  exact ⟨z, specializes_iff_mem_closure.2 hz, hzc⟩

section Main

variable {K : Type u} [Field K] [IsAlgClosed K] (f : X ⟶ Spec (CommRingCat.of K))
  [IsIntegral X] [IsNoetherian X]
  [∀ k, FiniteDimensional K ((relativeCohomology f 1).obj (tensorPow L.inverse.obj k))]
  (hcl : ∀ y : X, IsClosed ({y} : Set X) → 2 ≤ Order.coheight y) (hL : L.IsAmple)
  (hUFD : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
  (hH0 : ∀ k : ℕ, 0 < k → IsZero ((relativeGlobalSections f).obj (tensorPow L.inverse.obj k)))

include hcl hL hUFD hH0 in
/-- **Each nonzero contraction is eventually injective on `H¹`.** If `h : L⁻ᵇ ⟶ 𝒪_X` has
nonempty nonvanishing locus, the contraction by `h`, `H¹(X, L^-(k+b)) → H¹(X, L⁻ᵏ)`, is
injective for large `k`. -/
theorem eventually_injective {b : ℕ} (h : tensorPow L.inverse.obj b ⟶ structureSheaf X)
    (hne : (nonvanishing h : Set X).Nonempty) :
    ∃ k₀, ∀ k, k₀ ≤ k → Function.Injective (contractH1 f h (k + b) k (Nat.add_comm k b)) := by
  classical
  -- the finitely many exceptional points of coheight one where `h` vanishes
  let E : Set X := {ζ : X | Order.coheight ζ = 1 ∧ ζ ∉ nonvanishing h}
  have hE : E.Finite := finite_exceptional h hne
  -- a closed specialization of each point
  choose z hz using exists_closed_specialization (X := X)
  let Z : Set X := z '' E
  have hZ : IsClosed Z := by
    rw [show Z = ⋃ ζ ∈ E, {z ζ} from Set.image_eq_iUnion z E]
    exact hE.isClosed_biUnion fun ζ _ => (hz ζ).2
  have hEZ : E ⊆ Zᶜ := by
    rintro ζ hζ ⟨ζ', -, hζ'⟩
    have h2 := hcl _ (hz ζ').2
    rw [hζ', hζ.1] at h2
    exact absurd h2 (by norm_num)
  let W : X.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  obtain ⟨n₀, hn₀, s₀, hs₀, -⟩ := ampleFiniteSetSection_apply X L hL (E ∪ Z) ⊤
    (hE.union (hE.image z)) (fun _ _ => trivial)
  obtain ⟨n₁, hn₁, s₁, hs₁, hs₁W⟩ := ampleFiniteSetSection_apply X L hL E W hE hEZ
  obtain ⟨a, ha, g₀, g₁, hg₀, hg₁⟩ := exists_common_degree L hn₀ hn₁ s₀ s₁
  refine eventually_injective_contractH1 f (exists_isFrameOn_inverse L) hUFD hH0 ha g₀ g₁ h
    ?_ ?_
  · intro W' e he x hx
    refine isRelPrime_germ_coeff hUFD g₀ h hne (fun ζ hζ1 hζh => ?_) W' e he x hx
    rw [hg₀]
    exact hs₀ (Or.inl ⟨hζ1, hζh⟩)
  · intro c W' e he x hx
    refine isRelPrime_germ_coeff hUFD _ h hne (fun ζ hζ1 hζh => ?_) W' e he x hx
    have hζ : ζ ∈ E := ⟨hζ1, hζh⟩
    refine mem_nonvanishing_sub_of_specializes (exists_isFrameOn_inverse L) g₀ g₁ _
      (scalarsFromBase_eq_zero_or_isUnit f c) (hz ζ).1 ?_ ?_ ?_
    · rw [hg₁]
      exact hs₁ hζ
    · rw [hg₁]
      exact fun hm => hs₁W hm ⟨ζ, hζ, rfl⟩
    · rw [hg₀]
      exact hs₀ (Or.inr ⟨ζ, hζ, rfl⟩)

include hcl hL hUFD hH0 in
/-- **Vanishing of `H¹(X, L⁻ᵐ)` for large `m`**, under the hypotheses of this section. -/
theorem eventually_subsingleton :
    ∃ m₀, ∀ m, m₀ ≤ m →
      Subsingleton ((relativeCohomology f 1).obj (tensorPow L.inverse.obj m)) := by
  -- a closed point `y` and a point `x ≠ y`
  obtain ⟨y, -, hy⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := X))
  have hnotmax : ¬ IsMax y := by
    rw [← Order.coheight_pos]
    exact lt_of_lt_of_le (by norm_num) (hcl y hy)
  obtain ⟨x, hyx⟩ := not_isMax_iff.1 hnotmax
  let Wy : X.Opens := ⟨{y}ᶜ, hy.isOpen_compl⟩
  obtain ⟨n₀, hn₀, s₀, hxs₀, hs₀⟩ := ampleSectionOpenBasis_apply X L hL Wy x hyx.ne'
  obtain ⟨n₁, hn₁, s₁, hys₁, -⟩ := hL.exists_section y
  obtain ⟨b, hb, h₀, h₁, hh₀, hh₁⟩ := exists_common_degree L hn₀ hn₁ s₀ s₁
  have hy₀ : y ∉ nonvanishing h₀ := by
    rw [hh₀]
    exact fun hm => hs₀ hm rfl
  have hy₁ : y ∈ nonvanishing h₁ := by
    rw [hh₁]
    exact hys₁
  have hx₀ : x ∈ nonvanishing h₀ := by
    rw [hh₀]
    exact hxs₀
  exact eventually_subsingleton_H1 f (exists_isFrameOn_inverse L) hb h₀ h₁
    (eventually_injective L f hcl hL hUFD hH0 h₀ ⟨x, hx₀⟩)
    (fun c => eventually_injective L f hcl hL hUFD hH0 _
      ⟨y, mem_nonvanishing_sub_of_not_mem (exists_isFrameOn_inverse L) h₀ h₁ _ hy₁ hy₀⟩)

end Main

end Langlands.AlgebraicGeometry.Picard.AmpleInverseFirstCohomologyVanishing

namespace Langlands.AlgebraicGeometry.Picard

open AmpleInverseFirstCohomologyVanishing

/-- **Enriques–Severi–Zariski vanishing of `H¹(X, L⁻ᵐ)`** (Stacks Project, Lemma 33.48.2, for
`F = 𝒪_X`): on a scheme smooth of relative dimension `d + 2` and proper over an algebraically
closed field, connected, `H¹(X, L⁻ᵐ) = 0` for every ample line bundle `L` and all `m ≫ 0`. -/
theorem ampleInverseFirstCohomologyVanishing :
    AmpleInverseFirstCohomologyVanishingStatement.{u} := by
  intro K _ _ X f d hsm hpr hconn L hL
  have : Smooth f := SmoothOfRelativeDimension.smooth (n := d + 2) (f := f)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsIntegral X := Langlands.GroupScheme.CharacterLatticeProof.isIntegral_of_smooth K f
  have : CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance
  have : IsNoetherian X := {}
  -- nonzero global functions are units: `Γ(X, 𝒪_X) = K`
  have hiso := isIso_appTop_of_proper_connected_reduced K X f
  let e : CommRingCat.of K ≅ Γ(X, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).symm ≪≫ asIso f.appTop
  have hΓ : ∀ φ : Γ(X, ⊤), φ ≠ 0 → IsUnit φ := by
    intro φ hφ
    let e' := e.commRingCatIsoToRingEquiv
    have h1 : (e'.symm φ : K) ≠ 0 := fun h => hφ (by simpa using congrArg e' h)
    have h2 := (Ne.isUnit h1).map e'
    rwa [RingEquiv.apply_symm_apply] at h2
  -- closed points have coheight `d + 2 ≥ 2`
  have hcl : ∀ y : X, IsClosed ({y} : Set X) → 2 ≤ Order.coheight y := by
    intro y hy
    have h1 := fieldSmoothClosedPointStalkDimension K X f (d + 2) hsm y hy
    rw [ringKrullDim_stalk_eq_coheight] at h1
    have h2 : Order.coheight y = ((d + 2 : ℕ) : ℕ∞) := by
      apply WithBot.coe_injective
      rw [h1]
      simp
    rw [h2]
    exact_mod_cast (by omega : 2 ≤ d + 2)
  -- `X` is not affine
  have hX : ¬ IsAffineOpen (⊤ : X.Opens) := by
    intro hA
    have hp : ∀ p : PrimeSpectrum Γ(X, ⊤), p.asIdeal = ⊥ := fun p => by
      refine eq_bot_iff.2 fun a ha => (Submodule.mem_bot _).2 ?_
      by_contra h0
      exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha (hΓ a h0))
    have hsub : ∀ x x' : X, x = x' := fun x x' =>
      calc x = hA.fromSpec (hA.primeIdealOf ⟨x, trivial⟩) :=
          (hA.fromSpec_primeIdealOf ⟨x, trivial⟩).symm
        _ = hA.fromSpec (hA.primeIdealOf ⟨x', trivial⟩) :=
          congrArg hA.fromSpec (PrimeSpectrum.ext ((hp _).trans (hp _).symm))
        _ = x' := hA.fromSpec_primeIdealOf ⟨x', trivial⟩
    obtain ⟨y⟩ := (inferInstance : Nonempty X)
    have hy : IsClosed ({y} : Set X) := by
      rw [show ({y} : Set X) = Set.univ from Set.eq_univ_of_forall fun x => hsub x y]
      exact isClosed_univ
    have h2 := hcl y hy
    rw [Order.coheight_eq_zero.2 fun b _ => (hsub b y).le] at h2
    exact absurd h2 (by norm_num)
  have hUFD := smoothAlgClosedFactorialStalks K X f inferInstance
  have hH0 : ∀ k : ℕ, 0 < k →
      IsZero ((relativeGlobalSections f).obj (tensorPow L.inverse.obj k)) := fun k hk =>
    ModuleCat.isZero_iff_subsingleton.2
      ⟨fun a b => (InverseSectionContraction.inverse_tensorPow_globalSections_eq_zero L hL hΓ
        hX hk a).trans
        (InverseSectionContraction.inverse_tensorPow_globalSections_eq_zero L hL hΓ hX hk b).symm⟩
  have hfin : ∀ k,
      FiniteDimensional K ((relativeCohomology f 1).obj (tensorPow L.inverse.obj k)) := fun k =>
    (Langlands.AlgebraicGeometry.Modules.smoothProperLineBundleFiniteCohomology K X f
      inferInstance hpr
      ⟨tensorPow L.inverse.obj k, tensorPow_isLocallyFreeRankOne X L.inverse k⟩).1 1
  obtain ⟨m₀, hm₀⟩ := eventually_subsingleton L f hcl hL hUFD hH0
  exact ⟨m₀, fun m hm => ModuleCat.isZero_iff_subsingleton.2 (hm₀ m hm)⟩

end Langlands.AlgebraicGeometry.Picard
