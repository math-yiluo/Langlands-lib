import Langlands.Representation.NormalizedIntertwining.Archimedean.LanglandsQuotientImage
import Langlands.Representation.NormalizedIntertwining.Archimedean.Presentations
import Langlands.Representation.Archimedean.ComplexLargeStandardIrreducibleReduction

/-!
# A segment quotient of discrete series is the image of the reversal operator

Mœglin–Waldspurger (1989), §I.2 (1), p. 609, and §I.5, p. 612, for `F = ℝ` and `F = ℂ`: let
`δ` be an irreducible admissible discrete series block of `GL_d(F)` and `J` a block realizing
`J(δ, a, a + k)` (`IsSegmentQuotient`), an irreducible quotient of
`δ[a + k] × ⋯ × δ[a]`. Given MW §I.2 (1) (`LanglandsQuotientImageFor`), the normalized
operator `N(w, δ ⊗ ⋯ ⊗ δ, ·)` for the order-reversing `w` is holomorphic at the exponents
`(a + k, …, a)`, and `J` is isomorphic to the image of its value there. See the paired
Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

section GK

universe uK uL uU uV uW

variable {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
  {U : Type uU} {V : Type uV} {W : Type uW} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {ρU : Representation ℂ K U} {πU : L →ₗ⁅ℂ⁆ Module.End ℂ U}
  {ρV : Representation ℂ K V} {πV : L →ₗ⁅ℂ⁆ Module.End ℂ V}
  {ρW : Representation ℂ K W} {πW : L →ₗ⁅ℂ⁆ Module.End ℂ W}

/-- A surjective map of `(𝔤, K)`-modules `q : U → V` with the same kernel as a map of
`(𝔤, K)`-modules `A : U → W` identifies `V` with the image of `A`: the map `q u ↦ A u` is an
injective map of `(𝔤, K)`-modules with the image of `A`. -/
private theorem isIsomorphicToRange_of_ker_eq {q : U →ₗ[ℂ] V}
    (hq : q ∈ HarishChandraPair.coefficientIntertwiners ρU πU ρV πV)
    (hsurj : Function.Surjective q) {A : U →ₗ[ℂ] W}
    (hA : A ∈ HarishChandraPair.coefficientIntertwiners ρU πU ρW πW)
    (hker : LinearMap.ker q = LinearMap.ker A) : IsIsomorphicToRange ρV πV ρW πW A := by
  obtain ⟨hqK, hqL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp hq
  obtain ⟨hAK, hAL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp hA
  let T : V →ₗ[ℂ] W :=
    ((LinearMap.ker q).liftQ A hker.le).comp (q.quotKerEquivOfSurjective hsurj).symm.toLinearMap
  have hT (u : U) : T (q u) = A u := by
    change (LinearMap.ker q).liftQ A hker.le ((q.quotKerEquivOfSurjective hsurj).symm (q u)) = A u
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl
  refine ⟨T, HarishChandraPair.mem_coefficientIntertwiners.mpr ⟨fun k v => ?_, fun X v => ?_⟩,
    fun v₁ v₂ hv => ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := hsurj v
    rw [← hqK, hT, hT, hAK]
  · obtain ⟨u, rfl⟩ := hsurj v
    rw [← hqL, hT, hT, hAL]
  · obtain ⟨u₁, rfl⟩ := hsurj v₁
    obtain ⟨u₂, rfl⟩ := hsurj v₂
    rw [hT, hT] at hv
    have h : u₁ - u₂ ∈ LinearMap.ker A := by
      rw [LinearMap.mem_ker, map_sub, hv, sub_self]
    rw [← hker, LinearMap.mem_ker, map_sub, sub_eq_zero] at h
    exact h
  · ext w
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨u, rfl⟩ := hsurj v
      exact ⟨u, (hT u).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨q u, hT u⟩

end GK

/-! ### The segment quotient as the image of the reversal operator -/

variable {F : Type} [RCLike F] [MeasurableSpace F] (S : ParameterSystem F)

/-- MW §I.2 (1) and §I.5 for the segment `J(δ, x, x + k)`: given `LanglandsQuotientImageFor`,
for an irreducible admissible discrete series block `δ` and a block `J` realizing
`J(δ, x, x + k)`, the normalized operator `N(w, δ ⊗ ⋯ ⊗ δ, ·)` for `ψ_a` and the
order-reversing `w` has a value `A` at the exponents `s = (x + k, x + k - 1, …, x)`, and `J` is
isomorphic to the image of `A`. -/
theorem exists_normalizedValue_isIsomorphicToRange_of_isSegmentQuotient
    (hL : LanglandsQuotientImageFor F S) (a : Fˣ) {n d k : ℕ} (hd : 0 < d)
    (h : (k + 1) * d = n) (δ : Block F d)
    (hδ : δ.IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S δ t) (J : Block F n)
    (x : ℝ) (hJ : IsSegmentQuotient J δ k hd h x) (s : Fin (k + 1) → ℂ)
    (hs : ∀ c : Fin (k + 1), s c = ((x + k - (c : ℕ) : ℝ) : ℂ)) :
    ∃ A, IsNormalizedValue S a (B := repeatedShape k d hd h) Fin.revPerm (fun _ => δ) s A ∧
      IsIsomorphicToRange J.gkRep J.gkLie
        (inducedRep (permutedBlocks (B := repeatedShape k d hd h) Fin.revPerm fun _ => δ)
          (permutedParameter (B := repeatedShape k d hd h) Fin.revPerm s))
        (inducedLie (permutedBlocks (B := repeatedShape k d hd h) Fin.revPerm fun _ => δ)
          (permutedParameter (B := repeatedShape k d hd h) Fin.revPerm s)) A.1 := by
  obtain rfl : s = fun c : Fin (k + 1) => ((x + k - (c : ℕ) : ℝ) : ℂ) := funext hs
  obtain ⟨hJirr, q, hq, hqsurj⟩ := hJ
  have hanti : Antitone fun c : Fin (repeatedShape k d hd h).length =>
      (((x + k - (c : ℕ) : ℝ) : ℂ)).re := by
    intro c₁ c₂ hc
    simp only [Complex.ofReal_re]
    have : ((c₁ : ℕ) : ℝ) ≤ ((c₂ : ℕ) : ℝ) := by exact_mod_cast hc
    linarith
  obtain ⟨⟨P, hP, hreg⟩, hval⟩ :=
    hL a n (repeatedShape k d hd h) (fun _ => δ) (fun _ => hδ) _ hanti
  refine ⟨P.value _, ⟨P, hP, hreg, rfl⟩, ?_⟩
  obtain ⟨hker, hne, hmax⟩ := hval (P.value _) ⟨P, hP, hreg, rfl⟩
  have hqne : q ≠ 0 := by
    have := hJirr.1.1
    obtain ⟨v, hv⟩ := exists_ne (0 : J.KFinite)
    obtain ⟨u, rfl⟩ := hqsurj v
    rintro rfl
    exact hv rfl
  obtain ⟨hqK, hqL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp hq
  exact isIsomorphicToRange_of_ker_eq hq hqsurj (P.value _).2
    (eq_ker_of_largest_proper hqK hqL hJirr.1 hqne hker hne hmax).symm

end Langlands.NormalizedIntertwining.Archimedean
