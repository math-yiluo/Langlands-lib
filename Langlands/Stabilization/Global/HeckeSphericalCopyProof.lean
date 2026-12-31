import Langlands.Stabilization.Global.HeckeSphericalCopy

/-! # Transport of joint labels to an irreducible model -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2400
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical Manifold ContDiff
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Analysis Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Global
open HeckeSpectrum

universe r

namespace SphericalCopy

private theorem groups {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    {S : Finset (Place F)} {σ : HeckeData.Symmetries F X.G} (B : X.D.ProductAt σ S)
    (hi : ∀ v, Sum.inl v ∈ S) (hk : ∀ v ∉ finitePlacesIn S, B.K v = X.U.K v) :
    awayKernel F X.G S = awayPoints F X.G (finitePlacesIn S) ∧
      B.unitSubgroup = CanonicalSelectedTrace.outside (G := X.G) X.U.K (finitePlacesIn S) := by
  have he : awayKernel F X.G S = awayPoints F X.G (finitePlacesIn S) := by
    ext x
    rw [mem_awayKernel, mem_awayPoints]
    constructor
    · intro h
      refine ⟨?_, fun p hp => h (.inr p) (Finset.mem_preimage.mp hp)⟩
      apply (InfiniteAdelicGroupPoints.completions F X.G).injective
      rw [map_one]
      funext v
      rw [InfiniteAdelicGroupPoints.completions_apply, ← atInfinitePlace_eq_atPlace_infinite]
      exact h (.inl v) (hi v)
    · rintro ⟨hinf, hp⟩ (v | p) hv
      · change atInfinitePlace F X.G v x = 1
        rw [atInfinitePlace_eq_atPlace_infinite, hinf, map_one]
      exact hp p (Finset.mem_preimage.mpr hv)
  refine ⟨he, ?_⟩
  ext x
  change (x ∈ awayKernel F X.G S ∧ ∀ p ∉ finitePlacesIn S, atPlace F X.G (.inr p) x ∈ B.K p) ↔ _
  rw [he, mem_awayPoints]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    exact ⟨h₁,h₂,fun p hp => hk p hp ▸ h₃ p hp⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨⟨h₁,h₂⟩,fun p hp => (hk p hp).symm ▸ h₃ p hp⟩

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] (D : HeckeDiscrete X)

local notation "H" => AdelicGroupPoints F X.G
local notation "ρ" => canonicalL2RightAction F X.G centralSplitTorusCharacter D.reductive
local notation "hρ" => norm_canonicalL2RightAction D.reductive

private theorem selected {d : ℕ} {hs : SmoothOfRelativeDimension d X.G.X.hom}
    {ν : CanonicalInfinitesimalCharacter F X.G hs} {K A : Subgroup H} {u : H → ℂ}
    (p : D.Parts) (hp : p ∈ canonicalSelectedParts F X.G D.reductive hs ν K A u) :
    (∃ y ∈ (D.copyOf p).space, y ≠ 0 ∧ ∀ k ∈ K, ρ k y = y) ∧
      HasSphericalCharacter ρ K A u (D.copyOf p).space := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := InfiniteAdelicGroupPoints.smoothChartedSpace F X.G hs
  let := InfiniteAdelicGroupPoints.smoothLieGroup F X.G hs
  let : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F X.G) := LieGroup.of_le (n := ∞) (by simp)
  have hw := (D.copyOf p).irreducible
  have he : (⟨isotypicPart ρ hρ (D.copyOf p).space, _, hw, rfl⟩ : D.Parts) = p :=
    Subtype.ext (D.regular.part_model p)
  rw [← he] at hp
  unfold canonicalSelectedParts at hp
  have hsel := (isotypicPart_mem_selectedParts_iff hw).mp hp
  obtain ⟨y,hy,hn,hf,-⟩ := hsel.2.1
  exact ⟨⟨y,hy,hn,hf⟩,hsel.2.2.2⟩

end SphericalCopy

open SphericalCopy in
theorem heckeSphericalCopy : HeckeSphericalCopyStatement.{r} := by
  intro F _ _ X _ _ D Q q t c hcov p σ π hπ
  obtain ⟨U,hU⟩ := hπ.2.1
  let f : π.V →ₗ[ℂ] D.regular.E := (D.copyOf p.val).space.subtype.comp U.toLinearEquiv.toLinearMap
  have hinj : Function.Injective f := Subtype.val_injective.comp U.injective
  have he (g) (x) : f (π.π g x) = D.regular.ρ g (f x) := hU g x
  have hi (x y) : Inner.inner ℂ (f x) (f y) = Inner.inner ℂ x y := U.inner_map_map x y
  constructor
  · intro g x y
    rw [← hi, ← hi x y, he, he]
    exact inner_map_map_of_norm D.regular.isometry g (f x) (f y)
  intro S B hS hK h J
  obtain ⟨haway,hout⟩ := groups (X := X) B hS hK
  let K := CanonicalSelectedTrace.outside (G := X.G) X.U.K (finitePlacesIn S)
  have hf (x : π.V) : π.Fixed B.outsideUnits x ↔ ∀ k ∈ K, D.regular.ρ k (f x) = f x := by
    change π.Fixed (B.unitSubgroup : Set _) x ↔ _
    rw [hout]
    exact ⟨fun hx k hk => (he k x).symm.trans (congrArg f (hx k hk)),
      fun hx k hk => hinj ((he k x).trans (hx k hk))⟩
  have hvis (hv : D.Visible (finitePlacesIn S) p.val) := (hcov (finitePlacesIn S) h).2 p hv
  constructor
  · constructor
    · intro hv
      obtain ⟨a,ha⟩ := hvis hv
      obtain ⟨⟨y,hy,hn,hfix⟩,-⟩ := selected D p.val ha
      obtain ⟨x,hx⟩ := U.surjective ⟨y,hy⟩
      have hxy : f x = y := congrArg Subtype.val hx
      refine ⟨x,fun hz => hn ?_,(hf x).mpr ?_⟩
      · exact hxy.symm.trans ((congrArg f hz).trans (map_zero f))
      · rw [hxy]; exact hfix
    · rintro ⟨x,hn,hfix⟩
      have hsub : (D.copyOf p.val).space ≤ p.val.val := by
        exact (le_isotypicPart D.regular.isometry (D.copyOf p.val).irreducible).trans
          (D.regular.part_model p.val).le
      have hx : f x ∈ fixedIn D.regular.ρ p.val.val (K : Set _) :=
        ⟨hsub (U x).property, (hf x).mp hfix⟩
      intro hzero
      change fixedIn D.regular.ρ p.val.val (K : Set _) = ⊥ at hzero
      rw [hzero] at hx
      exact hn (hinj ((show f x = 0 from hx).trans (map_zero f).symm))
  intro hv
  obtain ⟨a,ha⟩ := hvis hv
  refine ⟨a,ha,?_⟩
  rw [hout,haway]
  intro g hg s hs x _ hx
  have hchar := (selected D p.val ha).2 g hg s hs (f x) (U x).property
    (fun k hk => (he k x).symm.trans (congrArg f (hx k hk)))
  apply hinj
  change f (∑ b ∈ s, π.π b x) = f ((J.label a.val).c g • x)
  rw [map_sum, map_smul]
  simp only [he]
  exact hchar

end Langlands.Stabilization.Global
