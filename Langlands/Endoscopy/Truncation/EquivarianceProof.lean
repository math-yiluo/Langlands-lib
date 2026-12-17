import Langlands.Endoscopy.Truncation.Equivariance
import Langlands.Endoscopy.Truncation.PairTransportProof
import Langlands.Global.ArthurTruncationFixedPoint
import Langlands.Global.ArthurTruncationFinitenessProof

/-! # Equivariance of Arthur truncation under compatible automorphisms -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Endoscopy.Truncation

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces RationalPullback

universe u

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}

local notation "Δ" => simpleRelativeRoots i ν
local notation "X" => characterLattice T
local notation "Γ" => rationalSubgroup F G
local notation "A" => AdelicGroupPoints F G

section RightTranslate

omit [Mono i.hom.hom.left] in
/-- Right translation of the function moves the evaluation point of its constant term. -/
theorem constantTerm_rightTranslate (J : Set X) (φ : A → ℂ) (g y : A) :
    constantTerm F i ν J (fun z => φ (z * g)) y = constantTerm F i ν J φ (y * g) := by
  unfold constantTerm AdelicGroupPoints.subgroupConstantTerm
  simp only [mul_assoc]

omit [Mono i.hom.hom.left] in
/-- Right translation of the function moves the evaluation point of the convergence condition. -/
theorem hasConstantTerm_rightTranslate (J : Set X) (φ : A → ℂ) (g y : A) :
    HasConstantTerm F i ν J (fun z => φ (z * g)) y ↔ HasConstantTerm F i ν J φ (y * g) := by
  unfold HasConstantTerm
  simp only [mul_assoc]

omit [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
/-- A locally bounded `G(F)`-invariant function is invariant under each rational parabolic. -/
theorem isLocallyBoundedInvariant_parabolic (J : Set X) {φ : A → ℂ}
    (hφ : IsLocallyBoundedInvariant Γ φ) :
    IsLocallyBoundedInvariant (parabolicRationalImage (F := F) (Standard.parabolicHom i ν J))
      φ := by
  rw [parabolicRationalImage_eq_rationalImage]
  exact ⟨hφ.1, hφ.2.1, fun g hg => hφ.2.2 g (rationalImage_le_rationalSubgroup _ hg)⟩

end RightTranslate

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (D : RelativeRootReflectionData i)
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "H₀" => height hi hK hρ
local notation "τ̂" => ArthurRelative.tauHat hG hi ν D
local notation "Λ₀" => truncation hG hi D hK hρ

/-- The inner coset sum of the truncation for the standard parabolic with simple roots `J`. -/
def cosetSum (J : Set X) (p : V T) (φ : A → ℂ) (x : A) : ℂ :=
  ∑' c : ParabolicRationalCosets F (Standard.parabolicHom i ν J),
    constantTerm F i ν J φ (((Quotient.out c : Γ) : A) * x) *
      (τ̂ J Δ (H₀ (((Quotient.out c : Γ) : A) * x) - p) : ℂ)

/-- The truncation as the signed sum of its coset sums. -/
theorem truncation_eq_sum (p : V T) (φ : A → ℂ) (x : A) :
    Λ₀ p φ x = ∑ S ∈ (simpleFinset ν hG hi).powerset,
      (-1 : ℂ) ^ ((simpleFinset ν hG hi).card - S.card) *
        cosetSum hG hi D hK hρ (S : Set X) p φ x := rfl

/-- Transport of one coset sum along a coset equivalence that follows `b` on representatives. -/
theorem cosetSum_transport (hν : IsGenericCocharacter i ν) (b : A ≃ₜ* A)
    (σ : X ≃ₗ[ℤ] X) (w : V T ≃ₗ[ℝ] V T) (hsimple : σ '' Δ = Δ)
    (hheight : ∀ x, H₀ (b x) = w (H₀ x))
    (hcone : ∀ J ⊆ Δ, ∀ v, τ̂ (σ '' J) Δ (w v) = τ̂ J Δ v)
    (hpres : ∀ x, b x ∈ Γ ↔ x ∈ Γ) {J : Set X} (hJ : J ⊆ Δ)
    (c : ParabolicRationalCosets F (Standard.parabolicHom i ν J) ≃
      ParabolicRationalCosets F (Standard.parabolicHom i ν (σ '' J)))
    (hc : ∀ (δ δ' : Γ), δ'.val = b δ.val → c (Quotient.mk _ δ) = Quotient.mk _ δ')
    (f g : A → ℂ) (hg : ∀ r ∈ Γ, ∀ y, g (r * y) = g y) (c₀ : ℂ) (p : V T) (x : A)
    (hfg : ∀ δ ∈ Γ, constantTerm F i ν J f (δ * x) =
      c₀ * constantTerm F i ν (σ '' J) g (b (δ * x))) :
    cosetSum hG hi D hK hρ J p f x = c₀ * cosetSum hG hi D hK hρ (σ '' J) (w p) g (b x) := by
  have hσJ : σ '' J ⊆ Δ := hsimple ▸ Set.image_mono hJ
  unfold cosetSum
  rw [← c.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun q => ?_
  let δ : Γ := Quotient.out q
  let δ' : Γ := Quotient.out (c q)
  have hq : c q = Quotient.mk _ ⟨b δ.val, (hpres _).mpr δ.property⟩ := by
    conv_lhs => rw [← Quotient.out_eq q]
    exact hc _ _ rfl
  have hrel : QuotientGroup.rightRel
      (parabolicRationalSubgroup F (Standard.parabolicHom i ν (σ '' J))) δ'
      ⟨b δ.val, (hpres _).mpr δ.property⟩ :=
    Quotient.exact ((Quotient.out_eq (c q)).trans hq)
  rw [QuotientGroup.rightRel_apply] at hrel
  have hr : b δ.val * (δ'.val)⁻¹ ∈
      parabolicRationalImage (Standard.parabolicHom i ν (σ '' J)) :=
    ⟨_, hrel, rfl⟩
  have hmul : b δ.val * (δ'.val)⁻¹ * (δ'.val * b x) = b (δ.val * x) := by
    rw [map_mul]
    group
  have hk := Idempotence.truncationKernel_parabolicRational_mul hG hi hν D hK hρ hσJ (w p) g hg
    hr (δ'.val * b x)
  rw [hmul] at hk
  change constantTerm F i ν J f (δ.val * x) * (τ̂ J Δ (H₀ (δ.val * x) - p) : ℂ) =
    c₀ * (constantTerm F i ν (σ '' J) g (δ'.val * b x) *
      (τ̂ (σ '' J) Δ (H₀ (δ'.val * b x) - w p) : ℂ))
  rw [← hk, hfg δ.val δ.property, hheight, ← map_sub, hcone J hJ, mul_assoc]

/-- Reindexing the standard parabolics by `σ` transports the whole truncation. -/
theorem truncation_transport (hν : IsGenericCocharacter i ν) (b : A ≃ₜ* A)
    (σ : X ≃ₗ[ℤ] X) (w : V T ≃ₗ[ℝ] V T) (hsimple : σ '' Δ = Δ)
    (hheight : ∀ x, H₀ (b x) = w (H₀ x))
    (hcone : ∀ J ⊆ Δ, ∀ v, τ̂ (σ '' J) Δ (w v) = τ̂ J Δ v)
    (hpres : ∀ x, b x ∈ Γ ↔ x ∈ Γ)
    (hcos : ∀ J ⊆ Δ, ∃ c : ParabolicRationalCosets F (Standard.parabolicHom i ν J) ≃
      ParabolicRationalCosets F (Standard.parabolicHom i ν (σ '' J)),
      ∀ (δ δ' : Γ), δ'.val = b δ.val → c (Quotient.mk _ δ) = Quotient.mk _ δ')
    (f g : A → ℂ) (hg : ∀ r ∈ Γ, ∀ y, g (r * y) = g y) (c₀ : ℂ) (p : V T) (x : A)
    (hfg : ∀ J ⊆ Δ, ∀ δ ∈ Γ, constantTerm F i ν J f (δ * x) =
      c₀ * constantTerm F i ν (σ '' J) g (b (δ * x))) :
    Λ₀ p f x = c₀ * Λ₀ (w p) g (b x) := by
  have hcoe : ((simpleFinset ν hG hi : Finset X) : Set X) = Δ := by
    ext α
    exact mem_simpleFinset hG hi
  rw [truncation_eq_sum, truncation_eq_sum, Finset.mul_sum]
  refine Finset.sum_equiv (Equiv.finsetCongr σ.toEquiv) (fun S => ?_) (fun S hS => ?_)
  · rw [Finset.mem_powerset, Finset.mem_powerset, ← Finset.coe_subset, ← Finset.coe_subset,
      Equiv.finsetCongr_apply, Finset.coe_map, hcoe]
    conv_rhs => rw [← hsimple]
    exact (Set.image_subset_image_iff σ.injective).symm
  · have hSΔ : (S : Set X) ⊆ Δ := by
      rw [← hcoe]
      exact Finset.coe_subset.mpr (Finset.mem_powerset.mp hS)
    obtain ⟨c, hc⟩ := hcos _ hSΔ
    have hcard : ((Equiv.finsetCongr σ.toEquiv) S).card = S.card := Finset.card_map _
    have hS' : (((Equiv.finsetCongr σ.toEquiv) S : Finset X) : Set X) = σ '' (S : Set X) :=
      Finset.coe_map _ _
    rw [hcard, hS', cosetSum_transport hG hi D hK hρ hν b σ w hsimple hheight hcone hpres hSΔ c
      hc f g hg c₀ p x (hfg _ hSΔ)]
    ring

omit [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
/-- The height is right invariant under the chosen compact. -/
theorem height_mul_mem (y k : A) (hk : k ∈ K) : H₀ (y * k) = H₀ y := by
  change toA0 _ hρ (hK.height (y * k)) = toA0 _ hρ (hK.height y)
  rw [hK.height_mul_right y hk]

/-- Right translation by an element preserving heights commutes with truncation. -/
theorem truncation_rightTranslate (p : V T) (φ : A → ℂ) (g y : A)
    (hg : ∀ z, H₀ (z * g) = H₀ z) :
    Λ₀ p (fun z => φ (z * g)) y = Λ₀ p φ (y * g) := by
  rw [truncation_eq_sum, truncation_eq_sum]
  refine Finset.sum_congr rfl fun S _ => congrArg _ (tsum_congr fun c => ?_)
  rw [constantTerm_rightTranslate, ← mul_assoc, hg]

/-- Equivariance for a map of arguments transporting every matched pair of standard indices. -/
theorem equivariant_of_transports (hν : IsGenericCocharacter i ν) (b : A ≃ₜ* A)
    (σ : X ≃ₗ[ℤ] X) (w : V T ≃ₗ[ℝ] V T) (hsimple : σ '' Δ = Δ)
    (hheight : ∀ x, H₀ (b x) = w (H₀ x))
    (hcone : ∀ J ⊆ Δ, ∀ v, τ̂ (σ '' J) Δ (w v) = τ̂ J Δ v)
    (hpres : ∀ x, b x ∈ Γ ↔ x ∈ Γ)
    (hpair : ∀ J ⊆ Δ, TransportsPair i ν b J (σ '' J)) :
    Equivariant hG hi D hK hρ b w := by
  have hb : ∀ x, b.toMulEquiv.symm x ∈ Γ ↔ x ∈ Γ := fun x => by
    rw [← hpres]
    exact Iff.of_eq (congrArg (· ∈ Γ) (b.apply_symm_apply x))
  refine ⟨hb, ?_⟩
  intro ω hω hωc hrad d a φ hφ p x
  have hσ (J : Set X) (hJ : J ⊆ Δ) : σ '' J ⊆ Δ := hsimple ▸ Set.image_mono hJ
  have hU : (action Γ b.toMulEquiv.symm hb ω hω d a φ).val =
      weighted b.toMulEquiv ω a φ.val := by
    funext g
    exact action_apply Γ b.toMulEquiv.symm hb ω hω d a φ g
  have hroots (S : Finset X) (hS : S ∈ (simpleFinset ν hG hi).powerset) : (S : Set X) ⊆ Δ :=
    fun α hα => (mem_simpleFinset hG hi).mp ((Finset.mem_powerset.mp hS) hα)
  have hfin (q : V T) (y : A) (S : Finset X) (hS : S ∈ (simpleFinset ν hG hi).powerset) :=
    truncationFiniteness F G T i ν hG hi hν D K hK hρ S hS q y
  have hCT (S : Finset X) (hS : S ∈ (simpleFinset ν hG hi).powerset) (y : A) :
      HasConstantTerm F i ν (S : Set X) φ.val y :=
    hasConstantTerm_of_locallyBoundedInvariant hG hi hν (hroots S hS)
      (isLocallyBoundedInvariant_parabolic _ hφ) y
  have hψ : ∀ r ∈ Γ, ∀ y, φ.val (r * y * b a) = φ.val (y * b a) := fun r hr y => by
    rw [mul_assoc]
    exact hφ.2.2 r hr _
  have hmain : Λ₀ p (weighted b.toMulEquiv ω a φ.val) x =
      (ω (b (x * a)) : ℂ) * Λ₀ (w p) (fun y => φ.val (y * b a)) (b x) := by
    refine truncation_transport hG hi D hK hρ hν b σ w hsimple hheight hcone hpres
      (fun J hJ => (hpair J hJ).1) _ _ hψ _ p x (fun J hJ δ hδ => ?_)
    obtain ⟨-, -, heq⟩ := (hpair J hJ).2 ω hωc hω (hrad _ (hσ J hJ)) φ.val hφ a (δ * x)
    have hω' : ω (b (δ * x * a)) = ω (b (x * a)) := by
      rw [mul_assoc, map_mul b, map_mul ω, hω _ ((hpres δ).mpr hδ), one_mul]
    rw [heq, constantTerm_rightTranslate, ← map_mul b (δ * x) a, hω']
  have hK' (ha : a ∈ K) : Λ₀ (w p) (fun y => φ.val (y * b a)) (b x) =
      Λ₀ (w p) φ.val (b (x * a)) := by
    rw [truncation_rightTranslate, map_mul]
    intro z
    have hz : z * b a = b (b.symm z * a) := by
      rw [map_mul, ContinuousMulEquiv.apply_symm_apply]
    rw [hz, hheight, height_mul_mem hi hK hρ _ _ ha, ← hheight, ContinuousMulEquiv.apply_symm_apply]
  dsimp only
  rw [hU]
  refine ⟨?_, ?_, hmain, fun ha => ⟨?_, ?_, fun hwp => ?_⟩⟩
  · intro S hS
    exact ⟨fun y => ((hpair _ (hroots S hS)).2 ω hωc hω (hrad _ (hσ _ (hroots S hS))) φ.val hφ
      a y).1, hfin p x S hS⟩
  · intro S hS
    exact ⟨fun y => (hasConstantTerm_rightTranslate _ _ _ _).mpr (hCT S hS _),
      hfin (w p) (b x) S hS⟩
  · intro S hS
    exact ⟨hCT S hS, hfin (w p) (b (x * a)) S hS⟩
  · rw [hmain, hK' ha]
    rfl
  · rw [hmain, hK' ha, hwp]
    rfl

/-- Equivariance for a compatible automorphism. -/
theorem equivariant_of_compatible (hν : IsGenericCocharacter i ν) (e : G ≅ G)
    (σ : X ≃ₗ[ℤ] X) (w : V T ≃ₗ[ℝ] V T) (hc : Compatible hG hi D hK hρ e σ w) :
    Equivariant hG hi D hK hρ (adelicPointsIso F e) w := by
  obtain ⟨hpres, htrans⟩ := pairTransport hG hi hν e
  refine equivariant_of_transports hG hi D hK hρ hν _ σ w hc.simple hc.height_map hc.cone hpres
    fun J hJ => htrans J (σ '' J) hJ (hc.simple ▸ Set.image_mono hJ) (hc.pairs J hJ)

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- The identity automorphism acts trivially on adelic points. -/
theorem adelicPointsIso_refl : adelicPointsIso F (Iso.refl G) = ContinuousMulEquiv.refl A := by
  ext x
  simp [GroupScheme.affinePointsTarget_apply]

omit [LocallyOfFiniteType G.X.hom] in
/-- The identity automorphism with the identity maps is compatible. -/
theorem compatible_refl :
    Compatible hG hi D hK hρ (Iso.refl G) (LinearEquiv.refl ℤ X) (LinearEquiv.refl ℝ (V T)) := by
  have hcomap (V : SubgroupFunctor G) : V.comap (Iso.refl G).hom = V :=
    le_antisymm (fun T x hx => by simpa [SubgroupFunctor.mem_comap] using hx)
      (fun T x hx => by simpa [SubgroupFunctor.mem_comap] using hx)
  have hid (J : Set X) : ⇑(LinearEquiv.refl ℤ X) '' J = J := by
    ext α
    simp
  refine ⟨hid _, fun J _ => ?_, fun x => ?_, fun J _ v => by rw [hid]; rfl⟩
  · rw [hid]
    exact ⟨hcomap _, hcomap _⟩
  · rw [adelicPointsIso_refl]
    rfl

/-- **Equivariance of Arthur truncation** for compatible automorphisms and for the identity. -/
theorem equivariance : EquivarianceStatement.{u} := by
  intro F _ _ G _ _ T i _ ν K hG hi hν D hK hρ
  refine ⟨fun e σ w hc => equivariant_of_compatible hG hi D hK hρ hν e σ w hc, ?_⟩
  have h := equivariant_of_compatible hG hi D hK hρ hν _ _ _ (compatible_refl hG hi D hK hρ)
  rwa [adelicPointsIso_refl] at h

end Langlands.Endoscopy.Truncation
