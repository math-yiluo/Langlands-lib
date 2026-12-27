import Langlands.Endoscopy.Rigid.TransferFactor
import Langlands.Endoscopy.TransferFactor.Whittaker

/-! # The factor (5.1) only sees strongly regular points

Two facts used to apply Kaletha's Proposition 5.6 (Kaletha 2016, §5.3) to transfer factors
that are only known at strongly regular points, such as the Whittaker normalized factors of
`Langlands.Endoscopy.TransferFactor.Whittaker`:

* `IsTransferFactorAt.isWhittakerNormalized`: a transfer factor in the normalization of
  Langlands–Shelstad (3.7) at a pair with admissible choices `c̄` is `λ Δ_0` at every strongly
  regular pair, with `λ = Δ(γ̄_H, γ̄_G) / Δ_0(γ̄_H, γ̄_G)`;
* the point `δ ∈ G(F)` of `IsRigidFactorTerms` is strongly regular, because the points of the
  maximal torus `S` map bijectively onto its centralizer in `G(K)`
  (`IsRigidFactorTerms.exists_isStronglyRegularPoint`); hence the terms and the values of (5.1)
  only depend on `Δ(γ, ·)` at strongly regular points (`IsRigidFactorTerms.congr_stronglyRegular`,
  `IsRigidFactorValue.congr_stronglyRegular`). -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data
open Langlands.Endoscopy.TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u

section Factor

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n} {D : EndoscopicDatum L aL} {q : W →* (K ≃ₐ[F] K)}
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {a₀ : AlgebraicFundamentalGroup.Choice F G} [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] {dsc : GaloisPinningData F K a₀.cover}
  {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K H}
  {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
  {pair : TorusPairingFamily F K W} {art : Subgroup W → W → Kˣ}
  {jH : PinnedDualTorus dH →* ComplexGL L.n} {s₀ sH : W → ComplexGL L.n}
  {v : AbsoluteValue F ℝ}

/-- A transfer factor at a pair `(γ̄_H, γ̄_G)` with admissible choices `c̄` is `λ Δ_0` at every
strongly regular pair, with `λ = Δ(γ̄_H, γ̄_G) / Δ_0(γ̄_H, γ̄_G)` computed with `c̄`. -/
theorem _root_.Langlands.Endoscopy.TransferFactor.IsTransferFactorAt.isWhittakerNormalized
    {Δ : affinePoints H (CommAlgCat.of F F) → affinePoints G (CommAlgCat.of F F) → ℂ}
    {γH' : affinePoints H (CommAlgCat.of F F)} {γG' : affinePoints G (CommAlgCat.of F F)}
    {c' : QuasiSplitChoice F K L G H}
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH' γG' c')
    (h : IsTransferFactorAt D q a₀ dsc dG dH ℓ pair art jH s₀ sH v Δ γH' γG') :
    IsWhittakerNormalized D q a₀ dsc dG dH ℓ pair art jH s₀ sH v
      (Δ γH' γG' / deltaZero D q a₀ dsc pair s₀ sH v γG' c') Δ := by
  intro γH γG c _ hc
  rw [h γH γG c c' hc hc']
  ring

end Factor

section Regular

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- A point `δ ∈ G(F)` is strongly regular when the points of a maximal torus `i_S : S → G`
map bijectively onto the centralizer of `δ` in `G(K)`, through a homomorphism `κ` that is `i_S`
on points. These are conditions of `IsRigidFactorTerms`. -/
theorem isStronglyRegularPoint_of_centralizer {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] {δ : affinePoints G (CommAlgCat.of F F)} {δK : RationalPoint K G}
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {iS : S.toGrp ⟶ G}
    {κ : affinePoints S.toGrp (CommAlgCat.of F K) →* ↥(pointCentralizer δK.val)}
    (hδ : δK.val = G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F K)) δ)
    (hiS : IsMaximalTorus iS) (hκ : Function.Bijective κ)
    (hκi : ∀ x, (κ x : G.affinePoints (CommAlgCat.of F K)) =
      affinePointsTarget S.toGrp iS (CommAlgCat.of F K) x) :
    IsStronglyRegularPoint F K δ := by
  refine ⟨S, iS, hiS, fun g => ?_⟩
  change g * G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F K)) δ =
      G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F K)) δ * g ↔ _
  rw [← hδ, MonoidHom.mem_range]
  constructor
  · intro hg
    obtain ⟨x, hx⟩ := hκ.2 ⟨g, Subgroup.mem_centralizer_singleton_iff.mpr hg⟩
    exact ⟨x, by rw [← hκi x, hx]⟩
  · rintro ⟨x, rfl⟩
    rw [← hκi x]
    exact Subgroup.mem_centralizer_singleton_iff.mp (κ x).2

end Regular

section Terms

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K] [IsGalois F K]
  {W : UExtension F K} {iotaT : TorusFamily W}
  {hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i)}
  {XG : ReductiveObject F} [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
  {hXG : XG.IsValid K} {dG : GaloisPinningData F K XG.G}
  {XH : ReductiveObject F} [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
  [IsAffineHom XH.Gbar.X.hom] {hXH : XH.IsValid K} {dH : GaloisPinningData F K XH.G}
  {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
  {s : ReductiveDualPlus hXH} {t : RigidInnerTwist W XG.G XG.z}
  {gH : affinePoints XH.G (CommAlgCat.of F F)} {δ' : t.target.affinePoints (CommAlgCat.of F F)}

/-- The first term of (5.1) is `Δ(γ, δ)` at a strongly regular `δ ∈ G(F)`. -/
theorem IsRigidFactorTerms.exists_isStronglyRegularPoint
    {Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ}
    {a : ℂ} {b : ℂˣ}
    (h : IsRigidFactorTerms iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH δ' a b) :
    ∃ δ : affinePoints XG.G (CommAlgCat.of F F), IsStronglyRegularPoint F K δ ∧ a = Δ gH δ := by
  obtain ⟨δ, δK, d, XS, hXS, ζS, iS, TH, iH, f, δH, κ, hκσ, hκZ, c, jbar, sS,
    h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, hsS, ha, hb⟩ := h
  exact ⟨δ, isStronglyRegularPoint_of_centralizer h₁ h₃ h₁₀ h₁₁, ha⟩

/-- The terms of (5.1) only see `Δ(γ, ·)` at strongly regular points: two functions that agree
there have the same terms. -/
theorem IsRigidFactorTerms.congr_stronglyRegular
    {Δ₁ Δ₂ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ}
    (hΔ : ∀ δ, IsStronglyRegularPoint F K δ → Δ₁ gH δ = Δ₂ gH δ) {a : ℂ} {b : ℂˣ}
    (h : IsRigidFactorTerms iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ₁ gH δ' a b) :
    IsRigidFactorTerms iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ₂ gH δ' a b := by
  obtain ⟨δ, δK, d, XS, hXS, ζS, iS, TH, iH, f, δH, κ, hκσ, hκZ, c, jbar, sS,
    h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, hsS, ha, hb⟩ := h
  exact ⟨δ, δK, d, XS, hXS, ζS, iS, TH, iH, f, δH, κ, hκσ, hκZ, c, jbar, sS,
    h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, hsS,
    by rw [ha, hΔ δ (isStronglyRegularPoint_of_centralizer h₁ h₃ h₁₀ h₁₁)], hb⟩

/-- The values of (5.1) only see `Δ(γ, ·)` at strongly regular points. -/
theorem IsRigidFactorValue.congr_stronglyRegular
    {Δ₁ Δ₂ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ}
    (hΔ : ∀ δ, IsStronglyRegularPoint F K δ → Δ₁ gH δ = Δ₂ gH δ) {w : ℂ}
    (h : IsRigidFactorValue iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ₁ gH δ' w) :
    IsRigidFactorValue iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ₂ gH δ' w := by
  obtain ⟨a, b, hab, rfl⟩ := h
  exact ⟨a, b, hab.congr_stronglyRegular hΔ, rfl⟩

end Terms

end Langlands.Endoscopy.Rigid
