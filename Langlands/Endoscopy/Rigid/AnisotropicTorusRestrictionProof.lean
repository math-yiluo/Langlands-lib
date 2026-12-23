import Langlands.Endoscopy.Rigid.CorollaryStatement
import Langlands.Endoscopy.Rigid.AnisotropicTorusH2
import Langlands.Endoscopy.Rigid.TorusRigidCocycle
import Langlands.Endoscopy.Rigid.LevelProjSepClosedProof
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof

/-! # Kaletha's Corollary 3.7(1): surjectivity of the restriction for anisotropic maximal tori -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Transgression
open scoped _root_.CategoryTheory.MonObj

universe u

namespace AnisotropicTorusRestriction

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

/-- A field with a local invariant has characteristic zero. -/
theorem charZero_of_isLocalInvariant
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers} (hinv : IsLocalInvariant F K inv) :
    CharZero F := by
  cases hinv with
  | nonarchimedean v t hF h0 => exact h0
  | archimedean hF =>
    rcases hF with hF | hF
    · obtain ⟨e⟩ := hF
      exact e.toRingHom.charZero
    · obtain ⟨e⟩ := hF
      exact e.toRingHom.charZero

/-- The `u`-valued `2`-cochain `ξ_s(σ, τ) = s(σ) s(τ) s(στ)⁻¹` of a section `s` of `W → Γ` is a
`2`-cocycle. -/
theorem smul_xi_mul (W : UExtension F K) {s : (K ≃ₐ[F] K) → W.carrier}
    {ξ : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K} (hproj : ∀ σ, W.proj (s σ) = σ)
    (hξ : ∀ σ τ, W.incl (ξ σ τ) = s σ * s τ * (s (σ * τ))⁻¹) (σ τ ρ : K ≃ₐ[F] K) :
    σ • ξ τ ρ * ξ σ (τ * ρ) = ξ σ τ * ξ (σ * τ) ρ := by
  apply W.injective_incl
  have hc : ∀ x, W.incl (σ • x) = s σ * W.incl x * (s σ)⁻¹ := fun x => by
    rw [W.conj_incl, hproj]
  rw [map_mul, map_mul, hc, hξ, hξ, hξ, hξ, mul_assoc σ τ ρ]
  group

/-- For a section `s` of `W → Γ`, the `2`-cochain `ξ_s` is continuous. -/
theorem continuous_xi (W : UExtension F K) {s : (K ≃ₐ[F] K) → W.carrier}
    {ξ : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K} (hs : Continuous s)
    (hξ : ∀ σ τ, W.incl (ξ σ τ) = s σ * s τ * (s (σ * τ))⁻¹) :
    Continuous fun p : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) => ξ p.1 p.2 := by
  rw [(isClosedEmbedding_incl W).toIsEmbedding.toIsInducing.continuous_iff]
  have h : (W.incl ∘ fun p : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) => ξ p.1 p.2) =
      fun p => s p.1 * s p.2 * (s (p.1 * p.2))⁻¹ := funext fun p => hξ p.1 p.2
  rw [h]
  exact ((hs.comp continuous_fst).mul (hs.comp continuous_snd)).mul
    (hs.comp (continuous_fst.mul continuous_snd)).inv

end AnisotropicTorusRestriction

open AnisotropicTorusRestriction in
/-- **Kaletha, Corollary 3.7(1).** If the connected reductive group `G` over a local field `F`
has an anisotropic maximal torus, the restriction `H¹(u → W, Z → G) → Hom(u, Z)^Γ` is surjective,
for every finite central `Z → G`. -/
theorem anisotropicTorusRestriction : AnisotropicTorusRestrictionStatement.{u} := by
  rintro F K _ _ _ _ inv hinv W hW G Z z _ hG hz _ ⟨T, i, hi, hTa⟩
  classical
  have : CharZero F := charZero_of_isLocalInvariant hinv
  obtain ⟨s, ξ, hs, hproj, hξ, -⟩ := hW
  let D : W.SectionDatum := ⟨s, ξ, hs, hproj, hξ⟩
  -- the `K`-points of the maximal torus
  let iK := GroupScheme.affinePointsTarget T.toGrp i (CommAlgCat.of F K)
  have hiK : ∀ (σ : K ≃ₐ[F] K) (g : affinePoints T.toGrp (CommAlgCat.of F K)),
      iK (σ • g) = σ • iK g := affinePointsTarget_smul i
  have : Mono i.hom.hom.left := hi.2.1.mono
  have hinj : Function.Injective iK := fun x y h =>
    Over.OverMorphism.ext ((cancel_mono i.hom.hom.left).1 (congrArg CommaMorphism.left h))
  -- `Z(K)` lies in `T(K)`, since `T` is its own centralizer
  have hZT : pointSubgroup K z ≤ iK.range := by
    rintro _ ⟨x, rfl⟩
    have hmem : Z.affinePointsTarget z (CommAlgCat.of F K) x ∈
        (torusCentralizer i).carrier _ := fun V a t => hz _ x V a (t ≫ i.hom.hom)
    rw [maximalTorusCentralizer F G hG T i hi] at hmem
    obtain ⟨y, hy⟩ := hmem
    exact ⟨y, hy⟩
  intro φ
  have hrange : ∀ x, φ.val x ∈ iK.range := fun x => hZT (φ.property.2.1 x)
  -- `φ` as a homomorphism to `T(K)`
  let eT := MonoidHom.ofInjective hinj
  let φT : U F K →* affinePoints T.toGrp (CommAlgCat.of F K) :=
    eT.symm.toMonoidHom.comp (φ.val.codRestrict iK.range hrange)
  have hφT : ∀ x, iK (φT x) = φ.val x := fun x =>
    MonoidHom.apply_ofInjective_symm hinj _
  have halg : IsAlgebraicHom φT := by
    obtain ⟨l, ψ, hψ⟩ := φ.property.1
    have hψr : ∀ y, ψ y ∈ iK.range := fun y => by
      obtain ⟨x, rfl⟩ := levelProjSurjectiveViaSepClosed F K l y
      have hx := hrange x
      rw [hψ] at hx
      exact hx
    refine ⟨l, eT.symm.toMonoidHom.comp (ψ.codRestrict iK.range hψr), ?_⟩
    refine MonoidHom.ext fun x => hinj ?_
    rw [hφT]
    refine (congrArg (fun f : U F K →* _ => f x) hψ).trans ?_
    exact (MonoidHom.apply_ofInjective_symm hinj ⟨ψ (levelProj l x), hψr _⟩).symm
  have hφTσ : ∀ (σ : K ≃ₐ[F] K) (x : U F K), φT (σ • x) = σ • φT x := fun σ x =>
    hinj (by rw [hφT, hiK, hφT, φ.property.2.2])
  let ZT := (pointSubgroup K z).comap iK
  let φT' : InvariantHom F K ZT :=
    ⟨φT, halg, fun x => by
      change iK (φT x) ∈ pointSubgroup K z
      rw [hφT]
      exact φ.property.2.1 x, hφTσ⟩
  -- `φ_T ∘ ξ_s` is a `2`-cocycle in `T(K)`, hence a coboundary
  have hcoc : IsTwoCocycle fun σ τ => φT (ξ σ τ) := by
    refine ⟨(IsAlgebraicHom.isLocallyConstant halg).comp_continuous (continuous_xi W hs hξ),
      fun σ τ ρ => ?_⟩
    change σ • φT (ξ τ ρ) * φT (ξ σ (τ * ρ)) = φT (ξ σ τ) * φT (ξ (σ * τ) ρ)
    rw [← hφTσ, ← map_mul, smul_xi_mul W hproj hξ, map_mul]
  obtain ⟨b, hlc, hb⟩ :=
    AnisotropicTorusH2.isTwoCoboundary_of_isAnisotropic F K hinv T hi.1 hTa hcoc
  let zT := sectionCocycle D φT' b hlc hb
  refine ⟨RigidH1.mk W (mapRigidCocycle W iK hiK (fun _ hg => hg) zT), Subtype.ext ?_⟩
  refine MonoidHom.ext fun x => ?_
  have h := congrArg (fun f : U F K →* _ => f x) (restrictCocycle_sectionCocycle D φT' b hlc hb)
  change iK (zT.val.val (W.incl x)) = φ.val x
  exact (congrArg iK h).trans (hφT x)

end Langlands.Endoscopy.Rigid
