import Langlands.Endoscopy.LocalDuality.TwistedFormStableTorusStatement
import Langlands.GroupScheme.Rational.TorusGaloisHilbert90Proof
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.Torus.ExistenceProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Torus.MaximalTransport

/-! # A maximal torus of a twisted form, on `K`-points of `G` -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj

universe u

namespace TwistedFormStableTorus

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- Homomorphisms of group schemes commute with the Galois action on `K`-points. -/
theorem affinePointsTarget_smul {G Q : GroupScheme (Spec (CommRingCat.of F))} (q : G ⟶ Q)
    (σ : K ≃ₐ[F] K) (g : G.affinePoints (CommAlgCat.of F K)) :
    G.affinePointsTarget q (CommAlgCat.of F K) (σ • g) =
      σ • G.affinePointsTarget q (CommAlgCat.of F K) g := by
  change G.affinePointsTarget q _ (GaloisPoint.conjugate F K G σ g) =
    GaloisPoint.conjugate F K Q σ _
  simp only [affinePointsTarget_apply, GaloisPoint.conjugate, affinePointMap_apply,
    Category.assoc]

/-- A closed subgroup is injective on rational points. -/
theorem rationalPoints_map_injective {R : Type u} [CommRing R]
    {H G : GroupScheme (Spec (CommRingCat.of R))} (f : H ⟶ G) (hf : IsClosedSubgroup f) :
    Function.Injective (rationalPoints.map f) := by
  have : IsClosedImmersion f.hom.hom.left := hf
  have : Mono f.hom.hom := Over.mono_of_mono_left _
  exact fun x y h => (cancel_mono f.hom.hom).mp h

end TwistedFormStableTorus

open TwistedFormStableTorus in
/-- A maximal `F`-torus of the twisted form `H`, transported to `K`-points of `G`. -/
theorem twistedFormStableTorus : TwistedFormStableTorusStatement.{u} := by
  classical
  intro F K _ _ _ _ _ G H _ _ _ _ e c hc
  have : Smooth H.X.hom := affineCartierSmooth F H inferInstance inferInstance
  obtain ⟨TH, i, hi⟩ := maximalTorusExistence F H
  let bF := Spec.map (CommRingCat.ofHom (algebraMap F K))
  let S := (CommGroupScheme.baseChange bF).obj TH
  let iK : S.toGrp ⟶ baseChanged F K H := (GroupScheme.baseChange bF).map i
  have hiK : IsMaximalTorus iK := (maximalTorusBaseChange F K H TH i hi.1 hi.2.1).mp hi
  let j := iK ≫ e.hom
  have hj : IsMaximalTorus j := hiK.comp_iso e
  let incl : affinePoints TH.toGrp (CommAlgCat.of F K) →* H.affinePoints (CommAlgCat.of F K) :=
    affinePointsTarget TH.toGrp i (CommAlgCat.of F K)
  let Ψe : H.affinePoints (CommAlgCat.of F K) →* G.affinePoints (CommAlgCat.of F K) :=
    (baseChangeCoeffEquiv F K G).toMonoidHom.comp ((rationalPoints.map e.hom).comp
      (baseChangeCoeffEquiv F K H).symm.toMonoidHom)
  let ψ := Ψe.comp incl
  have hψ (s : rationalPoints S.toGrp) :
      baseChangeCoeffEquiv F K G (rationalPoints.map j s) =
        ψ (baseChangeCoeffEquiv F K TH.toGrp s) := by
    change _ = baseChangeCoeffEquiv F K G (rationalPoints.map e.hom
      ((baseChangeCoeffEquiv F K H).symm
        (affinePointsTarget TH.toGrp i (CommAlgCat.of F K) (baseChangeCoeffEquiv F K TH.toGrp s))))
    rw [← baseChangeCoeffEquiv_map, MulEquiv.symm_apply_apply]
    rfl
  have hψinj : Function.Injective ψ := by
    intro x y hxy
    apply (baseChangeCoeffEquiv F K TH.toGrp).symm.injective
    apply rationalPoints_map_injective j hj.2.1
    apply (baseChangeCoeffEquiv F K G).injective
    rw [hψ, hψ, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, hxy]
  have hψσ (σ : K ≃ₐ[F] K) (y : affinePoints TH.toGrp (CommAlgCat.of F K)) :
      ψ (σ • y) = c σ * σ • ψ y * (c σ)⁻¹ := by
    change Ψe (incl (σ • y)) = c σ * σ • Ψe (incl y) * (c σ)⁻¹
    rw [show incl (σ • y) = σ • incl y from affinePointsTarget_smul i σ y]
    exact hc σ (incl y)
  have hTH : IsTorus TH.toGrp := hi.1
  obtain ⟨Δ₀, hΔ₀, h90⟩ := torusGaloisHilbert90 F K TH.toGrp hTH
  refine ⟨S, j, ψ.range, hj, fun x => ?_, ?_, Δ₀, hΔ₀, ?_⟩
  · constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(baseChangeCoeffEquiv F K TH.toGrp).symm y, by
        rw [hψ, MulEquiv.apply_symm_apply]⟩
    · rintro ⟨s, rfl⟩
      exact ⟨baseChangeCoeffEquiv F K TH.toGrp s, (hψ s).symm⟩
  · rintro σ x ⟨y, rfl⟩
    exact ⟨σ • y, hψσ σ y⟩
  · intro Δ hΔ hΔΔ₀ a ha haT hcoc
    choose a' ha' using haT
    have hla : IsLocallyConstant a' := by
      let g : G.affinePoints (CommAlgCat.of F K) → affinePoints TH.toGrp (CommAlgCat.of F K) :=
        fun x => if hx : x ∈ ψ.range then Classical.choose hx else 1
      have hg : a' = g ∘ a := by
        funext σ
        apply hψinj
        have hx : a σ ∈ ψ.range := ⟨a' σ, ha' σ⟩
        simp only [Function.comp_apply, g, hx, ↓reduceDIte]
        rw [ha' σ, Classical.choose_spec hx]
      rw [hg]
      exact ha.comp g
    have hcoc' : ∀ δ ∈ Δ, ∀ ε ∈ Δ, a' (δ * ε) = a' δ * δ • a' ε := by
      intro δ hδ ε hε
      apply hψinj
      rw [map_mul, hψσ, ha', ha', ha', hcoc δ hδ ε hε]
    obtain ⟨t, ht⟩ := h90 Δ hΔ hΔΔ₀ a' hla hcoc'
    refine ⟨ψ t, ⟨t, rfl⟩, fun δ hδ => ?_⟩
    rw [← ha', ht δ hδ, map_mul, map_inv, hψσ]

end Langlands.Endoscopy.LocalDuality
