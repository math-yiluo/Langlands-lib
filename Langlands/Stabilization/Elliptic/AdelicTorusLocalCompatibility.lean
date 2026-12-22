import Langlands.Stabilization.Elliptic.AdelicTorusLocalization

/-! # Compatibility of adelic and local torus pairings -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Elliptic

open Global GroupScheme Galois Endoscopy Endoscopy.LocalDuality

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Restriction

variable {Γ Δ M : Type*} [Group Γ] [Group Δ] [AddCommGroup M]

/-- A character fixed by `Γ` is fixed by `Δ` acting through `d : Δ →* Γ`. -/
def restrictDual (ρ : Representation ℤ Γ M) (d : Δ →* Γ) : fixedDual ρ →* fixedDual (ρ.comp d) where
  toFun κ := ⟨κ.val, fun σ x => κ.property (d σ) x⟩
  map_one' := rfl
  map_mul' _ _ := rfl

end Restriction

section Local

variable (F : Type) [Field F] [NumberField F] (L : Type) [Field L] [Algebra F L]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- Components of the characters of `X_*(T)` fixed by a decomposition group. -/
abbrev LocalComponents {Δ : Type} [Group Δ] (d : Δ →* Gal(AlgebraicClosure F/F)) :=
  Components ((geometricAction F T).comp d)

/-- Restriction of a globally fixed character to a decomposition group, then its component. -/
def localComponent {Δ : Type} [Group Δ] (d : Δ →* Gal(AlgebraicClosure F/F)) :
    fixedDual (geometricAction F T) →* LocalComponents F T d :=
  (component ((geometricAction F T).comp d)).comp (restrictDual (geometricAction F T) d)

/-- Naturality of a family of local pairings `H¹(L, T) → π₀(T̂^{Γ_L})^D` along homomorphisms
of tori `f : T → U`: the pairing of `f_* c` with `κ_U` is the pairing of `c` with the
restriction `κ_T = κ_U ∘ f_*` on cocharacters. -/
def IsNaturalLocalPairing (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L)
    (e : ∀ T : CommGroupScheme (Spec (CommRingCat.of F)),
      LocalTorusH1 F L T →* (LocalComponents F T (decompositionMonoidHom L j) →* ℂˣ)) : Prop :=
  ∀ (T U : CommGroupScheme (Spec (CommRingCat.of F))) (f : T ⟶ U),
    IsTorus T.toGrp → IsTorus U.toGrp →
    ∀ (κT : fixedDual ((geometricAction F T).comp (decompositionMonoidHom L j)))
      (κU : fixedDual ((geometricAction F U).comp (decompositionMonoidHom L j))),
      (∀ x, κT.val (Multiplicative.ofAdd x) = κU.val (Multiplicative.ofAdd
        (x ≫ (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map f))) →
      ∀ (z : TwistedConjugacy.Cocycle Gal(AlgebraicClosure L/L) (LocalPoints F L T))
        (hz : IsLocallyConstant z.val)
        (z' : TwistedConjugacy.Cocycle Gal(AlgebraicClosure L/L) (LocalPoints F L U))
        (hz' : IsLocallyConstant z'.val),
        (∀ σ, z'.val σ = localPointMap F L f (z.val σ)) →
        e U (lcClass z' hz') (component _ κU) = e T (lcClass z hz) (component _ κT)

end Local

/-- A consequence of Kottwitz (1986), Corollary 2.5, pp. 376–377, for tori. There exist
natural bijective local pairings at finite and real places whose product on the components
of an adelic cocycle gives the value of any global isomorphism satisfying the normalization
in `GlobalTorusTateNakayamaStatement` on its image modulo diagonal points. -/
def AdelicTorusLocalCompatibilityStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
  ∃ (eF : ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (v : HeightOneSpectrum (𝓞 F)),
      LocalTorusH1 F (v.adicCompletion F) T →*
        (LocalComponents F T (finiteDecomposition F v) →* ℂˣ))
    (eR : ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (w : {w : NumberField.InfinitePlace F // w.IsReal}),
      LocalTorusH1 F w.1.Completion T →* (LocalComponents F T (realDecomposition F w) →* ℂˣ)),
    (∀ T : CommGroupScheme (Spec (CommRingCat.of F)), IsTorus T.toGrp →
      (∀ v, Function.Bijective (eF T v)) ∧ ∀ w, Function.Bijective (eR T w)) ∧
    (∀ v : HeightOneSpectrum (𝓞 F), IsNaturalLocalPairing F (v.adicCompletion F)
      ((PlaceEmbeddings.standard F).finite v) fun T => eF T v) ∧
    (∀ w : {w : NumberField.InfinitePlace F // w.IsReal}, IsNaturalLocalPairing F w.1.Completion
      ((PlaceEmbeddings.standard F).infinite w.1) fun T => eR T w) ∧
    ∀ T : CommGroupScheme (Spec (CommRingCat.of F)), IsTorus T.toGrp →
    ∀ e : TorusAdeleH1 F T ≃* (Components (geometricAction F T) →* ℂˣ),
      (∀ y κ v, e y (component (geometricAction F T) κ) = v ↔ HasAdelicTorusValue F T y κ v) →
      ∀ b, IsAdelicCocycle F T b →
      ∀ (z : TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F) (TorusAdeleQuotient F T))
        (hz : IsLocallyConstant z.val),
        (∀ σ, QuotientGroup.mk' (geometricDiagonal F T.toGrp).range (b σ) = z.val σ) →
      ∀ (S : Finset (HeightOneSpectrum (𝓞 F)))
        (cF : ∀ v : HeightOneSpectrum (𝓞 F), LocalTorusH1 F (v.adicCompletion F) T)
        (cR : ∀ w : {w : NumberField.InfinitePlace F // w.IsReal}, LocalTorusH1 F w.1.Completion T),
        (∀ v, IsFiniteComponent F T v b (cF v)) → (∀ w, IsRealComponent F T w b (cR w)) →
        (∀ v ∉ S, cF v = 1) →
        ∀ κ, e (lcClass z hz) (component (geometricAction F T) κ) =
          (∏ v ∈ S, eF T v (cF v) (localComponent F T (finiteDecomposition F v) κ)) *
            ∏ᶠ w, eR T w (cR w) (localComponent F T (realDecomposition F w) κ)

end Langlands.Stabilization.Elliptic
