import Langlands.Endoscopy.TwistedTransferFactor.Lambda
import Langlands.Endoscopy.TwistedTransferFactor.OmegaProof
import Langlands.Endoscopy.TwistedTransferFactor.ZTwistProof

/-! # Restriction of the twisting cocycle and the auxiliary character

The auxiliary kernel is an induced torus. The torus correspondence
therefore applies to the kernel, and restriction of a reductive character uses the pullback law
obtained by descent.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor

open Parameter Generic Data Langlands.GroupScheme CentreLattice TransferFactor CentralPairing

universe u

namespace CentralPairing

/-- The normalized pairing on a torus is obtained by normalizing the torus character. -/
theorem corresponds_torus {F K W : Type u} [Field F] [Field K] [Algebra F K]
    [IsSepClosure F K] [Group W] {σ : W →* (K ≃ₐ[F] K)} {art : Subgroup W → W → Kˣ}
    {P : TorusPairingFamily F K W} (hP : Toral.IsTorusCorrespondence F K σ art P)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (hT : IsTorus T.toGrp)
    {c : Cochain K W hT.isConnectedReductive_of_fieldSplitting}
    (hc : Cocycle σ hT.isConnectedReductive_of_fieldSplitting c) (n : Convention)
    (χ : rationalPoints T.toGrp →* ℂˣ) :
    Corresponds σ P n hT.isConnectedReductive_of_fieldSplitting c χ ↔
      χ = n.normalize (torus P hT c) := by
  have h : Corresponds σ P n hT.isConnectedReductive_of_fieldSplitting c
      (n.normalize (torus P hT c)) := by
    rw [Corresponds, Convention.normalize_twice]
    exact pairs_of_via ((via_iff hP hT _ _).mpr ⟨hc, rfl⟩)
  exact ⟨fun k => (corresponds_unique hP n hc).unique k h, fun he => he.symm ▸ h⟩

end CentralPairing

open ZPair

/-- Change of auxiliary character with the z-pair homomorphism. -/
theorem lambdaCharacter : LambdaStatement.{u} := by
  intro F K W _ _ _ _ _ _ _ σ art P hP L a D H z J d hJ hs f
  let hZ := z.isZExtension.induced.isTorus
  let hr := hZ.isConnectedReductive_of_fieldSplitting
  let hu := z.isZExtension.source_reductive
  have hLambda (k : ZPair.Hom d) (n : Convention) (χ : rationalPoints z.Z.toGrp →* ℂˣ) :
      Corresponds σ P n hr k.parameter χ ↔ χ = k.lambdaH P n :=
    corresponds_torus hP hZ (zParameter D F K H z J d hJ σ hs k).2.2.2.1 n χ
  refine ⟨hLambda f, rfl, ?_⟩
  intro g
  have ht := zTwist D F K H z J d hJ σ hs f
  obtain ⟨ν, hv, he⟩ := ht.1 g
  obtain ⟨_, hc, hparam⟩ := ht.2.1 g ν hv
  change g.parameter = restrict hr hu z.i ν * f.parameter at hparam
  have law (n : Convention) (φ : rationalPoints z.H →* ℂˣ) (hφ : Corresponds σ P n hu ν φ) :
      g.lambdaH P n = φ.comp (rationalPoints.map z.i) * f.lambdaH P n := by
    apply Eq.symm
    apply (hLambda g n _).mp
    rw [hparam]
    exact corresponds_mul hP (corresponds_pull hP hr z.i hφ) ((hLambda f n _).mpr rfl)
  refine ⟨ν, ⟨hv, ?_, ?_, ?_⟩, fun _ h => he _ h.1⟩
  · intro n
    obtain ⟨φ, hφ, huniq⟩ := corresponds_unique hP n (show Cocycle σ hu ν from hc)
    exact ⟨φ, ⟨hφ, law n φ hφ⟩, fun _ h => huniq _ h.1⟩
  · rintro ⟨t, ht⟩ n
    have hφ : Corresponds σ P n hu ν 1 := by rw [ht]; exact corresponds_boundary hP n hu t
    rw [law n 1 hφ]
    exact MonoidHom.ext fun x => one_mul (f.lambdaH P n x)
  · rintro ⟨c, hν⟩ n
    have he : restrict hr hu z.i ν = 1 := by
      rw [hν]
      funext w
      have hm : pull (projection K z) (c w) ∈ (pull (inclusion K z)).ker := by
        rw [← (zCentreExact F K H z).2.1]
        exact ⟨c w, rfl⟩
      exact hm
    have hp : g.parameter = f.parameter := by
      rw [hparam, he]
      funext w
      apply MonoidHom.ext
      intro x
      exact one_mul (f.parameter w x)
    unfold ZPair.Hom.lambdaH
    rw [hp]

end Langlands.Endoscopy.TwistedTransferFactor
