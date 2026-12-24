import Langlands.Stabilization.Elliptic.GaloisTransfer.TwistedTorusTransfer
import Langlands.Stabilization.Elliptic.GaloisTransfer.RationalTransferExistenceReduction
import Langlands.Stabilization.Elliptic.GaloisTransfer.AdmissibleImageGaloisStable
import Langlands.Stabilization.Elliptic.GaloisTransfer.AdmissibleDescent
import Langlands.Stabilization.Elliptic.RationalCentralizerTorus

/-! # Reduction of the rational transfer to the twisted torus transfer: proof -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- `TwistedTorusTransferStatement` and `AdmissibleEllipticStatement` give the rational
transfer for Galois elliptic triples. -/
theorem rationalTransferExistenceTwistedReduction :
    RationalTransferExistenceTwistedReductionStatement := by
  intro hT hE F _ _ G L M hqs hsc A r hr
  obtain ⟨a, f, x, hadm, hcent⟩ := hr
  obtain ⟨g, hg⟩ := hT hqs hsc a r.a.torus r.a.isMaximal.1 f (fun σ => by
    obtain ⟨x', hx'⟩ := AdmissibleVia.galoisConj M A hadm σ
    exact exists_isConjugationComparison M A hadm hx')
  obtain ⟨γ₀, hγ₀⟩ := hg r.t
  obtain ⟨a', t', hγ, hcent', e, hconj, he⟩ :=
    Elliptic.rationalCentralizerTorus hqs.isConnectedReductive a _ hcent γ₀ g hγ₀
  obtain ⟨x', hx', hx'e⟩ := (M.compare a a' e).mp ⟨g, hconj⟩
  have hadm' := admissibleVia_trans M A hadm hx' hx'e
  have hpt : rationalPoints.map (CommGroupScheme.groupHom (f ≪≫ e).hom)
        (baseChangeSectionHom (algebraBaseMap F (AlgebraicClosure F)) r.a.torus.toGrp r.t) =
      baseChangeSectionHom (algebraBaseMap F (AlgebraicClosure F)) a'.torus.toGrp t' := by
    rw [← he]
    rfl
  rw [← hγ] at hcent'
  obtain ⟨f₀, hf₀, hf₀t⟩ :=
    admissibleDescent M A r.a r.t a' t' hcent' (f ≪≫ e) (x'⁻¹ * x) hadm' hpt
  have hadm₀ : AdmissibleVia M A r.a a'
      ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).mapIso f₀)
      (x'⁻¹ * x) := by
    rw [hf₀]
    exact hadm'
  exact ⟨⟨a', t', hE M hqs hsc A r.a a' f₀ _ hadm₀ r.elliptic, hcent'⟩, f₀, x'⁻¹ * x, hf₀t,
    hadm₀⟩

end Langlands.Stabilization.Elliptic.GaloisTransfer
