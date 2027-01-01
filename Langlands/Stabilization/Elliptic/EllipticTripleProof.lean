import Langlands.Stabilization.Elliptic.GaloisTripleProof

/-! # Elliptic comparison for data with a continuous homomorphic section -/

namespace Langlands.Stabilization.Elliptic

open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Endoscopy.Data

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Kottwitz's elliptic comparison in the split case, with the dual model on the
given endoscopic extension itself. -/
theorem ellipticTriple : EllipticTripleStatement := by
  intro F _ _ G L hG hM
  obtain ⟨hdata, hcmp⟩ := galoisEllipticTriple hG hM
  obtain ⟨M⟩ := hM
  constructor
  · intro D
    constructor
    · have : Finite D.toGalois.D.Out := (hdata D.toGalois).1
      exact Finite.of_equiv D.toGalois.D.Out
        (ExtensionDatum.splitOut (L := L) (galois_hasSmallOpenSubgroups F) D.D).toEquiv
    · obtain ⟨halg, hconn, hred⟩ := D.toGalois.D.dual_structure
        Coefficient.SemisimpleCentralizerProof.semisimpleCentralizer M
      have hclosed := D.toGalois.D.isClosed_group M
      have hsec : ∃ s : Gal(AlgebraicClosure F/F) →* ComplexGL L.untwisted.n,
          Continuous s ∧ ∀ σ, (s σ, σ) ∈ D.D.group := by
        obtain ⟨c, hc, hmem⟩ := D.D.split
        refine ⟨(MonoidHom.fst _ _).comp c, continuous_fst.comp hc, fun σ => ?_⟩
        have hp : (((MonoidHom.fst _ _).comp c) σ, σ) = c σ := Prod.ext rfl (hmem σ).2.symm
        rw [hp]
        exact (hmem σ).1
      obtain ⟨H, hH, ⟨N⟩⟩ := quasiSplitRealization F ⟨L.n, D.D.group, hconn⟩
        hclosed hsec halg hred
      exact ⟨{ toEllipticDatum := D, H := H, quasiSplit := hH, connected := hconn, model := N },
        rfl⟩
  · intro A B
    obtain ⟨hreal, hinner⟩ := hcmp A.toGalois B.toGalois
    constructor
    · intro x hx
      obtain ⟨e, he⟩ := hreal x ((A.toEllipticDatum.toGalois_isIso_iff B.toEllipticDatum x).mpr hx)
      exact ⟨e, (A.toGalois_realizes_iff B e x).mp he⟩
    · intro e e' x x' he he'
      have h := hinner e e' x x' ((A.toGalois_realizes_iff B e x).mpr he)
        ((A.toGalois_realizes_iff B e' x').mpr he')
      rw [A.toGalois_innerRelated_iff, B.toGalois_outKernel] at h
      exact h

end Langlands.Stabilization.Elliptic
