import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTamagawaReduction

/-! # Ordinary orbital integrals and ambient covolumes in regular stabilization -/

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

open _root_.AlgebraicGeometry GroupScheme Global Endoscopy.Generic
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)}

/-- On the ambient group, Ono's evaluation turns the rational term into `torusTerm` and
the normalized κ-orbital integrals into ordinary ones. -/
private theorem rationalComparison [IsAffine G.X.left]
    (h : Elliptic.RegularOrbitalDataStatement) (S : RegularSetting F G)
    (m : RegularOrbitalData S.e) (f : AdelicGroupPoints F G → ℂ)
    (hf : AdelicGroupPoints.IsAdelicTestFunction F G f) (hO : m.Ono) :
    m.regularTerm f = S.torusTerm m f ∧
    ∀ p, S.kappaOrbital m f p = S.ordinaryKappa m f p := by
  let := m.finiteType
  have hc := ((h S.e S.quasi.isConnectedReductive S.reductive).2.2.2
    m m rfl f hf.1.1 hf.2.1).2
  constructor
  · refine finsum_congr fun z => ?_
    rw [mul_finsum]
    refine finsum_congr fun c => ?_
    rw [(hc z).2.2.2 c]
    have hv := hO z
    unfold OnoVolume at hv
    rw [hv, Complex.ofReal_ratCast]
  · intro p
    refine finsum_congr fun a => ?_
    exact congrArg ((S.obs p.1 a p.2 : ℂ) * ·) (congrFun ((hc p.1).2.1 hO) a)

/-- On each endoscopic representative, Ono's evaluation turns the stable orbital
integral into the sum of ordinary orbital integrals. -/
private theorem stableComparison (h : Elliptic.RegularOrbitalDataStatement)
    (E : TripleSection F L) (t : E.Tests) (hO : ∀ i, (t i).measures.Ono)
    (i : E.reps) (w : StrongClass F i.val.H) :
    (t i).measures.stableOrbital (t i).f w = E.ordinaryStable t i w := by
  let := (t i).measures.affine
  let := (t i).measures.finiteType
  have hred := i.val.quasiSplit.isConnectedReductive
  have hc := ((h (InnerIdentification.refl i.val.H) hred hred).2.2.2
    (t i).measures (t i).measures rfl (t i).f (t i).test.1.1 (t i).test.2.1).2
  exact congrArg (fun q => ∑ᶠ a, q a) ((hc w).2.1 (hO i))

/-- Under the two ambient volume evaluations, the coefficient and the endoscopic
factor of the coordinates are the ambient covolumes. -/
private theorem valueComparison (h : GaloisTransfer.RegularCoefficientStatement)
    (S : RegularSetting F G) (M : DualModel F S.J L) (E : TripleSection F L)
    (m : RegularOrbitalData S.e) (t : E.Tests) (hv : E.GroupVolumes S m t)
    (i : E.reps) :
    (E.coefficient i : ℝ) = E.volumeCoefficient S m t i ∧
    ((E.coeff i).H.tau : ℂ) = (t i).measures.dg.covolume := by
  let b := AlgebraicFundamentalGroup.chosenChoice F i.val.H i.val.quasiSplit.isConnectedReductive
  have hc := ((h S ⟨M⟩).2 i.val).2 (E.coeff i) b
  have hg : m.dg.covolume = (groupTau S.a : ℝ) := hv.1
  have hh : (t i).measures.dg.covolume = (groupTau b : ℝ) := hv.2 i
  constructor
  · unfold TripleSection.coefficient TripleSection.volumeCoefficient
    rw [hc.2.2.2.2, hg, hh]
    push_cast
    rfl
  · rw [hc.2.1, hh, Complex.ofReal_ratCast]

/-- The Tamagawa form of regular stabilization follows from the comparison of orbital
data, the coefficient formula and regular stabilization. -/
theorem regularTamagawaReduction : RegularTamagawaReductionStatement := by
  intro hD hC hS ht hs F _ _ G _ S L M E m f t hf hO hH
  obtain ⟨hr, hk⟩ := rationalComparison hD S m f hf hO
  have hst := stableComparison hD E t hH
  have hm : E.Matches S M m f t ↔ E.OrdinaryMatches S M m f t := by
    unfold TripleSection.Matches TripleSection.OrdinaryMatches
    simp only [hst, hk]
  have ho (hm' : E.OrdinaryMatches S M m f t) :=
    hr.symm.trans (hS ht hs S M E m f t hf (hm.mpr hm')).2.2
  refine ⟨hr, hm, ho, fun hv => ?_⟩
  have he (i : E.reps) : (E.coefficient i : ℝ) = E.volumeCoefficient S m t i ∧
      E.stableTerm S M t i = E.volumeStableTerm S M t i := by
    obtain ⟨hc, hh⟩ := valueComparison hC S M E m t hv i
    refine ⟨hc, ?_⟩
    unfold TripleSection.stableTerm TripleSection.volumeStableTerm
    rw [hh]
    exact congrArg (_ * ·) (finsum_congr fun w => hst i w.val)
  refine ⟨he, fun hmatch => (ho hmatch).trans ?_⟩
  refine finsum_congr fun i => ?_
  rw [(he i).2, ← (he i).1, Complex.ofReal_ratCast]

end Langlands.Stabilization.Elliptic.GaloisTransfer
