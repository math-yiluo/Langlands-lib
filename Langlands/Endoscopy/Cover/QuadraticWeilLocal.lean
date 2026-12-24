import Langlands.Endoscopy.Cover.QuadraticWeilTopology
import Langlands.Endoscopy.EllipticSL2.RealNormalizedTransfer
import Langlands.Endoscopy.EllipticSL2.PadicTransfer

/-! # Local elliptic SL₂ transfer with explicit relative Weil choices -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open EllipticSL2 TransferFactor RealSheets MeasureTheory
open Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence
open scoped Classical MatrixGroups
attribute [local instance] quadraticSmul quadraticAction extensionTopology extension_ring
  relative_topologicalGroup

section General

variable {F : Type} [NontriviallyNormedField F] [CharZero F] {d : F} [Fact (¬ IsSquare d)]
  {u : Fˣ} {χ : (Extension d)ˣ →ₜ* ℂˣ} (s : Fˣ) (hl : LocalClasses d)
  (hu : u ∉ normSubgroup d) (hχ : IsChi d χ.toMonoidHom) (v : AbsoluteValue F ℝ) (t : Fˣ)

include hu hχ in
theorem topologicalChoice_deltaZero {K : Type} [Field K] [Algebra F K] [IsSepClosure F K]
    (τ : Extension d →ₐ[F] K) (z : Torus d) (δ : SL(2, F)) :
    SL2.deltaZero (topologicalChoice d u χ s) v t z δ = tateDeltaZero K hl v t z δ := by
  have h := topologicalChoice_spec s hl hu hχ
  exact (tateDeltaZero_ls τ hl v t hχ h.1 (SL2.cocycleLaw _) h.2.2.2.2 z δ).symm

include hl hu hχ in
/-- Simultaneous independence of the presentation of the relative Weil group,
continuous χ-data and the scale of the a-data, with the pinning fixed. -/
theorem topologicalChoice_independent {b : Fˣ} {η : (Extension d)ˣ →ₜ* ℂˣ}
    (r : Fˣ) (hb : b ∉ normSubgroup d) (hη : IsChi d η.toMonoidHom)
    (z : Torus d) (δ : SL(2, F)) :
    SL2.deltaZero (topologicalChoice d u χ s) v t z δ =
      SL2.deltaZero (topologicalChoice d b η r) v t z δ := by
  let τ : Extension d →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  rw [topologicalChoice_deltaZero s hl hu hχ v t τ,
    topologicalChoice_deltaZero r hl hb hη v t τ]

variable {b : Fˣ} (f : SL(2, F) → ℂ) {L : ℂ} (m : RegularMeasures d b)
  (hL : L ^ 2 = normWeight d (-1)) (g : Torus d → ℂ)

include hl hu hχ hL in
theorem transfers_iff_topologicalChoice :
    Transfers f v L t m g ↔ ∀ z : Torus d, ∀ hz : z.val.val.im ≠ 0,
      g z = orbitSum (m z hz) f (fun δ => L⁻¹ * SL2.deltaZero (topologicalChoice d u χ s) v t z δ) := by
  let τ : Extension d →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  have h := topologicalChoice_spec s hl hu hχ
  exact transfers_iff_ls τ hl v t hχ h.1 (SL2.cocycleLaw _) h.2.2.2.2 f L m hL g

include hu hχ hL in
theorem transfersRoot_iff_topologicalChoice :
    TransfersRoot f v L t m (genuineEquiv hl g) ↔ ∀ z : Torus d, ∀ hz : z.val.val.im ≠ 0,
      g z = orbitSum (m z hz) f (fun δ => L⁻¹ * SL2.deltaZero (topologicalChoice d u χ s) v t z δ) :=
  (transfersRoot_iff f v L t hl m hL g).trans
    (transfers_iff_topologicalChoice s hl hu hχ v t f m hL g)

end General

section Real

variable (d : ℝ) [Fact (¬ IsSquare d)] (s : ℝˣ)

/-- The real relative Weil extension with flip square `-1` and angular character. -/
def realChoice : SL2.Choice d (Relative d (-1)) := topologicalChoice d (-1) (realChi d) s

theorem realChoice_isChoice : SL2.IsChoice (realChoice d s) (realChi d).toMonoidHom s :=
  (topologicalChoice_spec s (localStatement.2.1 d).1 (neg_one_not_norm d) (realChi_isChi d)).1

theorem realChoice_agrees (a t : ℝˣ) (z : Torus d) (δ : SL(2, ℝ)) :
    SL2.Agrees (realChoice d s) AbsoluteValue.abs (realLambda a) t z δ :=
  topologicalChoice_agrees s (localStatement.2.1 d).1 (neg_one_not_norm d) (realChi_isChi d)
    _ ((realLambda_sq a).trans (weight_neg_one d).symm) t z δ

variable {d} [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))] [MeasurableSpace (Torus d)]
  (a : ℝˣ) (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure] (dt : Measure (Torus d)) (t : ℝˣ)

theorem realChoice_iff_eq_realTransfer {b : ℝˣ} (hb : b ∉ normSubgroup d)
    {m : RegularMeasures d b} (hm : ∀ z hz, CompatibleOrbits μ dt (m z hz))
    (f : groupTests) (g : torusTests d) :
    (∀ z : Torus d, ∀ hz : z.val.val.im ≠ 0, g.val z = orbitSum (m z hz) f.val
      (fun δ => (realLambda a)⁻¹ * SL2.deltaZero (realChoice d s) AbsoluteValue.abs t z δ)) ↔
      g = realTransfer a μ dt t f :=
  (transfers_iff_topologicalChoice s (localStatement.2.1 d).1 (neg_one_not_norm d)
    (realChi_isChi d) _ t f.val m ((realLambda_sq a).trans (weight_neg_one d).symm) g.val).symm.trans
    (transfers_iff_eq_realTransfer a μ dt t hb hm f g)

end Real

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}

private local instance (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
private local instance (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
private local instance (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
private local instance (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier

attribute [local instance] LocalGalois.localNormedField
attribute [local instance high] torusTopology

private local instance (K : PadicField.{0} p) : ProperSpace K.Carrier :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K.Carrier

variable (d : F.Carrier) [Fact (¬ IsSquare d)] (s : F.Carrierˣ)

/-- A representative of the nontrivial norm class for the relative Weil group. -/
def padicNonNorm : F.Carrierˣ := (exists_nonNorm (localStatement.1 F.Carrier d).1).choose

theorem padicNonNorm_spec : padicNonNorm d ∉ normSubgroup d :=
  (exists_nonNorm (localStatement.1 F.Carrier d).1).choose_spec

/-- Extend the quadratic character continuously from the scalars. -/
def padicChi : (Extension d)ˣ →ₜ* ℂˣ :=
  (exists_continuousChi_of_totallyDisconnected (localStatement.1 F.Carrier d).1).choose

theorem padicChi_isChi : IsChi d (padicChi d).toMonoidHom :=
  (exists_continuousChi_of_totallyDisconnected (localStatement.1 F.Carrier d).1).choose_spec

/-- A p-adic choice over the field's canonical topology. -/
def padicChoice : SL2.Choice d (Relative d (padicNonNorm d)) :=
  topologicalChoice d (padicNonNorm d) (padicChi d) s

theorem padicChoice_isChoice : SL2.IsChoice (padicChoice d s) (padicChi d).toMonoidHom s :=
  (topologicalChoice_spec s (localStatement.1 F.Carrier d).1 (padicNonNorm_spec d)
    (padicChi_isChi d)).1

variable (ψ : NontrivialAdditiveCharacter F)

theorem padicChoice_agrees (t : F.Carrierˣ) (z : Torus d) (δ : SL(2, F.Carrier)) :
    SL2.Agrees (padicChoice d s) (residueNormalizedAbsoluteValue F.Carrier) (padicLambda d ψ)
      t z δ :=
  topologicalChoice_agrees s (localStatement.1 F.Carrier d).1 (padicNonNorm_spec d)
    (padicChi_isChi d) _ (padicLambda_sq d ψ) t z δ

variable {d} [MeasurableSpace (SL(2, F.Carrier))] [BorelSpace (SL(2, F.Carrier))]
  [MeasurableSpace (Torus d)] (μ : Measure (SL(2, F.Carrier))) [μ.IsHaarMeasure]
  (dt : Measure (Torus d)) (t : F.Carrierˣ)

theorem padicChoice_iff_eq_padicTransfer {b : F.Carrierˣ} (hb : b ∉ normSubgroup d)
    {m : RegularMeasures d b} (hm : ∀ z hz, CompatibleOrbits μ dt (m z hz))
    (f : SchwartzBruhat (SL(2, F.Carrier))) (g : SchwartzBruhat (Torus d)) :
    (∀ z : Torus d, ∀ hz : z.val.val.im ≠ 0, g z = orbitSum (m z hz) f
      (fun δ => (padicLambda d ψ)⁻¹ * SL2.deltaZero (padicChoice d s)
        (residueNormalizedAbsoluteValue F.Carrier) t z δ)) ↔
      g = padicTransfer d ψ μ dt t f :=
  (transfers_iff_topologicalChoice s (localStatement.1 F.Carrier d).1 (padicNonNorm_spec d)
    (padicChi_isChi d) _ t f m (padicLambda_sq d ψ) g).symm.trans
    (transfers_iff_eq_padicTransfer ψ μ dt t hb hm f g)

end Padic

end Langlands.Endoscopy.Cover.EndoscopicSL2
