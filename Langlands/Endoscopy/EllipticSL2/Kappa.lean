import Langlands.Endoscopy.EllipticSL2.Conjugacy
import Langlands.Endoscopy.EllipticSL2.Local
import Langlands.Endoscopy.EllipticSL2.Transporter
import Langlands.Endoscopy.LocalDuality.RealQuadraticPairing

/-! # Local transporter weights on the elliptic trace fibre of SL₂ -/

noncomputable section

namespace Langlands.Endoscopy.EllipticSL2

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open scoped _root_.CategoryTheory.MonObj MatrixGroups

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local instance : IsAlgClosure ℝ ℂ := ⟨inferInstance, Algebra.IsAlgebraic.of_finite ℝ ℂ⟩

/-- The pairing evaluated on every geometric transporter agrees with the
entry formula, with existence of a transporter on the whole trace fibre. -/
def ReadsClassSign (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
    (d : F) [Fact (¬ IsSquare d)] (pairing : NormOneH1 F (Extension d) K → ℂˣ → Prop) : Prop :=
  let i := Matrix.SpecialLinearGroup.map (n := Fin 2) (algebraMap F K)
  ∀ (z : Torus d), z.val.val.im ≠ 0 →
    ∀ δ : SL(2, F), δ.val.trace = (embed d z).val.trace →
      (∃ h : SL(2, K), h * i (embed d z) * h⁻¹ = i δ) ∧
      ∀ h : SL(2, K), h * i (embed d z) * h⁻¹ = i δ →
        ∃! c, IsTransporterClass F K d h c ∧
          (∃ v, pairing c v) ∧ ∀ v, pairing c v ↔ (v : ℂ) = classSign z δ

/-- The endoscopic element `−1` gives the explicit relative sign for both
nonarchimedean and real quadratic tori. -/
def KappaStatement : Prop :=
  (∀ (F K : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (d : F) [Fact (¬ IsSquare d)] (τ : Extension d →ₐ[F] K),
    let T := WeilGm.normOneCommGroupScheme (CommRingCat.of F) (Extension d)
    let s := quadraticKappa F (Extension d) K (by apply QuadraticAlgebra.finrank_eq_two) τ
    ReadsClassSign F K d (HasTorusValue F K T s)) ∧
  (∀ (d : ℝ) [Fact (¬ IsSquare d)] (τ : Extension d →ₐ[ℝ] ℂ),
    let s := quadraticKappa ℝ (Extension d) ℂ (by apply QuadraticAlgebra.finrank_eq_two) τ
    ReadsClassSign ℝ ℂ d (HasRealNormValue (Extension d) s))

private theorem readsClassSign_of_boundary (hc : ConjugacyStatement.{0,0})
    (ht : TransporterStatement.{0}) (F K : Type) [Field F] [CharZero F] [Field K]
    [Algebra F K] [IsSepClosure F K] (d : F) [Fact (¬ IsSquare d)] (hl : LocalClasses d)
    (pairing : NormOneH1 F (Extension d) K → ℂˣ → Prop)
    (χ : NormOneH1 F (Extension d) K → ℂˣ)
    (hχ : ∀ t c, IsNormBoundary F (Extension d) K t c →
      (χ c : ℂ) = LocalClassField.normSign (Extension d) t)
    (hp : ∀ c v, χ c = v ↔ pairing c v) : ReadsClassSign F K d pairing := by
  intro z hz δ hδ
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  obtain ⟨geo, rat, _⟩ := hc F d z hz
  refine ⟨isConj_iff.mp ((geo K δ).mpr hδ), ?_⟩
  intro h hh
  obtain ⟨g, hg⟩ := (rat δ).mp hδ
  let y : {x : SL(2, F) // x.val.trace = (embed d z).val.trace} := ⟨δ, hδ⟩
  obtain ⟨ιc, _, _, hgeom, hrat⟩ := ht F K d z hz
  have he : (χ (ιc y) : ℂ) = classSign z δ :=
    (hχ _ _ (hrat y g hg).2).trans (((hl.2 z hz).1 y).2 g hg).2.symm
  refine ⟨ιc y, ⟨(hgeom y h hh _).mpr rfl, ⟨_, (hp _ _).mp rfl⟩, ?_⟩,
    fun c h' => (hgeom y h hh c).mp h'.1⟩
  intro v
  rw [← hp]
  exact ⟨fun hv => hv ▸ he, fun hv => Units.ext (he.trans hv.symm)⟩

/-- Reduction to the trace fibre, the norm boundary computation, the local
matrix sign and the two local pairing comparisons. -/
theorem kappa_of_local_comparisons (hc : ConjugacyStatement.{0,0})
    (ht : TransporterStatement.{0}) (hl : LocalStatement) (hp : QuadraticPairingStatement)
    (hr : RealQuadraticPairingStatement) : KappaStatement := by
  constructor
  · intro F K _ _ _ _ _ _ _ _ d _ τ T s
    obtain ⟨⟨χ, hχ, _⟩, hval⟩ := hp F (Extension d) K (by apply QuadraticAlgebra.finrank_eq_two)
    exact readsClassSign_of_boundary hc ht F K d (hl.1 F d).1 _ χ hχ ((hval τ χ).2.mp hχ)
  · intro d _ τ s
    obtain ⟨⟨χ, hχ, _⟩, hval⟩ := hr (Extension d) (by apply QuadraticAlgebra.finrank_eq_two)
    exact readsClassSign_of_boundary hc ht ℝ ℂ d (hl.2.1 d).1 _ χ hχ ((hval τ χ).1.mp hχ)

end Langlands.Endoscopy.EllipticSL2
