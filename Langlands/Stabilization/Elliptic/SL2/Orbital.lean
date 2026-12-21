import Langlands.Stabilization.Elliptic.AdelicRegrouping
import Langlands.Stabilization.Elliptic.AdelicVolume
import Langlands.Stabilization.Elliptic.SL2.Comparison
import Langlands.Endoscopy.EllipticSL2.Scheme

/-! # Labesse–Langlands with orbital integrals and transferred functions -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open Global BaseChange Endoscopy.EllipticSL2 MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type} [Field F] [NumberField F] {p : ∀ E : Quadratics F, Presentation E}

/-- Select one of the two points to read off the trace field. -/
def TraceIndex.above (I : TraceIndex p) (t : EllipticTrace F) :
    {v : TorusPoints p // I.tr v = t} :=
  Classical.choice (Nat.card_pos_iff.mp (by rw [I.card]; decide : 0 < Nat.card
    {v : TorusPoints p // I.tr v = t})).1

/-- Functions on the adelic points of the norm-one tori. -/
abbrev TorusFunctions (p : ∀ E : Quadratics F, Presentation E) :=
  ∀ E, AdelicGroupPoints F (schemeTorus (p E).d).toGrp → ℂ

/-- The stable orbital integral for the torus is evaluation on the diagonal. -/
def torusValue (h : TorusFunctions p) (E : Quadratics F) (z : RegularPoints (p E).d) : ℂ :=
  h E (extendSection F (schemeTorus (p E).d).toGrp (Adeles F)
    ((rationalTorusEquiv (p E).d).symm z.val))

/-- Measures on the tori, before imposing a Tamagawa normalization. -/
abbrev TorusVolumes (p : ∀ E : Quadratics F, Presentation E) :=
  ∀ E, AdelicVolume F (schemeTorus (p E).d).toGrp

/-- The volume factor at a given trace. -/
def traceVolume (I : TraceIndex p) (V : TorusVolumes p) (t : EllipticTrace F) : ℂ :=
  (V (I.above t).val.1).covolume

local instance : _root_.AlgebraicGeometry.IsAffine (group F).X.left :=
  GroupScheme.SpecialLinear.isAffine_groupScheme (Fin 2) (CommRingCat.of F)

/-- Haar and quotient measures on each elliptic trace fibre, with choices of
rational and adelic representatives independent of one another. -/
structure OrbitalData (I : TraceIndex p) (dg : AdelicVolume F (group F)) where
  measures : ∀ t, RegularOrbitalMeasures (MonoidHom.id (AdelicGroupPoints F (group F)))
    dg.full (adelicLocus F (group F) (I.cl t))
  conjugate : ∀ t, CentralizerMeasuresConjugate (measures t)
  rational : ∀ t, RationalRepresentatives F (group F) (I.cl t)
  adelic : ∀ t, AdelicRepresentatives F (group F) (I.cl t)

variable {I : TraceIndex p} {dg : AdelicVolume F (group F)} (M : OrbitalData I dg)
  (f : AdelicGroupPoints F (group F) → ℂ)

/-- Orbital integral at an adelic representative. -/
def OrbitalData.value (t : EllipticTrace F) (a : AdelicClasses F (group F) (I.cl t)) : ℂ :=
  orbitalValue (M.measures t) f (adelicPoint F (group F) (I.cl t) (M.adelic t) a)

/-- Orbital integral at the principal image of a rational representative. -/
def OrbitalData.diagonal (t : EllipticTrace F) (c : RationalClasses F (group F) (I.cl t)) : ℂ :=
  orbitalValue (M.measures t) f (diagonalPoint F (group F) (I.cl t) (M.rational t) c)

/-- The trivial-character orbital sum. -/
def OrbitalData.stable (t : EllipticTrace F) : ℂ := ∑' a, M.value f t a

/-- The regular elliptic sum with the centralizer volume retained. -/
def OrbitalData.elliptic (V : TorusVolumes p) : ℂ :=
  ∑' t, traceVolume I V t * ∑' c, M.diagonal f t c

/-- Change from trace coordinates to the fibre of a given torus element. -/
def TraceIndex.atPoint (I : TraceIndex p) (E : Quadratics F) (z : RegularPoints (p E).d) :
    AdelicClasses F (group F) (I.cl (I.tr ⟨E, z⟩)) ≃
      AdelicClasses F (group F) (geometric z.val) :=
  Equiv.cast (congrArg (AdelicClasses F (group F)) (I.cl_spec E z))

/-- The nontrivial character case of matching in determinant coordinates. -/
def OrbitalData.MatchesTori (h : TorusFunctions p) : Prop :=
  ∀ (E : Quadratics F) (z : RegularPoints (p E).d),
    letI : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
    ∀ L : Labels z.val, torusValue h E z =
      ∑' a, sign (p E).d (L.adelic (I.atPoint E z a)) * M.value f (I.tr ⟨E, z⟩) a

/-- Regular elliptic stabilization with general volume factors and in the
Tamagawa normalization of the group and of the norm-one tori. -/
def OrbitalStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ∀ E : Quadratics F, Presentation E)
    (I : TraceIndex p) (dg : AdelicVolume F (group F)) (M : OrbitalData I dg)
    (f : AdelicGroupPoints F (group F) → ℂ), Continuous f → HasCompactSupport f →
    (Function.support (fun v : Σ t, AdelicClasses F (group F) (I.cl t) =>
      M.value f v.1 v.2)).Finite ∧
    (∀ t c, M.diagonal f t c = M.value f t (localize F (group F) (I.cl t) c)) ∧
    ∀ (f₀ : AdelicGroupPoints F (group F) → ℂ) (h : TorusFunctions p),
      (∀ t, M.stable f₀ t = M.stable f t) → M.MatchesTori f h →
      (Function.support (fun v : TorusPoints p => torusValue h v.1 v.2)).Finite ∧
      ∀ (D : ∀ E : Quadratics F, TorusDatum E) (V : TorusVolumes p),
        (∀ E z, traceVolume I V (I.tr ⟨E, z⟩) = ((V E).covolume : ℂ)) ∧
        (M.elliptic f V = (∑' t, traceVolume I V t * M.stable f₀ t) / 2 +
          ∑' E, ((D E).iota : ℂ) * ((V E).covolume : ℂ) * ∑' z, torusValue h E z) ∧
        ((∀ E : Quadratics F,
          letI : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
          ∀ m : TorusModel (p E).d, KottwitzVolume m.choice dg ∧ OnoVolume m.choice (V E)) →
          dg.covolume = 1 ∧ (∀ E, (V E).covolume = 2 ∧ (D E).iota = 1 / 4) ∧
          M.elliptic f V = (dg.covolume : ℂ) * (∑' t, M.stable f₀ t) +
            ∑' E, (1 / 4 : ℂ) * ((V E).covolume : ℂ) * ∑' z, torusValue h E z)

end Langlands.Stabilization.Elliptic.SL2
