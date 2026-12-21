import Langlands.Stabilization.Elliptic.RegularOrbitFiniteness
import Langlands.Stabilization.Elliptic.AdelicVolume
import Langlands.Stabilization.Elliptic.AdelicTorusDuality

/-! # Transport of centralizer measures and the regular elliptic sums -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory
open GroupScheme Global TraceFormula BaseChange
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F : Type} [Field F] [NumberField F]
  {J G : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F
local notation "B" => (AlgebraicClosure F ⊗[F] Adeles F)

namespace InnerIdentification

variable (e : InnerIdentification J G) (z : StrongClass F J)

/-- The embedding of the reference torus over the geometric adeles. -/
def torusMap : AdelicGroupPoints F z.rep.a.torus.toGrp →* OverAdeles F G :=
  let incl := (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom
    (Algebra.TensorProduct.includeLeft : K →ₐ[F] B)).op
  (e.ψ.toFun incl).toMonoidHom.comp
    ((GroupScheme.affinePointsTarget z.rep.a.torus.toGrp z.rep.a.inclusion (CommAlgCat.of F B)).comp
      (TensorGaloisPoint.extend F K (Adeles F) z.rep.a.torus.toGrp))

/-- Push the torus Haar measure to the adelic centralizer by the isomorphism
induced by a conjugating element over the geometric adeles. -/
def Carried [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (dt : AdelicVolume F z.rep.a.torus.toGrp) (x : adelicLocus F G (e.image z))
    (dc : Measure (twistedCentralizer (MonoidHom.id _) x.val)) : Prop :=
  letI := dt.affine
  letI := dt.finiteType
  let extG := TensorGaloisPoint.extend F K (Adeles F) G
  ∃ (g : OverAdeles F G) (φ : AdelicGroupPoints F z.rep.a.torus.toGrp ≃ₜ*
      (twistedCentralizer (MonoidHom.id _) x.val)),
    g * extG x.val * g⁻¹ = geometricDiagonal F G (e.point z) ∧
    (∀ t, g * extG (φ t).val * g⁻¹ = e.torusMap z t) ∧ dc = dt.full.map φ

end InnerIdentification

/-- Compatible quotient measures and representatives in each stable class. -/
structure RegularOrbitalData (e : InnerIdentification J G) where
  [affine : IsAffine G.X.left]
  [finiteType : LocallyOfFiniteType G.X.hom]
  dg : AdelicVolume F G
  dt (z : StrongClass F J) : AdelicVolume F z.rep.a.torus.toGrp
  measures (z : StrongClass F J) :
    RegularOrbitalMeasures (MonoidHom.id _) dg.full (adelicLocus F G (e.image z))
  carried (z : StrongClass F J) (x : adelicLocus F G (e.image z)) :
    e.Carried z (dt z) x ((measures z).centralizer x)
  conjugate (z : StrongClass F J) : CentralizerMeasuresConjugate (measures z)
  rational (z : StrongClass F J) : RationalRepresentatives F G (e.image z)
  adelic (z : StrongClass F J) : AdelicRepresentatives F G (e.image z)

namespace RegularOrbitalData

variable {e : InnerIdentification J G} (m : RegularOrbitalData e)
  (f : AdelicGroupPoints F G → ℂ) (z : StrongClass F J)

/-- Ono's volume evaluation for every reference centralizer. -/
def Ono : Prop := ∀ z : StrongClass F J, OnoVolume z.rep.a (m.dt z)

/-- The ordinary orbital integral of an adelic class. -/
def orbital (a : AdelicClasses F G (e.image z)) : ℂ :=
  letI := m.affine
  letI := m.finiteType
  orbitalValue (m.measures z) f (adelicPoint F G (e.image z) (m.adelic z) a)

/-- The covolume times the orbital integral at a rational representative. -/
def rationalValue (c : RationalClasses F G (e.image z)) : ℂ :=
  letI := m.affine
  letI := m.finiteType
  ((m.dt z).covolume : ℂ) *
    orbitalValue (m.measures z) f (diagonalPoint F G (e.image z) (m.rational z) c)

/-- The regular elliptic term indexed by stable and then rational classes. -/
def regularTerm : ℂ :=
  ∑ᶠ z : StrongClass F J, ∑ᶠ c, m.rationalValue f z c

/-- Orbital integral in the normalization of the dual torus invariant. -/
def normalized (a : AdelicClasses F G (e.image z)) : ℂ :=
  ((m.dt z).covolume : ℂ) * m.orbital f z a /
    (Coefficient.tauOne (torusAction z.rep.a) (torusAction_open z.rep.a) : ℂ)

/-- Stable orbital integral on the regular locus. All centralizers are tori. -/
def stableOrbital : ℂ := ∑ᶠ a, m.normalized f z a

end RegularOrbitalData

/-- Existence for prescribed Haar measures and independence of the centralizer
measures and representatives, including the formula under Ono's evaluation. -/
def RegularOrbitalDataStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {J G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (e : InnerIdentification J G),
    IsConnectedReductive J → IsConnectedReductive G →
    (∀ (dg : AdelicVolume F G) (dt : ∀ z : StrongClass F J, AdelicVolume F z.rep.a.torus.toGrp),
      ∃ m : RegularOrbitalData e, m.dg = dg ∧ m.dt = dt) ∧
    (∀ dg : AdelicVolume F G, ∃ m : RegularOrbitalData e, m.dg = dg ∧ m.Ono) ∧
    (∀ a : AlgebraicFundamentalGroup.Choice F G,
      ∃ m : RegularOrbitalData e, m.Ono ∧ KottwitzVolume a m.dg) ∧
    ∀ (m n : RegularOrbitalData e), m.dg.full = n.dg.full →
      ∀ (f : AdelicGroupPoints F G → ℂ), Continuous f → HasCompactSupport f →
      m.regularTerm f = n.regularTerm f ∧
      ∀ z : StrongClass F J, m.normalized f z = n.normalized f z ∧
        (m.Ono → m.normalized f z = m.orbital f z) ∧
        (∀ a : AdelicClasses F G (e.image z), ((m.dt z).covolume : ℂ) * m.orbital f z a =
          ((n.dt z).covolume : ℂ) * n.orbital f z a) ∧
        ∀ c : RationalClasses F G (e.image z), m.rationalValue f z c =
          ((m.dt z).covolume : ℂ) * m.orbital f z (localize F G (e.image z) c)

end Langlands.Stabilization.Elliptic
