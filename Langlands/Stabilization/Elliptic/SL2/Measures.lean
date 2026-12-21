import Langlands.Stabilization.Elliptic.SL2.Orbital

/-! # Transport of the quadratic torus measures and cancellation of their scales -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open Global TraceFormula Endoscopy.EllipticSL2 MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type} [Field F] [NumberField F] {p : ∀ E : Quadratics F, Presentation E}
  {I : TraceIndex p} {dg : AdelicVolume F (group F)}

local instance : _root_.AlgebraicGeometry.IsAffine (group F).X.left :=
  GroupScheme.SpecialLinear.isAffine_groupScheme (Fin 2) (CommRingCat.of F)

/-- Each transporter identifies the adelic torus with the full centralizer.
The centralizer measure is the image of the measure used in the volume. -/
def OrbitalData.Transported (M : OrbitalData I dg) (V : TorusVolumes p) : Prop :=
  ∀ (E : Quadratics F) (z : RegularPoints (p E).d),
    let t := I.tr ⟨E, z⟩
    let base := Matrix.SpecialLinearGroup.map (Global.diagonal F) (embed (p E).d z.val)
    ∀ x : adelicLocus F (group F) (I.cl t),
      let y := coordinates F (Adeles F) x.val
      (∃ g, Transports base y g) ∧
      ∀ g, Transports base y g →
        ∃ e : AdelicGroupPoints F (schemeTorus (p E).d).toGrp ≃ₜ*
          twistedCentralizer (MonoidHom.id _) x.val,
          (∀ w, Transports
            (embed (algebraMap F (Adeles F) (p E).d)
              (affineTorusEquiv (p E).d (CommAlgCat.of F (Adeles F)) w))
            (coordinates F (Adeles F) (e w).val) g) ∧
          (M.measures t).centralizer x = (V E).full.map e

/-- There are orbital data with the transported measures at every class.
For fixed ambient measure the volume times the integral is independent of
the torus measures and all choices of representatives. -/
def MeasuresStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ∀ E : Quadratics F, Presentation E)
    (I : TraceIndex p),
    (∃ (dg : AdelicVolume F (group F)) (V : TorusVolumes p),
      dg.covolume = 1 ∧ ∀ E, (V E).covolume = 2) ∧
    ∀ dg : AdelicVolume F (group F),
      (∀ V : TorusVolumes p, ∃ M : OrbitalData I dg, M.Transported V) ∧
      ∀ (V W : TorusVolumes p) (M N : OrbitalData I dg), M.Transported V → N.Transported W →
        ∀ (f : AdelicGroupPoints F (group F) → ℂ), Continuous f → HasCompactSupport f →
          (∀ t a, traceVolume I V t * M.value f t a = traceVolume I W t * N.value f t a) ∧
          M.elliptic f V = N.elliptic f W

end Langlands.Stabilization.Elliptic.SL2
