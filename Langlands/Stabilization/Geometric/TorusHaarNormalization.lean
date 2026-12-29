import Langlands.Stabilization.Geometric.RegularTranslatedLifts
import Langlands.Stabilization.Geometric.TorusOrbitalValues

/-! The product normalization criterion on a one-component torus. -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula Langlands.QuotientIntegration
open MeasureTheory
open scoped Classical CategoryTheory.MonObj

universe u
namespace Langlands.Stabilization.Geometric
open GeometricTests OrbitalLift Ordinary.RationalTest GlobalCentralTorus.Character
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact component_secondCountable place_secondCountable place_locallyCompact
  partTopology GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_locallyCompact GlobalCentralTorus.domain_secondCountable
  orbitMeasurableSpace orbitBorelSpace orbitSnd orbitLC orbitT2

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character}
    {T : GeometricTests ζ V} {B : DistributionBasis ζ V T} {i : M.Index}
    (ht : IsTorus (M.component i).G) (hM : Subsingleton M.Index)

include ht hM in
theorem OrbitalLift.torus_unit {j : M.Indices V} (x : W.domain V j) :
    ∃ m : QuotientMeasure x, m.ν = Measure.dirac (Quotient.mk _ 1) := by
  have hs : Subsingleton (OrbitSpace x) := by
    constructor
    intro a b
    refine Quotient.inductionOn₂ a b fun g h => Quotient.sound ?_
    apply QuotientGroup.rightRel_apply.mpr
    rw [mem_twistedCentralizer,MonoidHom.id_apply]
    have hc : Commute ((h * g⁻¹)⁻¹) x :=
      Subtype.ext (GlobalKGroup.commute_of_torus ht hM _ _).eq
    rw [hc.eq,inv_mul_cancel_right]
  let v : Measure (OrbitSpace x) := Measure.dirac (Quotient.mk _ 1)
  refine ⟨⟨v,by simp [v],?_,?_⟩,rfl⟩
  · exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  · intro g
    have h : Langlands.Induction.quotientRight (twistedCentralizer (MonoidHom.id _) x) g = id :=
      funext fun _ => hs.elim _ _
    rw [h]
    exact MeasurePreserving.id _

namespace DistributionBasis

/-- Each ordinary label acts by a nonzero multiple of evaluation at the
specified point on the central height domain. -/
def TorusValues (B : DistributionBasis ζ V T) (ht : IsTorus (M.component i).G)
    (hM : Subsingleton M.Index) : Prop :=
  ∀ p : W.Domain V, ∃ a : ℂˣ, ∀ f : T.space,
    B.invariant (B.orbital (ζ.orbitalOfTorus ht hM p.2)) f = (a : ℂ) * f.val p

variable {ht hM}

theorem TorusValues.hasIntegral (h : B.TorusValues ht hM) (c : ζ.OrbitalClass V) :
    B.HasOrbitalIntegral c := by
  obtain ⟨_,j,x,_,he,_⟩ := c.property
  have eq : ζ.orbitalOfTorus ht hM x = c := Subtype.ext he.symm
  obtain ⟨a,ha⟩ := h ⟨j,x⟩
  change ∀ f : T.space, B.invariant (B.orbital (ζ.orbitalOfTorus ht hM x)) f = _ at ha
  rw [eq] at ha
  obtain ⟨m,hm⟩ := OrbitalLift.torus_unit ht hM x
  refine ⟨j,x,m,a⁻¹,he.symm,?_,?_⟩
  · intro f
    rw [hm]
    exact integrable_dirac (enorm_lt_top)
  · intro f
    rw [torus_value ht hM,hm,ha,Units.val_inv_eq_inv_val,inv_mul_cancel_left₀ a.ne_zero]
    simp [Measure.real]

theorem TorusValues.kernel (h : B.TorusValues ht hM) : B.regularStableKernel = ⊥ := by
  apply le_bot_iff.mp
  intro f hf
  change f = 0
  apply Subtype.ext
  funext p
  let c := ζ.orbitalOfTorus ht hM p.2
  have hz := (B.mem_regularStableKernel f).mp hf (stableOfTorus ht hM c)
  obtain ⟨a,ha⟩ := h p
  simp only [regularStableSum,stableOfTorus,Finset.sum_singleton,c,ha f] at hz
  exact (mul_eq_zero.mp hz).resolve_left a.ne_zero

theorem TorusValues.normalization (h : B.TorusValues ht hM) (hb : B.stablyNull = ⊥)
    {P : HaarFamily W V} (hp : P.RegularImages ζ) (z : ζ.RegularStableClass V → W.Points V) :
    ∃ N : B.RegularNormalization, P.OnLifts N ∧ ∀ δ, (N.lifts δ).centralOffset = z δ := by
  have hs (δ : ζ.RegularStableClass V) : Subsingleton ↥δ.orbits := by
    constructor
    intro a b
    apply Subtype.ext
    have he := δ.orbits_eq_singleton ht hM b.property
    exact Finset.mem_singleton.mp (he ▸ a.property : a.val ∈ ({b.val} : Finset _))
  exact normalization_of_translates (B := B) (fun _ c => h.hasIntegral c.val)
    hp (hb.trans h.kernel.symm) (.inl hs) z

variable (ht hM)

theorem torus_normalization_iff (B : DistributionBasis ζ V T) :
    Nonempty B.RegularNormalization ↔ B.stablyNull = ⊥ ∧ B.TorusValues ht hM := by
  constructor
  · rintro ⟨N⟩
    exact ⟨N.stablyNull_of_torus ht hM,N.torus_ratio ht hM⟩
  · rintro ⟨hb,h⟩
    obtain ⟨P,hp⟩ := HaarFamily.nonempty_complete W V
    obtain ⟨N,_⟩ := h.normalization hb (hp.regularImages ζ) (fun _ => 1)
    exact ⟨N⟩

end DistributionBasis
end Langlands.Stabilization.Geometric
