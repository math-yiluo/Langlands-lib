import Langlands.Stabilization.Local.TwistedDimension
import Langlands.Endoscopy.Weighted.OrbitalSupportProof
import Langlands.Representation.Twist.ContinuousCharacterProof
import Langlands.BruhatTits.Unipotent.RationalPointCompactOpen

/-! # Twisted orbital classes as a character-equivariant quotient -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open HarmonicAnalysis MeasureTheory QuotientIntegration MulAction
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F}

private theorem normalized_pull (p : Regular M.α) (g : rationalPoints M.G)
    (f f' : SchwartzBruhat (rationalPoints M.G))
    (hf : ∀ x, f' x = f ((rationalTwist M.α).conj g⁻¹ x)) :
    M.D.normalized M.d p f' = (M.D.ω g : ℂ) * M.D.normalized M.d p f := by
  let B := rationalTwist M.α
  let m := M.D.neutral p
  let r := rightTranslate (neutralPoints (M.D.model p).i) g⁻¹
  let W := weightedOrbit B p.val (M.D.le p) M.D.ω
  have hW : W f' = fun q => (M.D.ω g : ℂ) * W f (r q) := by
    unfold W weightedOrbit
    split
    · funext q
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      change _ = _ * descend _ _ _ (Quotient.mk _ (x * g⁻¹))
      rw [descend_mk, descend_mk, hf, ← B.conj_mul, map_mul, map_inv]
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp
    · funext q
      exact (mul_zero _).symm
  change sqrtDiscriminant M.α p.val * (∫ q, W f' q ∂m.ν) =
    _ * (sqrtDiscriminant M.α p.val * (∫ q, W f q ∂m.ν))
  have hr : (∫ q, W f (r q) ∂m.ν) = ∫ q, W f q ∂m.ν :=
    MeasurePreserving.integral_comp' (f := r.toMeasurableEquiv)
      (m.compat.right_invariant g⁻¹) (W f)
  rw [hW, integral_const_mul, hr, mul_left_comm]

private theorem normalized_fibre {Y : Type*} [TopologicalSpace Y] (A : Coordinates M Y)
    (p : Regular M.α) (f : SchwartzBruhat (rationalPoints M.G))
    (hf : ∀ x, A.P.value x = A.index p → f x = 0) : M.D.normalized M.d p f = 0 := by
  have hz : weightedOrbit (rationalTwist M.α) p.val (M.D.le p) M.D.ω f = 0 := by
    unfold weightedOrbit
    split
    · funext q
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      rw [descend_mk, hf _ (A.P.invariant x p.val), mul_zero, Pi.zero_apply]
    · rfl
  change sqrtDiscriminant M.α p.val * orbital (rationalTwist M.α) p.val (M.D.le p)
    (M.D.neutral p) M.D.ω f = 0
  simp [orbital, hz]

private theorem smooth_source (M : SourceSpace F) [NonarchimedeanGroup (rationalPoints M.G)] :
    IsLocallyConstant M.D.ω := by
  have hc : Continuous M.D.ω := by
    refine Units.continuous_iff.mpr ⟨M.D.continuous, ?_⟩
    simpa only [Function.comp_def, map_inv] using M.D.continuous.comp continuous_inv
  have hs := RankinSelberg.isLocallyConstant_of_continuous_complex_character M.D.ω hc
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  obtain ⟨s, ho, hx, he⟩ := (IsLocallyConstant.iff_exists_open _).mp hs x
  exact ⟨s, ho, hx, fun y hy => Units.ext (he y hy)⟩

theorem twistedDimension : TwistedDimensionStatement := by
  intro F _ _ _ _ _ M Y _ _ A y
  let _ : NonarchimedeanGroup (rationalPoints M.G) := by
    refine { is_nonarchimedean := ?_ }
    intro U hU
    obtain ⟨K, _, hKU⟩ := (Langlands.Topology.LocallyProfiniteProof.vanDantzig
      (rationalPoints M.G)).mp (BruhatTits.rationalPoint_isLocallyProfinite F M.G) |>.2 U hU
    exact ⟨K, hKU⟩
  let B := rationalTwist M.α
  let act : MulAction (rationalPoints M.G) (rationalPoints M.G) :=
    { smul := fun g x => B.conj g⁻¹ x
      one_smul := fun x => by
        change B.conj (1 : rationalPoints M.G)⁻¹ x = x
        rw [inv_one]
        exact (B.centralizer x).one_mem
      mul_smul := fun g h x => by
        change B.conj (g * h)⁻¹ x = B.conj g⁻¹ (B.conj h⁻¹ x)
        rw [mul_inv_rev, B.conj_mul] }
  let _ : SMul (rationalPoints M.G) (rationalPoints M.G) := act.toSMul
  let hcAct : ContinuousSMul (rationalPoints M.G) (rationalPoints M.G) := by
    have hα : Continuous (rationalPoints.mapEquiv M.α) :=
      Langlands.AlgebraicGeometry.PointTopology.continuous_rationalPointMap F M.α.hom.hom.hom
    constructor
    change Continuous fun x : rationalPoints M.G × rationalPoints M.G =>
      (x.1⁻¹)⁻¹ * x.2 * rationalPoints.mapEquiv M.α x.1⁻¹
    exact (continuous_fst.inv.inv.mul continuous_snd).mul (hα.comp continuous_fst.inv)
  let q := Quotient.mk (orbitRel (rationalPoints M.G) (rationalPoints M.G))
  have cover (z : Y) (R : Set (rationalPoints M.G))
      (hr : ∀ x, A.P.value x = z → ∃ r ∈ R, B.IsConjugate ⊤ r x) :
      q '' (A.P.value ⁻¹' {z}) ⊆ q '' R := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, h, g, _, hg⟩ := hr x hx
    refine ⟨r, h, Eq.symm (Quotient.sound (orbitRel_apply.mpr ⟨g⁻¹, ?_⟩))⟩
    change B.conj (g⁻¹)⁻¹ r = x
    rwa [inv_inv]
  let P : OrbitalSpace M.tests A.index :=
    { G := rationalPoints M.G
      X := rationalPoints M.G
      action := act
      continuous := hcAct
      π := A.P.value
      cont := A.P.continuous
      invariant := fun g x => A.P.invariant g⁻¹ x
      finite := by
        intro z
        have he : A.P.value ⁻¹' {z} = overSemisimple M.α (semisimpleFibre (M := M) A.P z) :=
          A.jordan.preimage fun _ hs => ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩
        have hr := (A.reps z).finiteOrbits
        rw [← he] at hr
        obtain ⟨R, hf, hc⟩ := hr
        exact (hf.image q).subset (cover z R hc)
      ω := M.D.ω
      smooth := smooth_source M
      test := M.tests.classOf
      onto := M.tests.kernel.mkQ_surjective
      transforms := by
        intro g f
        apply (orbitalQuotient M.tests).2
        intro p
        rw [map_smul]
        exact normalized_pull (M := M) p g f (Hecke.TestFunction.pullback (Homeomorph.smul g) f)
          (fun _ => rfl)
      fiber := fun p f h => normalized_fibre A p f h }
  have hf := P.fiberDimension Distribution.finiteOrbitCharacterTests y
  unfold regularNear
  rw [nhdsSet_singleton]
  refine ⟨hf.1, fun R hR hr => hf.2.trans ?_⟩
  exact (Set.ncard_le_ncard (cover y R hr) (hR.image q)).trans (Set.ncard_image_le hR)

end Langlands.Stabilization.Local.Twisted
