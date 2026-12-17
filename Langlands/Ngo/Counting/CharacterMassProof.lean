import Langlands.Ngo.Counting.CharacterMass
import Langlands.Ngo.Counting.LocalMassProof
import Langlands.Ngo.Counting.InertiaTransportProof
import Langlands.Ngo.Counting.TransporterClassProof
import Langlands.GroupTheory.CoinvariantExtension

/-! # From the rational orbit invariant to the character-weighted local mass -/

namespace Langlands.Ngo.Counting

open CategoryTheory MeasureTheory MulAction TwistedCoset GroupTheory
open GroupoidCardinality Endoscopy.ActionOrbital Endoscopy.LocalDuality
open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit

universe u v w t r i l a c n

/-- Lift the twist class to torsion using its pointwise membership in the image of `ν`. -/
private theorem intrinsicClass {P : Type i} [CommGroup P] {M : Type l} [MulAction P M]
    {s : P ≃* P} {τ : M ≃ M} {he : ∀ a m, τ (a • m) = s a • τ m}
    {S : Type*} (ν : S → CommGroup.torsion (TwistCoinvariants s))
    (hk : ∀ z : TwistedGroupoid s τ he, ∃ k, (ν k).val = GroupTheory.twistClass s z.back.twist) :
    ∃ cl : Weight (TwistedGroupoid s τ he) (CommGroup.torsion (TwistCoinvariants s)),
      (∀ z, (cl.val z).val = GroupTheory.twistClass s z.back.twist) ∧
      ∀ z, ∃ k, ν k = cl.val z := by
  have htors (z : TwistedGroupoid s τ he) :
      GroupTheory.twistClass s z.back.twist ∈ CommGroup.torsion (TwistCoinvariants s) := by
    obtain ⟨k, h⟩ := hk z
    rw [← h]
    exact (ν k).property
  refine ⟨⟨fun z => ⟨GroupTheory.twistClass s z.back.twist, htors z⟩, ?_⟩, fun _ => rfl, ?_⟩
  · intro x y f
    apply Subtype.ext
    change GroupTheory.twistClass s x.back.twist = GroupTheory.twistClass s y.back.twist
    have ht : f.hom * x.back.twist * (s f.hom)⁻¹ = y.back.twist :=
      congrArg TwistedPoint.twist f.map_val
    rw [← ht, map_mul, map_mul, map_inv, twistClass_apply,
      mul_comm (GroupTheory.twistClass s f.hom), mul_assoc, mul_inv_cancel, mul_one]
  · intro z
    obtain ⟨k, h⟩ := hk z
    exact ⟨k, Subtype.ext h⟩

set_option maxHeartbeats 1400000 in
/-- A rational endpoint gives a class in the Galois kernel. Its character agrees
with the weight of the loop transporter in the normalized orbital mass. -/
theorem characterMass : CharacterMassStatement.{u,v,w,t,r,i,l,a,c,n} := by
  intro Γ _ _ I Fr B _ _ X _ _ _ x _ h A H _ _ α hα hv G _ σ J hJ Y _ θ hθ
    F Q _ _ _ _ _ _ _ _ _ E f hE y hJE hJx hback K L U V hL hLang hV hK htest
    P _ s φ hφ hσ hker R _ j b hb e heval C _ _ sC q hq hqs hqk M _ τ he _ D hD hact
    T N dg _ dt _ _ ι hKo hKc hvol hNo hNc hA hι
  -- Compare orbits and conjugations for the normalized mass formula.
  have hcomm (a d : stabilizer G y) : Commute a d := by
    obtain ⟨a, rfl⟩ := b.surjective a
    obtain ⟨d, rfl⟩ := b.surjective d
    exact (show Commute a d from mul_comm a d).map b
  obtain ⟨horb, ι', hι', hconj⟩ := inertiaTransport Γ I B X x h H α hα hv G (rational σ) J
    E.toMulEquiv hJE Y (fun p => (f p).val) hJx hcomm
  have horbit (p : fixedPoints Γ X) : p.val ∈ orbit B x.val ↔ (f p).val ∈ orbit G y := by
    refine ⟨fun hp => ?_, hback p⟩
    obtain ⟨u, hu⟩ := (horb p).mp hp
    exact ⟨J u, hu⟩
  have eqι (a : T) : (ι' a).val = (ι a).val := (hι' a).trans (hι a).symm
  obtain ⟨hf, hmass⟩ := localMass Γ B X x h A G σ Y θ hθ E f hE horbit hcomm K L U V
    hL hLang hV hK htest P s φ hφ hσ hker M τ he D hD hact dg dt ι hKo hKc hvol hNo hNc hA
    (fun d g hg a u hu => hconj d g hg a u (by rw [eqι]; exact hu))
  -- Relate Galois invariants to twist classes for arbitrary corresponding transporters.
  have hclass := transporterClass Γ I Fr B X x h H α hα hv G σ J hJ Y (fun p => (f p).val)
    (fun u p => (hJx u p).mp) R j P s (φ.comp b.toMonoidHom) φ hσ
    (fun a u d hu ha => ⟨b (j a), hb a u d hu ha, rfl⟩) e heval
  let ν := fun k : Kernel B x => e (mapContinuousH1 α.toMonoidHom hα k.val)
  have hk (z : TwistedGroupoid s τ he) : ∃ k, (ν k).val = GroupTheory.twistClass s z.back.twist := by
    obtain ⟨c, hc⟩ := hφ z.back.twist
    obtain ⟨g, hg⟩ := (twistPartition.{w,t,i,l,0} G σ L hL hLang Y y hcomm P s φ hφ hσ hker
      M τ he (fun m => (D m).val) hD hact z).1 c hc
    -- The inverse of the coset representative carries y to a rational endpoint.
    have hy : θ (g • y) = g • y := by
      rw [hθ, show θ y = y from (f x).property, ← inv_smul_eq_iff, ← mul_smul, hg]
      exact c.property
    obtain ⟨p, hp⟩ := f.surjective ⟨g • y, hy⟩
    have ep : (f p).val = g • y := congrArg Subtype.val hp
    obtain ⟨a, ha⟩ := hback p ⟨g, ep.symm⟩
    change a • x.val = p.val at ha
    let d : Transporter B x := ⟨a, by rw [ha]; exact p.property⟩
    have hd : g • y = (f ⟨d.val • x.val, d.property⟩).val := by
      exact ep.symm.trans (congrArg (fun v => (f v).val) (Subtype.ext ha.symm))
    refine ⟨⟨invariant B x h d, ?_⟩, (hclass d g hd c hg).trans (congrArg _ hc)⟩
    change Quotient.mk _ (includeCocycle B x (transporterCocycle B x d)) = neutral Γ B
    symm
    refine Quotient.sound ⟨a, fun γ => ?_⟩
    change a⁻¹ * (γ • a) = a⁻¹ * 1 * (γ • a)
    rw [mul_one]
  obtain ⟨cl, hcl, hmem⟩ := intrinsicClass ν hk
  refine ⟨hf, cl, hcl, hmem, ?_⟩
  intro κ
  -- Only the restriction of this extension to torsion will enter either weight.
  obtain ⟨χ, _, _, hext⟩ := (coinvariantExtension P C s sC q hq hqs hqk).2.2.2 ℂˣ
    (κ.comp e.symm.toMonoidHom)
  let χ' := χ.comp (GroupTheory.twistClass s)
  have hχ (p : P) : χ' (s p) = χ' p := congrArg χ (twistClass_apply s p)
  have hwt : classWeight cl (κ.comp e.symm.toMonoidHom) = twistWeight s τ he χ' hχ := by
    unfold classWeight twistWeight
    congr 1
    funext z
    have hz := hext (cl.val z)
    rw [hcl] at hz
    exact congrArg Units.val hz.symm
  rw [hwt]
  apply hmass χ' hχ
  intro d g hg c hc
  have hw := hext (e (mapContinuousH1 α.toMonoidHom hα (invariant B x h d)))
  change χ _ = κ (e.symm (e _)) at hw
  rw [hclass d g hg c hc, MulEquiv.symm_apply_apply] at hw
  exact congrArg Units.val hw.symm

end Langlands.Ngo.Counting
