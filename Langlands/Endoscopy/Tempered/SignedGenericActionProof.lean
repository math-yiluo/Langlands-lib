import Langlands.Endoscopy.Tempered.SignedGenericActionStatement
import Langlands.Endoscopy.Tempered.SignedLeviWhittakerProof
import Langlands.Endoscopy.Tempered.SignedLeviNaturalityProof
import Langlands.Endoscopy.Tempered.LeviOccurrenceDescentProof
import Langlands.Endoscopy.Tempered.ClassicalGenericActionProof

/-! # Generic action for a signed presentation after connected restriction

The shifted operators of a signed presentation are natural on the product of
the GL factors with the connected residual group and fix the transported
Whittaker functionals there. Descent to the connected inducing classes gives
the equivalences, the trace identity and their Whittaker invariance; the open
cell comparison and the Whittaker equation then give `FixesGeneric`.
-/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable
open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining Whittaker

universe u v w i g r o a h j l k s t

/-- A Whittaker functional on a retract of a pullback is fixed by an operator `E`
compatible with an operator `A` on the ambient representation, provided `A` fixes
every functional for the pushed-forward character. -/
private theorem fixRetract {M L X Y : Type*} [Group M] [Group L]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (ι : L →* M) (U : Subgroup L) (χ : U →* ℂˣ)
    (e : U ≃* U.map ι) (he : ∀ n, (e n).val = ι n.val)
    (τ : Representation ℂ M X) (π : Representation ℂ L Y)
    (A : Module.End ℂ X) (E : Module.End ℂ Y)
    (hf : ∀ Ω : functionals (U.map ι) (χ.comp e.symm.toMonoidHom) τ, Ω.val.comp A = Ω.val)
    (f : π.IntertwiningMap (τ.comp ι)) (q : Representation.IntertwiningMap (τ.comp ι) π)
    (hq : ∀ x, q (f x) = x) (hE : ∀ x, f (E x) = A (f x))
    (ω : functionals U χ π) : ω.val.comp E = ω.val := by
  have hv : ω.val.comp q.toLinearMap ∈ functionals (U.map ι) (χ.comp e.symm.toMonoidHom) τ := by
    intro m x
    obtain ⟨n, rfl⟩ := e.surjective m
    change ω.val (q (τ (e n).val x)) = (χ (e.symm (e n)) : ℂ) * ω.val (q x)
    rw [he, e.symm_apply_apply, ← ω.property n]
    exact congrArg ω.val (Representation.IntertwiningMap.isIntertwining _ _ q n.val x)
  apply LinearMap.ext
  intro x
  have hh := LinearMap.congr_fun (hf ⟨_, hv⟩) (f x)
  change ω.val (q (A (f x))) = ω.val (q (f x)) at hh
  rw [← hE, hq, hq] at hh
  exact hh

set_option maxHeartbeats 3200000 in
theorem signedGenericAction : SignedGenericActionStatement.{u,v,w,i,g,r,o,a,h,j,l,k,s,t} := by
  intro W _ _ K B D R x p U F ht temp ha ecr lifts inv z ε prod hc Q hp N ψ N₀ ξ hg L hdim hfix
    μ H hH θ G _ _ _ _ _ _ _ P d _ _ _ _ ν _ α U₀ χ₀ hμ hw hN hN₀ τ σ A S J V _ _ π hπ
    tag htag heq
  let := F.countGL
  let := F.countRes
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let ι := H.subtype.comp α.toMonoidHom
  let e := U₀.equivMapOfInjective ι (Subtype.val_injective.comp α.injective)
  let χ' := χ₀.comp e.symm.toMonoidHom
  have he (m : U₀) : (e m).val = ι m.val := rfl
  have hχ (m : U₀) : χ' (e m) = χ₀ m := congrArg χ₀ (e.symm_apply_apply m)
  have hn (j) (n : N (p.gl j)) :
      ∃ b : U₀.map ι, b.val = (Pi.mulSingle j n.val, 1) ∧ χ' b = ψ _ n := by
    obtain ⟨m, hm, hm'⟩ := hN j n
    exact ⟨e m, hm, (hχ m).trans hm'⟩
  have hn₀ (n : N₀) : ∃ b : U₀.map ι, b.val = (1, n.val) ∧ χ' b = ξ n := by
    obtain ⟨m, hm, hm'⟩ := hN₀ n
    exact ⟨e m, hm, (hχ m).trans hm'⟩
  have hs (b : Q.Occ) := signedLeviWhittaker R p U F ht temp ha ecr lifts inv z ε prod N ψ N₀ ξ
    hg hdim hfix (U₀.map ι) χ' hn hn₀ b (fun c h => hp c b (congrArg Subtype.val h))
  obtain ⟨A', hA, nat⟩ := signedLeviNaturality R p U z ε hp hc (fun b => (hs b).2.2.1)
  obtain ⟨E, hE, htr⟩ := leviOccurrenceDescent μ H hH ν α θ d.levi hμ hw τ
    (fun b => R.inducing_admissible p (Q.toSupport b)) A' nat S π hπ tag htag heq
  have hem (c b) (f : (π c).IntertwiningMap (σ b)) (y : V c) : f (E c y) = A b (f y) :=
    (hE c b f y).trans (LinearMap.congr_fun (hA b) (f y))
  have hlev (c) (ω : functionals U₀ χ₀ (π c)) : ω.val.comp (E c).toLinearMap = ω.val := by
    obtain ⟨b, i, rfl⟩ := htag c
    obtain ⟨a⟩ := heq b i
    let f := ((S b).inc i).comp a.symm.toIntertwiningMap
    let q := a.toIntertwiningMap.comp ((S b).proj i)
    apply fixRetract ι U₀ χ₀ e he (τ b) (π (tag b i)) (A b) (E (tag b i)).toLinearMap
      (hs b).2.2.2 f q _ (hem _ _ f) ω
    intro y
    change a ((S b).proj i ((S b).inc i (a.symm y))) = y
    rw [(S b).retract, a.apply_symm_apply]
  refine ⟨E, hem, ?_, hlev, ?_⟩
  · intro b f
    have h := htr b f
    rw [hA] at h
    exact h
  · intro Y χ C T Δ hP hdom hemb hker hgen
    apply selfMapFixesGeneric.{h,l,j,s,t} P d π T E Δ Y χ
    · exact fun c hc' => (hgen c hc').1
    · intro c hc'
      obtain ⟨_, hrank, hsm, ω, Ω, Ωd, hω, hΩ, hJ, hJd, hW⟩ := hgen c hc'
      refine ⟨Ω, Ωd, hΩ, hW, ?_⟩
      exact jacquetValue_comp_map C χ P (E c) hJ hJd hrank hP hdom hemb hker hsm (hlev c ω)
        (fun h0 => hω (Subtype.ext h0))

end Langlands.Endoscopy.Tempered
