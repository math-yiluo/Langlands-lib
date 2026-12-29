import Langlands.Endoscopy.Cover.EndoscopicLabel
import Langlands.Endoscopy.Cover.EndoscopicPairProof
import Langlands.Endoscopy.Cover.PinningCorrectionProof
import Langlands.Endoscopy.Cover.TitsLiftProof
import Langlands.Endoscopy.Cover.HyperCocycleProof

/-! # The endoscopic hypercocycle from the relative Tits product -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme Parameter TransferFactor Multiplicative EndoscopicPair
open scoped _root_.CategoryTheory.MonObj Classical

universe u

namespace EndoscopicLabel

variable {W Y N X I : Type u} [Group W] [AddCommGroup Y] [AddCommGroup N] [AddCommGroup X]
    {n : ℕ} {ρ : Representation ℤ W Y} {τ : Representation ℤ W N}
    {B : Subgroup (ComplexGL n × W)}
    {R : RootPairing I ℤ X Y} {a : R.Base} {j : DualPoints Y →* ComplexGL n}
    {y : I → Multiplicative ℂ →* ComplexGL n}

private lemma conj_conj {G : Type*} [Group G] (a b c : G) :
    a * (b * c * b⁻¹) * a⁻¹ =
      (a * b * a⁻¹) * (a * c * a⁻¹) * (a * b * a⁻¹)⁻¹ := by group

private lemma unit_sign (f : τ.IntertwiningMap ρ) (e : Module.Basis a.support ℤ N)
    (π : W →* Equiv.Perm a.support) (m : W → ComplexGL n)
    (hf : ∀ i : a.support, f (e i) = R.coroot i)
    (hπ : ∀ σ i, τ σ (e i) = e (π σ i))
    (hy : ∀ i ∈ a.support, IsDualRootHom B j (R.coroot i) (y i))
    (hact : ∀ σ t, m σ * j t * (m σ)⁻¹ = j (dualAct ρ σ t)) :
    let U := fun (i : a.support) (r : ℂ) => y i (ofAdd r)
    (∀ σ i, m σ * U ((π σ)⁻¹ i) 1 * (m σ)⁻¹ = U i 1 ∨
      m σ * U ((π σ)⁻¹ i) 1 * (m σ)⁻¹ = (U i 1)⁻¹) →
    ∀ σ i, ∃ v : ℂˣ, v ^ 2 = 1 ∧ ∀ r : ℂ,
      m σ * U ((π σ)⁻¹ i) r * (m σ)⁻¹ = U i ((v : ℂ) * r) := by
  intro U hs σ i
  have hu : ∃ v : ℂˣ, v ^ 2 = 1 ∧
      m σ * U ((π σ)⁻¹ i) 1 * (m σ)⁻¹ = U i v := by
    rcases hs σ i with h|h
    · exact ⟨1, one_pow _, h⟩
    · refine ⟨-1, by simp, h.trans ?_⟩
      change (y i (ofAdd (1 : ℂ)))⁻¹ = y i (ofAdd (-1 : ℂ))
      rw [← map_inv]
      rfl
  obtain ⟨v, hv, hv'⟩ := hu
  refine ⟨v, hv, fun r => ?_⟩
  by_cases hr : r = 0
  · subst r
    simp [U]
  obtain ⟨t, ht⟩ := simpleValues_surjective R a (fun _ => Units.mk0 r hr)
  have hval (k : a.support) : (t (ofAdd (R.coroot k)) : ℂ) = r :=
    congrArg Units.val (congrFun ht k)
  have hv₂ : ((dualAct ρ σ t) (ofAdd (R.coroot i)) : ℂ) = r := by
    change (t (ofAdd (ρ σ⁻¹ (R.coroot i))) : ℂ) = r
    rw [← hf i, ← f.isIntertwining, hπ, hf]
    exact hval _
  have hconj (k : a.support) (d : DualPoints Y) (z : ℂ) :
      j d * U k z * (j d)⁻¹ = U k ((d (ofAdd (R.coroot k)) : ℂ) * z) :=
    (hy k k.2).2 d (ofAdd z)
  have h1 := hconj ((π σ)⁻¹ i) t 1
  rw [hval, mul_one] at h1
  rw [← h1, conj_conj, hact, hv', hconj, hv₂, mul_comm r]

variable [TopologicalSpace W]

private lemma square (f : τ.IntertwiningMap ρ) (p : HyperCocycle f)
    (hz : HyperCocycle.fst f p ^ 2 = 1) (hc : HyperCocycle.snd f p ^ 2 = 1) :
    p ^ 2 = 1 := by
  apply HyperCocycle.ext f
  · rw [map_pow, hz, map_one]
  · rw [map_pow, hc, map_one]

omit [Group W] [TopologicalSpace W] in
private lemma values (e : Module.Basis a.support ℤ N) (ε : W → a.support → ℂˣ) :
    (fun σ i => adjointPoint e (ε σ) (ofAdd (e i))) = ε := by
  funext σ i
  exact adjointPoint_basis _ _ _

omit [TopologicalSpace W] in
private lemma rebase {J : Type u} (π : W →* Equiv.Perm J)
    (ε ε' : W → J → ℂˣ) (d : J → ℂˣ)
    (he : ∀ σ i, ε' σ i = d i * (d ((π σ)⁻¹ i))⁻¹ * ε σ i) (σ v : W) (i : J) :
    ε σ i * ε v ((π σ)⁻¹ i) * (ε (σ * v) i)⁻¹ =
    ε' σ i * ε' v ((π σ)⁻¹ i) * (ε' (σ * v) i)⁻¹ := by
  have h (a b c x y z : ℂˣ) :
      a * b * c⁻¹ = x * y⁻¹ * a * (y * z⁻¹ * b) * (x * z⁻¹ * c)⁻¹ := by
    rw [mul_mul_mul_comm (x * y⁻¹) a, mul_assoc x y⁻¹, inv_mul_cancel_left,
      mul_inv, mul_mul_mul_comm (x * z⁻¹) (a * b), mul_inv_cancel, one_mul]
  rw [he, he, he, map_mul, mul_inv_rev (π σ) (π v), Equiv.Perm.mul_apply]
  exact h _ _ _ _ _ _

private theorem assemble (f : τ.IntertwiningMap ρ) (e : Module.Basis a.support ℤ N)
    (π : W →* Equiv.Perm a.support) (m : W → ComplexGL n) (z : TwoCocycle ρ)
    (hf : ∀ i : a.support, f (e i) = R.coroot i)
    (hπ : ∀ σ i, τ σ (e i) = e (π σ i)) (hp : IsLocallyConstant π)
    (hm : IsLocallyConstant m) (h1 : m 1 = 1)
    (hy : ∀ i ∈ a.support, IsDualRootHom B j (R.coroot i) (y i))
    (hinj : ∀ i ∈ a.support, Function.Injective (y i))
    (hact : ∀ σ t, m σ * j t * (m σ)⁻¹ = j (dualAct ρ σ t))
    (hz : ∀ σ v, m σ * m v = j (TwoCocycle.eval ρ z (σ,v)) * m (σ * v))
    (hu : ∀ z', (∀ σ v, m σ * m v = j (TwoCocycle.eval ρ z' (σ,v)) * m (σ * v)) → z' = z)
    (hz₂ : z ^ 2 = 1) :
    let U := fun (i : a.support) (r : ℂ) => y i (ofAdd r)
    (∀ σ i, m σ * U ((π σ)⁻¹ i) 1 * (m σ)⁻¹ = U i 1 ∨
      m σ * U ((π σ)⁻¹ i) 1 * (m σ)⁻¹ = (U i 1)⁻¹) →
      ∃ p : HyperCocycle f, IsEndoscopicLabel f e π j m U p ∧
        (∀ p', IsEndoscopicLabel f e π j m U p' → p' = p) ∧
        ∃ hp : p ^ 2 = 1,
          let z := HyperCocycle.fst f p
          let c := HyperCocycle.snd f p
          (∃ hz : z ^ 2 = 1,
            (hyperCharacter f p hp).comp (PontryaginDual.map (HyperCocycle.fst f)) =
              signEvaluation z hz) ∧
          (∃ l : W → DualPoints Y,
            IsLocallyConstant l ∧ l 1 = 1 ∧ (∀ σ, adjointMap f (l σ) = c σ) ∧
            RootMultiplier U π (fun σ => (j (l σ))⁻¹ * m σ) 1 ∧
            ∀ σ v, correctedFactor ρ z l σ v ∈ (adjointMap f).ker) ∧
          ∀ r : a.support → ℂˣ, (∀ i, r i ^ 2 = 1) →
            ∃ p' : HyperCocycle f, IsEndoscopicLabel f e π j m (scaleRoots U r) p' ∧
              hyperClass f p = hyperClass f p' ∧
              ∃ hp' : p' ^ 2 = 1,
                (hyperCharacter f p hp).comp (PontryaginDual.map (hyperClass f)) =
                (hyperCharacter f p' hp').comp (PontryaginDual.map (hyperClass f)) := by
  intro U hunit
  obtain ⟨ε, hε, he, heuniq, _, hcorrect, hdef, hnew⟩ :=
    pinningCorrection W n B I X Y R a j y π m hy hinj (unit_sign f e π m hf hπ hy hact hunit)
  have hi (i : a.support) : Function.Injective (U i) :=
    fun _ _ h => ofAdd.injective (hinj i i.2 h)
  have hdiff := fun σ v => hdef σ v _ (hz σ v)
  obtain ⟨hlc, _, hc₂, hpair, hl, hker, hchange⟩ := endoscopicPair W n I X Y N R a e
    ρ τ f π m U ε z hf hπ hp hm h1 hi he hε hdiff
  let p := HyperCocycle.mk f z (fun σ => adjointPoint e (ε σ)) hlc hpair
  have hcoord : (fun σ i => HyperCocycle.snd f p σ (ofAdd (e i))) = ε := values e ε
  have hsq : p ^ 2 = 1 := square f p hz₂ hc₂
  refine ⟨p, ⟨hz, hcoord.symm ▸ he⟩, ?_, hsq, ⟨hz₂, ?_⟩, ?_, ?_⟩
  · intro p' hp'
    apply HyperCocycle.ext f (hu _ hp'.1)
    funext σ
    apply basis_ext e
    intro i
    exact congrFun (congrFun ((heuniq _ hp'.2).trans hcoord.symm) σ) i
  · exact ContinuousMonoidHom.ext fun _ => rfl
  · obtain ⟨l, hlc', hl₁, heq⟩ := hl
    refine ⟨l, hlc', hl₁, heq, (hcorrect l).2 ?_, hker l heq⟩
    intro σ
    funext i
    have hv := DFunLike.congr_fun (heq σ) (ofAdd (e i))
    change l σ (ofAdd (f (e i))) = adjointPoint e (ε σ) (ofAdd (e i)) at hv
    rw [hf, adjointPoint_basis] at hv
    exact hv
  · intro d hd
    obtain ⟨ε', he', hε', heq⟩ := hnew d hd
    have hi' (i : a.support) : Function.Injective (scaleRoots U d i) := by
      intro r s hrs
      exact mul_left_cancel₀ (d i).ne_zero (hi i hrs)
    obtain ⟨hlc', _, hc₂', hpair', _⟩ := endoscopicPair W n I X Y N R a e
      ρ τ f π m (scaleRoots U d) ε' z hf hπ hp hm h1 hi' he' hε'
      (fun σ v i => (hdiff σ v i).trans (rebase π ε ε' d heq σ v i))
    let p' := HyperCocycle.mk f z (fun σ => adjointPoint e (ε' σ)) hlc' hpair'
    have hcoord' : (fun σ i => HyperCocycle.snd f p' σ (ofAdd (e i))) = ε' := values e ε'
    have hsame : SameHyperClass f p p' := by
      refine ⟨rfl, adjointPoint e d, fun σ => ?_⟩
      change (adjointPoint e (ε σ))⁻¹ * adjointPoint e (ε' σ) =
        adjointPoint e d * (dualAct τ σ (adjointPoint e d))⁻¹
      rw [show ε' σ = _ from funext (heq σ), (hchange d hd).2]
      apply MonoidHom.ext
      intro w
      simp only [MonoidHom.mul_apply, MonoidHom.inv_apply]
      rw [mul_comm, mul_inv_cancel_right]
    have hsq' : p' ^ 2 = 1 := square f p' hz₂ hc₂'
    refine ⟨p', ⟨hz, hcoord'.symm ▸ he'⟩, (hyperClass_eq f _ _).mpr hsame, hsq', ?_⟩
    exact (hyperCocycle.{u,u,u,u} f).2.2.2.2.1 2 p p' hsq hsq' hsame

private lemma tensor_square (R : RootPairing I ℤ X Y) (i : I) :
    tensorPoint R.toLinearMap (-1) (R.root i) ^ 2 = 1 := by
  apply MonoidHom.ext
  intro w
  rw [MonoidHom.pow_apply, MonoidHom.one_apply]
  change ((-1 : ℂˣ) ^ (R.toLinearMap (R.root i) w.toAdd)) ^ 2 = 1
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  simp

private lemma defect_square {Γ : Type u} [Group Γ] [Fintype I] [R.IsReduced]
    {ρY : Representation ℤ Γ Y} {δ : Γ →* RootPairing.Aut R} {q : W →* Γ}
    {s : W → ComplexGL n} (D : DualTits.TwistData B R a ρY δ q j y s)
    (z : TwoCocycle (ρY.comp q)) :
    let m := fun σ => D.lift σ * s σ
    (∀ σ v, m σ * m v = j (TwoCocycle.eval (ρY.comp q) z (σ,v)) * m (σ * v)) →
    z ^ 2 = 1 := by
  intro m hz
  apply (TwoCocycle.rep _).injective
  apply Subtype.ext
  change TwoCocycle.eval _ (z ^ 2) = TwoCocycle.eval (ρY.comp q) 1
  rw [map_pow, map_one]
  funext ⟨σ, v⟩
  have h := D.lift_mul_lift σ v
  rw [D.titsSign_eq] at h
  have hval := D.splitting.injective (mul_right_cancel ((hz σ v).symm.trans h))
  rw [Pi.pow_apply, Pi.one_apply, hval, ← Finset.prod_pow]
  exact Finset.prod_eq_one fun i _ => tensor_square R i

omit [TopologicalSpace W] in
private lemma normalized {Γ : Type u} [Group Γ] [Fintype I] [R.IsReduced]
    {ρY : Representation ℤ Γ Y} {δ : Γ →* RootPairing.Aut R} {q : W →* Γ}
    {s : W → ComplexGL n} (D : DualTits.TwistData B R a ρY δ q j y s) :
    D.lift 1 * s 1 = 1 := by
  have h := D.lift_mul_lift 1 1
  rw [D.titsSign_eq, map_one, one_mul, inv_one, map_one] at h
  have hfalse (i : I) : ¬(a.IsPos i ∧ ¬a.IsPos ((1 : RootPairing.Aut R).indexEquiv i) ∧
      a.IsPos ((1 : RootPairing.Aut R).indexEquiv i)) := fun hi => hi.2.1 hi.2.2
  simp only [hfalse, Finset.filter_false, Finset.prod_empty, map_one, one_mul] at h
  exact mul_right_cancel (h.trans (one_mul _).symm)

end EndoscopicLabel

open EndoscopicLabel

/-- The relative Tits section gives a unique label for the specified
root parametrizations, with invariant class under sign changes. -/
theorem endoscopicLabel : EndoscopicLabelStatement.{u} := by
  intro F K _ _ _ W _ _ _ n A B H _ _ d q I X _ _ P _ b δ j x y s ρ D m R a U
    N _ τ f e π hBA hB hm hf hπ hp hsign
  have h1 : m 1 = 1 := normalized D
  obtain ⟨hmem, _, z, hz, hu, _⟩ :=
    titsLift F K W n A B H d q I X P b j x y s D.lift hBA D.splitting hB
      (fun σ => ⟨_, D.isGaloisWeylTwist σ⟩) h1 hm
  have hact (σ t) : m σ * j t * (m σ)⁻¹ = j (dualAct (ρ.comp q) σ t) := by
    have h := (D.isGaloisWeylTwist σ).2 t
    refine Eq.trans ?_ (h.trans ?_)
    · dsimp only [m]
      group
    · exact congrArg (fun v => j (t.comp (ρ v).toAddMonoidHom.toMultiplicative)) (map_inv q σ).symm
  exact ⟨hmem, assemble f e π m z hf hπ hp hm h1 hB.root_hom hB.root_injective hact hz hu
    (defect_square D z hz) hsign⟩

end Langlands.Endoscopy.Cover
