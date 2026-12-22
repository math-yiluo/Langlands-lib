import Langlands.Endoscopy.TransferFactor.RealCompound
import Langlands.Endoscopy.Real.RealEllipticCohomologyProof

/-! # Cancellation of the two torus characters in the real comparison -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter Langlands.Weil.Archimedean
open Langlands.Endoscopy.Real Langlands.Endoscopy.EvenOrthogonal
open Langlands.Endoscopy.Real.EllipticCohomology Langlands.Endoscopy.Real.EllipticPlanes
open Langlands.Endoscopy.Real.EllipticPairing Langlands.Endoscopy.Real.EllipticCompound

namespace Langlands.Endoscopy.TransferFactor
namespace RealCompound

section Cocycle

variable {Γ A : Type} [Group Γ] [AddCommGroup A]
  {p : RealWeil →* Γ} {ρ : Representation ℤ Γ A}
  {c c' : RealWeil → Multiplicative A →* ℂˣ}

lemma mul_cocycle (h : IsDualCocycle p ρ c) (h' : IsDualCocycle p ρ c') :
    IsDualCocycle p ρ (c * c') := by
  intro w v
  rw [Pi.mul_apply, h, h']
  exact mul_mul_mul_comm (c w) _ (c' w) _

lemma div_cocycle (h : IsDualCocycle p ρ c) (h' : IsDualCocycle p ρ c') :
    IsDualCocycle p ρ (c / c') := by
  intro w v
  rw [Pi.div_apply, h, h']
  exact mul_div_mul_comm (c w) _ (c' w) _

lemma boundary_cocycle (t : Multiplicative A →* ℂˣ) :
    IsDualCocycle p ρ (fun w => dualAct p ρ w t * t⁻¹) := by
  intro w v
  have ha : dualAct p ρ (w * v) t = dualAct p ρ w (dualAct p ρ v t) := by
    apply MonoidHom.ext
    intro y
    change t (Multiplicative.ofAdd (ρ (p (w * v))⁻¹ y.toAdd)) =
      t (Multiplicative.ofAdd (ρ (p v)⁻¹ (ρ (p w)⁻¹ y.toAdd)))
    rw [map_mul, mul_inv_rev, map_mul]
    rfl
  dsimp only
  rw [ha]
  change _ = dualAct p ρ w t * t⁻¹ *
    (dualAct p ρ w (dualAct p ρ v t) * (dualAct p ρ w t)⁻¹)
  erw [mul_comm (dualAct p ρ w t), mul_assoc, mul_comm (dualAct p ρ w (dualAct p ρ v t))
    (dualAct p ρ w t)⁻¹, mul_inv_cancel_left, mul_comm]

variable {U : Type} [CommGroup U]
  {pair : (RealWeil → Multiplicative A →* ℂˣ) → U →* ℂˣ}

lemma quotient_eval (hp : IsTorusPairing p ρ pair) (h : IsDualCocycle p ρ c)
    (h' : IsDualCocycle p ρ c') (t : Multiplicative A →* ℂˣ)
    (d : RealWeil → Multiplicative A →* ℂˣ)
    (he : c = c' * (fun w => dualAct p ρ w t * t⁻¹) * d) :
    pair c = pair c' * pair d := by
  have hb := boundary_cocycle (p := p) (ρ := ρ) t
  have hc := mul_cocycle h' hb
  have hd := div_cocycle h hc
  have hd' : c / (c' * (fun w => dualAct p ρ w t * t⁻¹)) = d := by
    rw [he]
    exact mul_div_cancel_left _ d
  rw [hd'] at hd
  erw [he, hp.map_mul _ _ hc hd, hp.map_mul _ _ h' hb, hp.coboundary, mul_one]

lemma eval_product {I : Type} (hp : IsTorusPairing p ρ pair)
    (f : I → RealWeil → Multiplicative A →* ℂˣ)
    (hf : ∀ i, IsDualCocycle p ρ (f i)) (s : Finset I) :
    IsDualCocycle p ρ (∏ i ∈ s, f i) ∧ pair (∏ i ∈ s, f i) = ∏ i ∈ s, pair (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    have h1 : IsDualCocycle p ρ 1 := by
      intro w v
      exact (one_mul (1 : Multiplicative A →* ℂˣ)).symm
    have h := hp.map_mul _ _ h1 h1
    rw [one_mul (1 : RealWeil → Multiplicative A →* ℂˣ)] at h
    exact ⟨h1, (mul_left_cancel ((mul_one (pair 1)).trans h)).symm⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, hp.map_mul _ _ (hf i) ih.1, ih.2]
    exact ⟨mul_cocycle (hf i) ih.1, rfl⟩

end Cocycle

variable {m : ℕ} {Y : Type} [CommGroup Y] [TopologicalSpace Y]
  {π : Y →ₜ* (Fin m → Circle)} {T : CommGroupScheme (Spec (CommRingCat.of ℝ))}
  {liftIso : Y ≃* Rational T} {J : EllipticDual m →* TorusDual T}
  {pair : TorusPairingFamily ℝ ℂ RealWeil}

lemma angular_product (n : Multiplicative (Fin m → ℤ)) :
    (fun w => J (EllipticWeil.angular n w)) =
      ∏ i, fun w => J (EllipticWeil.angular (Multiplicative.ofAdd (Pi.single i (n.toAdd i))) w) := by
  funext w
  rw [Finset.prod_apply, ← map_prod]
  apply congrArg J
  funext k
  rw [Finset.prod_apply]
  cases k with
  | none => simp [EllipticWeil.angular]
  | some k =>
    change (planeCharacter 1) w.complexPart ^ n.toAdd k =
      ∏ i, (planeCharacter 1) w.complexPart ^ ((Pi.single i (n.toAdd i) : Fin m → ℤ) k)
    rw [Finset.prod_eq_single_of_mem k (Finset.mem_univ _)]
    · rw [Pi.single_eq_same]
    · intro i _ hi
      rw [Pi.single_eq_of_ne (Ne.symm hi), zpow_zero]

lemma transported_section (h : IsAngularPairing π liftIso J pair)
    (hp : IsTorusPairing q (cocharacterLattice.galoisRepresentation ℝ ℂ T) (pair T))
    (r : PairSigns m) (b : Half m → ℕ) (hb : b none = 0) (y : Y) :
    IsDualCocycle q (cocharacterLattice.galoisRepresentation ℝ ℂ T)
        (fun w => J (ellipticSection b w).left) ∧
      pair T (fun w => J (ellipticSection b w).left) (liftIso y) =
        pull π (frequency r b).2 y := by
  let n := (frequency r b).2
  have hs : (fun w => J (ellipticSection b w).left) =
      (fun w => J (EllipticWeil.angular n w)) := by
    funext w
    rw [← EllipticWeil.normal_section r b hb]
    rfl
  have hc (n' : Multiplicative (Fin m → ℤ)) :
      IsDualCocycle q (cocharacterLattice.galoisRepresentation ℝ ℂ T)
        (fun w => J (EllipticWeil.angular n' w)) := by
    intro w v
    dsimp only
    rw [EllipticWeil.angular_mul, map_mul, h.equivariant]
  rw [hs]
  refine ⟨hc n, ?_⟩
  rw [angular_product, (eval_product hp _ (fun i => hc (Multiplicative.ofAdd
    (Pi.single i (n.toAdd i)))) Finset.univ).2, MonoidHom.finsetProd_apply]
  exact Finset.prod_congr rfl fun i _ => h.circle i _ y

lemma sign_after_cancellation {P : Pairing m} (hP : Normalized P)
    {e : Dual π ≃* (Lifted π →ₜ* ℂˣ)} (he : ∀ d, e (project π d) = EllipticCompound.restrict π P d)
    (r : PairSigns m) (b : Half m → ℕ) (τ : Y →ₜ* ℂˣ) (x : compatible π) (v : ℂˣ)
    (hv : τ x.val.2 * v = pull π (frequency r b).2 x.val.2) :
    Agrees e r b τ x v := by
  obtain ⟨z, hz, hu⟩ := coordinates_of_lift π realEllipticCohomology x
  have hi : z⁻¹ = z := ellipticSigns_injective m (by rw [map_inv, ellipticSigns_inv])
  have heq : deltaIII e r b τ x * v = signLabel m z r := by
    rw [EllipticCompound.split he, hz, map_inv, map_inv,
      (show ∀ (f : EllipticCohomology.H1 m →ₜ* ℂˣ) a, f⁻¹ a = (f a)⁻¹ from fun _ _ => rfl),
      normalized_iff.mp hP]
    change τ x.val.2 * (signLabel m r z * pull π (frequency r b).2 x.val.2)⁻¹ * v = _
    rw [mul_right_comm, hv, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul,
      ← map_inv, hi, signLabel_comm]
  refine ⟨⟨z, ⟨hz, heq⟩, fun z' hz' => hu z' hz'.1⟩, ?_⟩
  intro d s t a f E F w n hn u hp
  obtain ⟨p, ⟨hp', he'⟩, _⟩ := E.class_lift F w hn u
  rw [E.represents_unique F hp' hp] at he'
  have hsign : z = w.pullSigns t / s :=
    congrArg Prod.fst ((realEllipticCohomology m).1 (hz.symm.trans he'))
  rw [heq, hsign]

lemma compare_images {A B : Type} [Group A] [Group B] (j : A →* B)
    (hj : Function.Injective j) {g h : B} {f u c : A}
    (hc : h = j c * g) (he : j f * g = j u * h) : f = u * c := by
  rw [hc, ← mul_assoc, ← map_mul] at he
  exact hj (mul_right_cancel he)

variable {L : TwistedMatrixLGroup RealWeil} {a : RealWeil → ComplexGL L.n}
  {G H : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {D : EndoscopicDatum L a} {C : VaryingSections.QuasiSplitChoice ℝ ℂ L G H}
  {s₀ sH : RealWeil → ComplexGL L.n}

set_option maxHeartbeats 650000 in
lemma value_eq {liftIso : Y ≃* Rational C.torus} {J : EllipticDual m →* TorusDual C.torus}
    (h : IsAngularPairing π liftIso J pair) (r : PairSigns m) (b : Half m → ℕ) (hb : b none = 0)
    {φH : RealWeil → TorusDual C.torus}
    (hφ : IsDualCocycle q (cocharacterLattice.galoisRepresentation ℝ ℂ C.torus) φH)
    (hm : Matches D C s₀ sH (fun w => J (ellipticSection b w).left) φH)
    {τ : Y →ₜ* ℂˣ} (hτ : ∀ y, τ y = pair C.torus φH (liftIso y))
    (y : Y) (hy : liftIso y = Abelianization.of C.image)
    {v : ℂˣ} (hv : HasValue D C s₀ sH pair v) :
    τ y * v = pull π (frequency r b).2 y := by
  obtain ⟨_, _, _, hp, c, ⟨h₀, _, cG, cH, hG, hH, hc⟩, rfl⟩ := hv
  obtain ⟨t, ht⟩ := hm cG cH hG hH
  obtain ⟨hG', hr⟩ := transported_section h hp r b hb y
  have eq : (fun w => J (ellipticSection b w).left) =
      φH * (fun w => dualAct q (cocharacterLattice.galoisRepresentation ℝ ℂ C.torus) w t * t⁻¹)
        * c := by
    funext w
    exact compare_images C.dualTorus h₀.injective (hc w) (ht w)
  rw [← hr, quotient_eval hp hG' hφ t c eq, MonoidHom.mul_apply, hτ, hy]

end RealCompound

open RealCompound in
/-- Comparison of the ordinary torus term and the real compound pairing. -/
theorem realCompoundComparison : RealCompoundComparisonStatement := by
  intro L a G H _ _ D C s₀ sH pair hv m Y _ _ _ π liftIso J h r b hb φH hφ hm τ hτ P hP e he x hx
  have ho : HasValue D C s₀ sH pair (ordinary D C s₀ sH pair) :=
    isDeltaIIITwoValue_deltaIIITwo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv
  have hvalue := value_eq h r b hb hφ hm hτ x.val.2 hx ho
  refine ⟨?_, sign_after_cancellation hP he r b τ x _ hvalue⟩
  intro v hv'
  exact mul_left_cancel ((value_eq h r b hb hφ hm hτ x.val.2 hx hv').trans hvalue.symm)

end Langlands.Endoscopy.TransferFactor
