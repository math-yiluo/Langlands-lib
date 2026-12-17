import Langlands.Ngo.DeltaCodimension.UniformStrata
import Langlands.Ngo.DeltaCodimension.CameralSeriesProof
import Langlands.Ngo.DeltaCodimension.CartanActionProof
import Langlands.Ngo.DeltaCodimension.KummerSeriesProof
import Langlands.Ngo.DeltaCodimension.CartanExtensionProof
import Langlands.Ngo.DeltaCodimension.RootStratumProof
import Langlands.Ngo.DeltaCodimension.StratumDiscriminantProof
import Langlands.Ngo.Local.CameralArcProof
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.RingTheory.PowerSeries.Substitution

/-! # Split defect and root valuation labels under scalar extension -/

set_option autoImplicit false

namespace Langlands.Ngo.DeltaCodimension

open RootValuation
open scoped Langlands.Ngo.Local

section Descent

open scoped TensorProduct

variable {k K ι X Y : Type*} [Field k] [Field K] [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {w : P.weylGroup} {ζ : k} {m : ι → ℕ}

/-- A single linear functional on the extension field can keep all the
leading root coefficients nonzero. Apply it to each lattice evaluation. -/
private theorem descendCartan [Infinite k] [Finite ι] (φ : k →+* K)
    {y : ℕ → Local.toralLie K X}
    (hy : y ∈ cartanStratum (rootForm K P) (Local.lieAction K P w) (φ ζ) m) :
    (cartanStratum (rootForm k P) (Local.lieAction k P w) ζ m).Nonempty := by
  let := φ.toAlgebra
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := k)
    (fun i => rootForm K P i (y (m i))) (fun i => (hy.2 i).2)
  let z : ℕ → Local.toralLie k X := fun j => LinearMap.liftBaseChange k
    ((f.restrictScalars ℤ).comp ((LinearMap.liftBaseChangeEquiv K).symm (y j)))
  have hz (j : ℕ) (x : X) : z j (1 ⊗ₜ[ℤ] x) = f (y j (1 ⊗ₜ[ℤ] x)) :=
    LinearMap.liftBaseChange_one_tmul k _ x
  refine ⟨z, ?_, ?_⟩
  · intro j
    change ζ ^ j • Local.lieAction k P w (z j) - z j = 0
    apply sub_eq_zero.mpr
    apply (LinearMap.liftBaseChangeEquiv k).symm.injective
    ext x
    have h := sub_eq_zero.mp (show (φ ζ) ^ j • Local.lieAction K P w (y j) - y j = 0
      from hy.1 j)
    have hx := DFunLike.congr_fun h (1 ⊗ₜ[ℤ] x)
    rw [LinearMap.smul_apply, Local.lieAction_apply, smul_eq_mul, ← map_pow] at hx
    rw [LinearMap.liftBaseChangeEquiv_symm_apply, LinearMap.smul_apply, Local.lieAction_apply,
      LinearMap.liftBaseChangeEquiv_symm_apply, hz, hz, ← f.map_smul]
    exact congrArg f hx
  · intro i
    have he (j : ℕ) : rootForm k P i (z j) = f (rootForm K P i (y j)) := hz j (P.root i)
    simp only [he]
    exact ⟨fun j hj => by rw [(hy.2 i).1 j hj, map_zero], hf i⟩

/-- Evaluating a Weyl translate on a twisted arc rotates the parameter. -/
private theorem rotateToral {z : ℕ → Local.toralLie k X}
    (hz : z ∈ twistedArcs (Local.lieAction k P w) ζ) (p : toralAlgebra k X) :
    PowerSeries.rescale ζ (toralArc z p) = toralArc z (toralAction k P w p) := by
  have hr (q : PowerSeries k) : PowerSeries.rescaleAlgHom ζ q = PowerSeries.rescale ζ q :=
    DFunLike.congr_fun (PowerSeries.coe_rescaleAlgHom ζ) q
  have he : (PowerSeries.rescaleAlgHom ζ).comp (toralArc z) =
      (toralArc z).comp (toralAction k P w) := by
    apply toralAlgHom_ext
    intro x
    rw [AlgHom.comp_apply, hr, AlgHom.comp_apply, toralAction_linear]
    ext j
    rw [PowerSeries.coeff_rescale, toralLinear, toralLinear, toralArc_ι, toralArc_ι,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have hj := sub_eq_zero.mp (show ζ ^ j • Local.lieAction k P w (z j) - z j = 0 from hz j)
    have hx := DFunLike.congr_fun hj (1 ⊗ₜ[ℤ] (w • x))
    rwa [LinearMap.smul_apply, Local.lieAction_apply, inv_smul_smul, smul_eq_mul] at hx
  simpa only [AlgHom.comp_apply, hr] using DFunLike.congr_fun he p

/-- Descent of nonemptiness needs only the Cartan coefficients and the
invariance of the basic generators under the rotation. -/
theorem rootStratum_nonempty_of_extension [Infinite k] [Finite ι]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Finite P.weylGroup] (φ : k →+* K)
    (F : ToralGenerators k P) {G : ToralGenerators K P} (hζ : IsPrimitiveRoot ζ (orderOf w))
    (hne : (rootStratum G w (φ ζ) m).Nonempty) : (rootStratum F w ζ m).Nonempty := by
  obtain ⟨_, y, hy, -⟩ := hne
  obtain ⟨z, hz⟩ := descendCartan φ hy
  let a := fun i => PowerSeries.mk fun j => PowerSeries.coeff (orderOf w * j)
    (toralArc z (F.equiv (MvPolynomial.X i)).val)
  refine ⟨a, z, hz, ?_⟩
  have he : ((PowerSeries.expand (orderOf w) (orderOf_pos w).ne').comp
      (invariantArc F a)).comp F.equiv.toAlgHom =
      ((toralArc z).comp (toralInvariants k P).val).comp F.equiv.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, invariantArc_equiv_X, Subalgebra.coe_val]
    ext j
    by_cases hj : orderOf w ∣ j
    · obtain ⟨r, rfl⟩ := hj
      simp only [PowerSeries.coeff_expand_mul, a, PowerSeries.coeff_mk]
    · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hj]
      have hr := rotateToral hz.1 (F.equiv (MvPolynomial.X i)).val
      rw [(F.equiv (MvPolynomial.X i)).property w] at hr
      have hc := congrArg (PowerSeries.coeff j) hr
      rw [PowerSeries.coeff_rescale] at hc
      by_contra hn
      exact hj (hζ.dvd_of_pow_eq_one j (mul_right_cancel₀ (Ne.symm hn) (hc.trans (one_mul _).symm)))
  intro p
  simpa using DFunLike.congr_fun he (F.equiv.symm p)

end Descent

/-- An arc has split defect `δ` exactly when it lies in a geometric stratum
with a nonempty ground-field label of defect `δ`. -/
theorem defectLabels_iff : DefectLabelsStatement := by
  intro k K _ _ _ _ φ ι X Y _ _ _ _ _ _ _ P _ _ b hb ξ hξ F a δ
  have hbK : GoodCharacteristic K b := by
    let := φ.toAlgebra
    unfold GoodCharacteristic at hb ⊢
    rwa [← Algebra.ringChar_eq k K]
  have hξK : IsPrimitiveRoot (φ ξ) (Nat.card P.weylGroup) := hξ.map_of_injective φ.injective
  have hmap (w : P.weylGroup) : φ (rootRotation P ξ w) = rootRotation P (φ ξ) w :=
    map_pow φ ξ _
  have hW := (weylOrderUnit K ι X Y P b hbK).2.ne_zero
  obtain ⟨σ, -, hrot, -⟩ := Local.tameGenerator K _ hW (φ ξ) hξK
  have hσ : Local.ActsBy K σ (Nat.card P.weylGroup) (φ ξ) := by
    simpa only [Nat.div_self Nat.card_pos, pow_one] using hrot _ (dvd_refl _)
  -- Use one inertia element for all the Kummer covers.
  have hE (w : P.weylGroup) : Nonempty (KummerSeries K (orderOf w) σ (rootRotation P (φ ξ) w)) :=
    kummerSeries K _ (ne_zero_of_dvd_ne_zero hW (Nat.cast_dvd_cast (orderOf_dvd_natCard w))) σ _
      (hξK.pow Nat.card_pos (Nat.div_mul_cancel (orderOf_dvd_natCard w)).symm)
      (hrot _ (orderOf_dvd_natCard w))
  -- On a lift with this monodromy, the two formulas differ by the ramification index.
  have hnum (G : ToralGenerators K P) (w : P.weylGroup) (m : ι → ℕ)
      (ha : a ∈ rootStratum G w (rootRotation P (φ ξ) w) m)
      (x : toralAlgebra K X →ₐ[K] Local.GeometricClosure K)
      (hx : Local.IsCameralLift (invariantArc G a) x)
      (h : Local.HasFreeOrbit (LaurentSeries K) (toralAction K P) x)
      (hw : Local.cameralMonodromy P x h σ = w) :
      2 * δ + Local.cameralConductor P x h = Local.discriminantOrder (invariantArc G a) ↔
        ∑ i, m i = orderOf w * (2 * δ + conductor (Local.lieAction k P w)) := by
    obtain ⟨hreg, hD⟩ := stratumDiscriminant K ι X Y P G w _ m a ha
    obtain ⟨_, -, -, -, -, hgen⟩ :=
      (Local.cameralMonodromyOfRegularArc K ι X Y P b hbK _ hreg).2 x hx
    rw [((hgen _ hξK).2 σ hσ).2, hw, (cartanExtension k K φ ι X Y P w).1,
      (cartanAction K ι X Y P _ (Module.finBasis ℤ X) w).1, ← hD,
      Nat.mul_right_inj (orderOf_pos w).ne']
    exact eq_comm
  constructor
  · rintro ⟨G, hFG, hreg, x, hx, h, hδ⟩
    let w := Local.cameralMonodromy P x h σ
    obtain ⟨E⟩ := hE w
    obtain ⟨y, -, he, m, hy⟩ :=
      cameralSeries K ι X Y P b hbK (φ ξ) σ hξK hσ _ hreg x hx h E
    have ha : a ∈ rootStratum G w (rootRotation P (φ ξ) w) m := by
      refine ⟨y, hy, fun p => E.injective ?_⟩
      rw [E.base, ← he, hx]
    have hζ : IsPrimitiveRoot (rootRotation P ξ w) (orderOf w) :=
      hξ.pow Nat.card_pos (Nat.div_mul_cancel (orderOf_dvd_natCard w)).symm
    have ha' : a ∈ rootStratum G w (φ (rootRotation P ξ w)) m := by rwa [hmap]
    have hne := rootStratum_nonempty_of_extension φ F (G := G) (m := m) hζ ⟨a, ha'⟩
    exact ⟨G, hFG, (w, m), ⟨hne, (hnum G w m ha x hx h rfl).mp hδ⟩, ha'⟩
  · rintro ⟨G, hFG, ⟨w, m⟩, ⟨-, hsum⟩, ha⟩
    change a ∈ rootStratum G w (φ (rootRotation P ξ w)) m at ha
    rw [hmap] at ha
    have hreg := (stratumDiscriminant K ι X Y P G w _ m a ha).1
    obtain ⟨E⟩ := hE w
    obtain ⟨y, hy, he⟩ := ha
    let e : PowerSeries K →ₐ[K] Local.GeometricClosure K :=
      { E.embed with commutes' := E.constants }
    let x := e.comp (toralArc y)
    have hx : Local.IsCameralLift (invariantArc G a) x := by
      intro p
      change E.embed (toralArc y p.val) = _
      rw [← he, E.base]
    obtain ⟨h, -⟩ := (Local.cameralMonodromyOfRegularArc K ι X Y P b hbK _ hreg).2 x hx
    have hw : Local.cameralMonodromy P x h σ = w := by
      symm
      apply (h σ).choose_spec.2
      intro p
      change σ (E.embed (toralArc y p)) = E.embed (toralArc y (toralAction K P w p))
      rw [E.rotate, ← rotateToral hy.1]
      apply congrArg E.embed
      ext j
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_rescale]
    exact ⟨G, hFG, hreg, x, hx, h, (hnum G w m ⟨y, hy, he⟩ x hx h hw).mpr hsum⟩

end Langlands.Ngo.DeltaCodimension
