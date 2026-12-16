import Langlands.Endoscopy.Real.RealEllipticDualStatement

/-! # Normalization of the cohomological pairing for the real twisted elliptic torus -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Weil.Archimedean RealWeil
open EllipticCohomology (Frequency frequency comparison representative geometric wave)
open EllipticWeil (angular normalClass)

namespace EllipticPairing

abbrev Pairing (m : ℕ) := EllipticWeil.H1 m →* (EllipticCohomology.H1 m →ₜ* ℂˣ)

variable {m : ℕ}

/-- The fixed sign comparison, the norm formula for the Langlands comparison, and
naturality for the projection onto the fixed circles of the target torus. -/
def Normalized (P : Pairing m) : Prop :=
  (∀ s z u, P (normalClass m (s, 1)) (comparison m (z, u)) = signLabel m s z) ∧
  (∀ n (w : Half m → ComplexWeil),
    P (normalClass m (1, n)) (geometric m (ellipticNorm w)) =
      ∏ i, angular n (ofComplex (w (some i))) (some i)) ∧
  ∀ s n z u, P (normalClass m (1, n)) (comparison m (z, u)) =
    P (normalClass m (s, n)) (comparison m (1, u))

/-- On the compact side use all continuous complex characters. On the discrete side
use unitary characters, since integer weights can have nonunitary complex characters. -/
def Perfect (P : Pairing m) : Prop :=
  Function.Bijective P ∧ (∀ y x, ‖(P y x : ℂ)‖ = 1) ∧
    ∀ L : EllipticWeil.H1 m →* Circle, ∃! x, ∀ y, P y x = Circle.toUnits (L y)

private theorem norm_product (n : Multiplicative (Fin m → ℤ)) (w : Half m → ComplexWeil) :
    (∏ i, angular n (ofComplex (w (some i))) (some i)) =
      ∏ i, Circle.toUnits (ellipticNorm w (some i)) ^ n.toAdd i := by
  apply Finset.prod_congr rfl
  intro i _
  rw [EllipticWeil.angular_complex]
  have he : Circle.toUnits (ellipticNorm w (some i)) = w (some i) / star (w (some i)) :=
    Units.ext rfl
  rw [he]

variable {P : Pairing m}

theorem Normalized.fixed (h : Normalized P) (n : Multiplicative (Fin m → ℤ))
    (z : PairSigns m) (u : Fin m → Circle) :
    P (normalClass m (1, n)) (comparison m (z, u)) = ∏ i, Circle.toUnits (u i) ^ n.toAdd i := by
  obtain ⟨w, hw⟩ := ellipticNorm_surjective m (EllipticCohomology.pad m u)
  have he := h.2.1 n w
  rw [EllipticCohomology.geometric_apply, norm_product, hw] at he
  rw [h.2.2 1 n z u]
  exact he

/-- The three comparisons force the full coordinate formula. -/
theorem normalized_iff : Normalized P ↔ ∀ d x, P (normalClass m d) (comparison m x) = wave d x := by
  constructor
  · intro h
    rintro ⟨s,n⟩ ⟨z,u⟩
    have he : (s,n) = ((s,1) : Frequency m) * (1,n) := Prod.ext (mul_one _).symm (one_mul _).symm
    rw [he, map_mul, map_mul, ContinuousMonoidHom.mul_apply, h.1, h.fixed, ← he]
    rfl
  · intro h
    refine ⟨fun s z u => ?_, fun n w => ?_, fun s n z u => ?_⟩
    · rw [h]
      change signLabel m s z * (∏ i, Circle.toUnits (u i) ^ (0 : Fin m → ℤ) i) = _
      simp
    · rw [EllipticCohomology.geometric_apply, h, norm_product]
      change signLabel m 1 1 * (∏ i, Circle.toUnits (ellipticNorm w (some i)) ^ n.toAdd i) = _
      rw [map_one, one_mul]
    · rw [h, h]
      change signLabel m 1 z * (∏ i, Circle.toUnits (u i) ^ n.toAdd i) =
        signLabel m s 1 * (∏ i, Circle.toUnits (u i) ^ n.toAdd i)
      rw [map_one, MonoidHom.one_apply, map_one]

theorem Normalized.fourier (h : Normalized P) (hg : RealEllipticCohomologyStatement)
    (d : Frequency m) : P (normalClass m d) = EllipticCohomology.fourier hg m d := by
  ext p : 1
  obtain ⟨x, rfl⟩ := (hg m).2 p
  rw [normalized_iff.mp h, EllipticCohomology.fourier_comparison]

/-- Invert the cocycle of the parameter, invert the geometric sign and take the reciprocal
of the pairing. This is the combination in the opposite-component character identity. -/
def opposite (P : Pairing m) (s z : PairSigns m) (b : Half m → ℕ) (t : CompactElliptic m) : ℂˣ :=
  (P (normalClass m (frequency s b)⁻¹) (EllipticCohomology.classOf m (representative m (z⁻¹,t))))⁻¹

theorem Normalized.opposite_eq (h : Normalized P) (s z : PairSigns m)
    (b : Half m → ℕ) (hb : b none = 0) (t : CompactElliptic m) :
    opposite P s z b t = signLabel m z s * ellipticCharacter b t := by
  have hz : z⁻¹ = z := ellipticSigns_injective m (by rw [map_inv, ellipticSigns_inv])
  unfold opposite
  rw [hz, map_inv, map_inv,
    (show ∀ (f : EllipticCohomology.H1 m →ₜ* ℂˣ) x, f⁻¹ x = (f x)⁻¹ from fun _ _ => rfl), inv_inv,
    EllipticCohomology.class_representative, normalized_iff.mp h, signLabel_comm z s]
  change signLabel m s z * (∏ i, Circle.toUnits (t (some i)) ^ (b (some i) : ℤ)) =
    signLabel m s z * ∏ i : Option (Fin m), Circle.toUnits (t i) ^ b i
  rw [Fintype.prod_option, hb, pow_zero, one_mul]
  simp only [zpow_natCast]

end EllipticPairing

open EllipticPairing

/-- Normalized duality for the elliptic complex with outer involution. -/
def RealEllipticPairingStatement : Prop :=
  ∀ m : ℕ, (∃! P : Pairing m, Normalized P) ∧ ∀ P : Pairing m, Normalized P → Perfect P

variable {m : ℕ} {C : Type*} [Group C] {q : C →* ℤˣ} {p : C →* PairSigns m}
  {z : PairSigns m} {k : Fin m → ℕ}

/-- The opposite-component identity expressed entirely on cohomology classes. -/
def MatchesPairing (P : Pairing m) (p : C →* PairSigns m) (q : C →* ℤˣ)
    (z : PairSigns m) (k : Fin m → ℕ) (E : ComponentExtension q (kernelLabel p q z) ≃
      EllipticExtension (stableWeight k - torusRho m)) : Prop :=
  ∀ ρ s (t : CompactElliptic m), ρ.val s * (E ρ).val ⟨t, (q s)⁻¹⟩ =
    opposite P (p s) z (stableWeight k - torusRho m) t

variable {P : Pairing m}
  {E : ComponentExtension q (kernelLabel p q z) ≃ EllipticExtension (stableWeight k - torusRho m)}

theorem matchesPairing_iff (h : Normalized P) :
    MatchesPairing P p q z k E ↔ MatchesLabel p q z k E := by
  unfold MatchesPairing MatchesLabel
  simp only [h.opposite_eq _ _ _ (show (stableWeight k - torusRho m) none = 0 from rfl)]

theorem MatchesPairing.restored (h : MatchesPairing P p q z k E) (hn : Normalized P)
    (ha : StrictAnti k) (hp : ∀ i, 0 < k i) (ρ : ComponentExtension q (kernelLabel p q z))
    (s : C) (t : CompactElliptic m) :
    ρ.val s * (restoreElliptic k (E ρ)).val ⟨t, (q s)⁻¹⟩ =
      opposite P (p s) z (stableWeight k) t := by
  rw [hn.opposite_eq _ _ _ rfl]
  exact ((matchesPairing_iff hn).mp h).restored ha hp ρ s t

variable {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ} {f : EllipticLift m χ}
  {hf : IsEllipticLift f} {he : EllipticEquivariant f} {g : dual m}

/-- For a full centralizer comparison, the same normalized pairing works for every sign label. -/
theorem RealEllipticPairingStatement.of_centralizer (h : RealEllipticPairingStatement)
    (hl : RealEllipticLabelStatement.{0}) (hc : HasTorusCentralizer φ hf he g) (k : Fin m → ℕ) :
    ∃ (P : Pairing m) (p : fullParameterCentralizer φ.toFull →* PairSigns m),
      Normalized P ∧ EllipticPairing.Perfect P ∧
      (∀ s, g.val * s.val = assemble m 1
        (hf.signExtension he (p s, parameterComponent φ.toFull s)) * g.val) ∧
      Function.Bijective (kernelLabel p (parameterComponent φ.toFull)) ∧
      ∀ z, ∃! E : ComponentExtension (parameterComponent φ.toFull)
          (kernelLabel p (parameterComponent φ.toFull) z) ≃
          EllipticExtension (stableWeight k - torusRho m),
        MatchesPairing P p (parameterComponent φ.toFull) z k E := by
  obtain ⟨P, hn, _⟩ := (h m).1
  obtain ⟨p, hp, hb, hE⟩ := hl.of_centralizer hc k
  refine ⟨P, p, hn, (h m).2 P hn, hp, hb, fun z => ?_⟩
  simpa only [matchesPairing_iff hn] using hE z

end Langlands.Endoscopy.Real
