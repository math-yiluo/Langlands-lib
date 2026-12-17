import Langlands.Ngo.DeltaCodimension.GeometricJets
import Langlands.Ngo.DeltaCodimension.CartanExtensionProof
import Langlands.Ngo.DeltaCodimension.StratumJetsProof
import Langlands.AlgebraicGeometry.LinearCutProof
import Langlands.AlgebraicGeometry.JetImagePointsProof
import Langlands.Algebra.RootValuation.CartanRankProof
import Langlands.Algebra.RootValuation.TwistedBasisProof
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-! # Root valuation strata over two algebraically closed fields -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Ngo.DeltaCodimension

open Module RootValuation AffineJet

/-! ### Rational jets -/

section Jets

variable {k K J : Type*} [Field k] [Field K]

theorem truncate_lift {N : ℕ} (z : J × Fin N → k) : truncate N (lift z) = z := by
  funext ⟨j, i⟩
  simp [truncate, lift, i.isLt]

/-- A jet with coefficients in the smaller field gives the same scheme point
whether it is read over that field or over the extension. -/
theorem point_comp (φ : k →+* K) {N : ℕ} (z : J × Fin N → k) :
    point φ (φ ∘ z) = point (RingHom.id k) z := by
  have h : MvPolynomial.eval₂Hom φ (φ ∘ z) =
      φ.comp (MvPolynomial.eval₂Hom (RingHom.id k) z) := by
    ext <;> simp
  change (⟨RingHom.ker (MvPolynomial.eval₂Hom φ (φ ∘ z)), RingHom.ker_isPrime _⟩ :
      PrimeSpectrum (MvPolynomial (J × Fin N) k)) =
    ⟨RingHom.ker (MvPolynomial.eval₂Hom (RingHom.id k) z), RingHom.ker_isPrime _⟩
  ext f
  simp only [RingHom.mem_ker, h, RingHom.comp_apply, map_eq_zero_iff φ φ.injective]

/-- Over an algebraically closed field a nonempty locally closed set of jets
contains a rational jet. -/
theorem exists_point_of_nonempty [IsAlgClosed k] [Finite J] {N : ℕ} {Z : Set (space k J N)}
    (hZ : IsLocallyClosed Z) (hne : Z.Nonempty) :
    ∃ z : J × Fin N → k, point (RingHom.id k) z ∈ Z := by
  have : JacobsonSpace (space k J N) :=
    inferInstanceAs (JacobsonSpace (AlgebraicGeometry.Spec
      (CommRingCat.of (MvPolynomial (J × Fin N) k))))
  obtain ⟨p, hpZ, hp⟩ := nonempty_inter_closedPoints hne hZ
  let q : PrimeSpectrum (MvPolynomial (J × Fin N) k) := p
  have hmax : q.asIdeal.IsMaximal :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).mp (mem_closedPoints_iff.mp hp)
  obtain ⟨z, hz⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mp hmax
  refine ⟨z, ?_⟩
  convert hpZ using 1
  change (⟨RingHom.ker (MvPolynomial.eval₂Hom (RingHom.id k) z), RingHom.ker_isPrime _⟩ :
      PrimeSpectrum (MvPolynomial (J × Fin N) k)) = q
  ext f
  rw [hz]
  simp

end Jets

/-! ### The source locus of a twisted basis -/

section Source

universe u₁ u₂ u₃

variable {k : Type u₁} {V : Type u₂} {I : Type u₃} [Field k] [AddCommGroup V] [Module k V] [Fintype I]
  {w : V ≃ₗ[k] V} {ζ : k} {ℓ n : ℕ}

theorem sourceLocus_isLocallyClosed (E : TwistedBasis w ζ ℓ n) (N : ℕ)
    (α : I → V →ₗ[k] k) (m : I → ℕ) : IsLocallyClosed (E.sourceLocus N α m) :=
  (linearCutStatement.{u₁, u₁, 0, u₃, u₃} k (Fin n) (Σ i, Fin (m i)) I N (E.equations N α m)
    (fun i => E.jetForm N (α i) (m i))).2.2.1

/-- Once every order is below the level, a rational jet lies in the source
locus exactly when its expansion lies in the Cartan stratum. -/
theorem point_truncate_mem_sourceLocus_iff [FiniteDimensional k V] (E : TwistedBasis w ζ ℓ n)
    {N : ℕ} (α : I → V →ₗ[k] k) (m : I → ℕ) (hm : ∀ i, m i < ℓ * N)
    (x : Fin n → PowerSeries k) :
    point (RingHom.id k) (truncate N x) ∈ E.sourceLocus N α m ↔
      E.expand x ∈ cartanStratum α w ζ m := by
  have hR := (cartanRank k V I w ζ ℓ n E N).1 x
  have hlin := (linearCutStatement.{u₁, u₁, 0, u₃, u₃} k (Fin n) (Σ i, Fin (m i)) I N (E.equations N α m)
    (fun i => E.jetForm N (α i) (m i))).1 (truncate N x)
  change point (RingHom.id k) (truncate N x) ∈ linearCut _ _ ↔ _
  rw [hlin]
  simp only [cartanStratum, Set.mem_ofPred_eq, TwistedBasis.equations]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => E.expand_mem_weightSpace x j, fun i => ⟨fun j hj => ?_, ?_⟩⟩
    · rw [← hR _ _ (hj.trans (hm i))]
      exact h1 ⟨i, ⟨j, hj⟩⟩
    · rw [← hR _ _ (hm i)]
      exact h2 i
  · rintro ⟨-, h⟩
    refine ⟨fun ij => ?_, fun i => ?_⟩
    · rw [hR _ _ (ij.2.isLt.trans (hm ij.1))]
      exact (h ij.1).1 _ ij.2.isLt
    · rw [hR _ _ (hm i)]
      exact (h i).2

end Source

/-! ### Descent of twisted arcs to the quotient -/

section Descent

variable {k ι X Y : Type*} [Field k] [AddCommGroup X] [AddCommGroup Y]

theorem toralArc_linear (y : ℕ → Local.toralLie k X) (x : X) :
    toralArc y (toralLinear k x) = PowerSeries.mk fun j => y j (1 ⊗ₜ[ℤ] x) := by
  simp [toralArc, toralLinear]

/-- Rotation `u ↦ ζ u` of the parameter, as an algebra map. -/
def parameterRotation (ζ : k) : PowerSeries k →ₐ[k] PowerSeries k :=
  { PowerSeries.rescale ζ with
    commutes' := fun c => by
      change PowerSeries.rescale ζ (PowerSeries.C c) = PowerSeries.C c
      ext r
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
      split_ifs with h
      · subst h
        simp
      · exact mul_zero _ }

/-- A power series fixed by rotation by a primitive `ℓ`-th root of unity is a
series in `u ^ ℓ`. -/
theorem exists_expand_of_rescale {ℓ : ℕ} (hℓ : ℓ ≠ 0) {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ)
    (p : PowerSeries k) (hp : PowerSeries.rescale ζ p = p) :
    ∃ c, PowerSeries.expand ℓ hℓ c = p := by
  refine ⟨PowerSeries.mk (fun m => PowerSeries.coeff (ℓ * m) p), ?_⟩
  ext r
  by_cases hr : ℓ ∣ r
  · obtain ⟨m, rfl⟩ := hr
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_mk]
  · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hr]
    by_contra hc
    have he := congrArg (PowerSeries.coeff r) hp
    rw [PowerSeries.coeff_rescale] at he
    exact hr (hζ.dvd_of_pow_eq_one r (mul_right_cancel₀ (Ne.symm hc)
      (he.trans (one_mul _).symm)))

variable {P : RootDatum ι X Y}

/-- On a twisted arc, the Weyl translate of a function is evaluated by
rotating the parameter. -/
theorem toralArc_comp_toralAction {w : P.weylGroup} {ζ : k} {y : ℕ → Local.toralLie k X}
    (hy : y ∈ twistedArcs (Local.lieAction k P w) ζ) :
    (toralArc y).comp (toralAction k P w) = (parameterRotation ζ).comp (toralArc y) := by
  apply toralAlgHom_ext k
  intro x
  simp only [AlgHom.comp_apply, toralAction_linear, toralArc_linear]
  change PowerSeries.mk _ = PowerSeries.rescale ζ (PowerSeries.mk _)
  rw [PowerSeries.rescale_mk]
  congr 1
  funext j
  have h1 : Local.lieAction k P w⁻¹ (y j) = ζ ^ j • y j := by
    conv_lhs => rw [← mem_weightSpace_iff.mp (hy j)]
    rw [map_smul, ← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  have h2 := congrArg (fun v => v (1 ⊗ₜ[ℤ] x)) h1
  simp only [Local.lieAction_apply, inv_inv, LinearMap.smul_apply, smul_eq_mul] at h2
  exact h2

/-- A point of the twisted Cartan stratum gives an arc of the quotient in the
root valuation stratum. -/
theorem rootStratum_nonempty_of_mem [Module.Free ℤ X] [Module.Finite ℤ X] [Finite P.weylGroup] {F : ToralGenerators k P}
    {w : P.weylGroup} {ζ : k} {m : ι → ℕ} (hζ : IsPrimitiveRoot ζ (orderOf w))
    {y : ℕ → Local.toralLie k X}
    (hy : y ∈ cartanStratum (rootForm k P) (Local.lieAction k P w) ζ m) :
    (rootStratum F w ζ m).Nonempty := by
  have hinv (p : toralInvariants k P) :
      PowerSeries.rescale ζ (toralArc y p.val) = toralArc y p.val := by
    have h := congrArg (fun f => f p.val) (toralArc_comp_toralAction (P := P) (w := w) hy.1)
    simp only [AlgHom.comp_apply] at h
    rw [p.property w] at h
    exact h.symm
  have hd (i : Fin (finrank ℤ X)) :=
    exists_expand_of_rescale (orderOf_pos w).ne' hζ _ (hinv (F.equiv (MvPolynomial.X i)))
  choose a ha using hd
  refine ⟨a, y, hy, fun p => ?_⟩
  obtain ⟨q, rfl⟩ := F.equiv.surjective p
  have hc : (PowerSeries.expand (orderOf w) (orderOf_pos w).ne').comp (MvPolynomial.aeval a) =
      (toralArc y).comp ((toralInvariants k P).val.comp F.equiv.toAlgHom) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [ha]
  have := congrArg (fun f => f q) hc
  simpa [invariantArc] using this

end Descent

/-! ### Comparison of the Cartan strata -/

section Compare

variable {k K ι X Y : Type*} [Field k] [Field K] [AddCommGroup X] [AddCommGroup Y]

theorem lieAction_pow_orderOf (P : RootDatum ι X Y) [Finite P.weylGroup] (w : P.weylGroup) :
    Local.lieAction k P w ^ orderOf w = 1 := by
  rw [← map_pow, pow_orderOf_eq_one, map_one]

variable [Module.Free ℤ X] [Module.Finite ℤ X]

theorem finiteDimensional_toralLie : FiniteDimensional k (Local.toralLie k X) :=
  Module.Finite.of_basis (cartanBasis k (Module.finBasis ℤ X))

theorem finrank_toralLie : finrank k (Local.toralLie k X) = finrank ℤ X :=
  (finrank_eq_card_basis (cartanBasis k (Module.finBasis ℤ X))).trans (Fintype.card_fin _)

/-- Twisted bases over the two fields with the same membership test on jets
detect nonemptiness of the Cartan stratum simultaneously. -/
theorem cartanStratum_nonempty_iff [IsAlgClosed k] [Fintype ι] {P : RootDatum ι X Y}
    [Finite P.weylGroup] (φ : k →+* K) (w : P.weylGroup) (ζ : k) (m : ι → ℕ)
    (E : TwistedBasis (Local.lieAction k P w) ζ (orderOf w) (finrank ℤ X))
    (H : TwistedBasis (Local.lieAction K P w) (φ ζ) (orderOf w) (finrank ℤ X))
    (hEH : ∀ (N : ℕ) (z : Fin (finrank ℤ X) × Fin N → K),
      point φ z ∈ E.sourceLocus N (rootForm k P) m ↔
        point (RingHom.id K) z ∈ H.sourceLocus N (rootForm K P) m) :
    (cartanStratum (rootForm k P) (Local.lieAction k P w) ζ m).Nonempty ↔
      (cartanStratum (rootForm K P) (Local.lieAction K P w) (φ ζ) m).Nonempty := by
  have := finiteDimensional_toralLie (k := k) (X := X)
  have := finiteDimensional_toralLie (k := K) (X := X)
  obtain ⟨N, hm⟩ : ∃ N, ∀ i, m i < orderOf w * N := ⟨∑ j, m j + 1, fun i => by
    have h1 : m i ≤ ∑ j, m j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
    have h2 : 1 ≤ orderOf w := orderOf_pos w
    nlinarith⟩
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ : y ∈ Set.range E.expand := E.range_expand ▸ hy.1
    have h1 := (point_truncate_mem_sourceLocus_iff E (rootForm k P) m hm x).mpr hy
    rw [← point_comp φ] at h1
    have h2 := (hEH _ _).mp h1
    refine ⟨_, (point_truncate_mem_sourceLocus_iff H (rootForm K P) m hm
      (lift (φ ∘ truncate N x))).mp ?_⟩
    rwa [truncate_lift]
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ : y ∈ Set.range H.expand := H.range_expand ▸ hy.1
    have h1 := (point_truncate_mem_sourceLocus_iff H (rootForm K P) m hm x).mpr hy
    have h2 := (hEH _ _).mpr h1
    obtain ⟨z, hz⟩ := exists_point_of_nonempty (sourceLocus_isLocallyClosed E _ _ _) ⟨_, h2⟩
    refine ⟨_, (point_truncate_mem_sourceLocus_iff E (rootForm k P) m hm (lift z)).mp ?_⟩
    rwa [truncate_lift]

end Compare

/-! ### The comparison over two algebraically closed fields -/

universe v₁ v₂ v₃ v₄ v₅

/-- The comparison of root valuation strata over two algebraically closed
fields, from the extension of Cartan data and the jet description of a
nonempty stratum over each field. -/
theorem geometricJets_of_inputs (hC : CartanExtensionStatement.{v₁, v₂, v₃, v₄, v₅})
    (hSk : StratumJetsStatement.{v₁, v₃, v₄, v₅})
    (hSK : StratumJetsStatement.{v₂, v₃, v₄, v₅}) :
    GeometricJetsStatement.{v₁, v₂, v₃, v₄, v₅} := by
  intro k K _ _ _ _ φ ι X Y _ _ _ _ _ _ _ P _ _ b hgood F G hFG w ζ m hζ
  have hζK : IsPrimitiveRoot (φ ζ) (orderOf w) := hζ.map_of_injective φ.injective
  have hgoodK : GoodCharacteristic K b := by
    have h : ringChar k = ringChar K := by
      rw [ringChar.eq_iff, φ.charP_iff_charP]
      exact ringChar.charP K
    unfold GoodCharacteristic at hgood ⊢
    rwa [← h]
  obtain ⟨hcond, hext⟩ := hC k K φ ι X Y P w
  have := finiteDimensional_toralLie (k := k) (X := X)
  obtain ⟨E₀⟩ := TwistedBasis.nonempty (w := Local.lieAction k P w) (orderOf_pos w) hζ
    (lieAction_pow_orderOf P w) (finrank_toralLie (k := k) (X := X))
  obtain ⟨H₀, -, hloc₀, -⟩ := hext ζ E₀
  have hcart := cartanStratum_nonempty_iff φ w ζ m E₀ H₀ (fun N z => hloc₀ N m z)
  have hne : (rootStratum F w ζ m).Nonempty ↔ (rootStratum G w (φ ζ) m).Nonempty := by
    constructor
    · rintro ⟨-, y, hy, -⟩
      obtain ⟨y', hy'⟩ := hcart.mp ⟨y, hy⟩
      exact rootStratum_nonempty_of_mem hζK hy'
    · rintro ⟨-, y, hy, -⟩
      obtain ⟨y', hy'⟩ := hcart.mpr ⟨y, hy⟩
      exact rootStratum_nonempty_of_mem hζ hy'
  refine ⟨hne, fun hF N hN a => ?_⟩
  have hG := hne.mp hF
  obtain ⟨a₀, ha₀⟩ := hF
  have hidx : stratumIndex k P w m = stratumIndex K P w m := by
    unfold stratumIndex
    rw [hcond]
  obtain ⟨-, -, -, hmem, -, hpres⟩ := hSk k ι X Y P b hgood F w ζ m hζ ⟨a₀, ha₀⟩ N hN
  obtain ⟨-, -, -, hmemK, -, hpresK⟩ :=
    hSK K ι X Y P b hgoodK G w (φ ζ) m hζK hG N (by rw [← hidx]; exact hN)
  obtain ⟨B, E, g, hEg, -⟩ := (hmem a₀).mp ha₀
  obtain ⟨H, -, hloc, htw⟩ := hext ζ E
  have hH := htw B F G hFG g hEg
  rw [hmemK a, hpresK B H _ hH, hpres B E g hEg,
    (jetImagePoints K (Fin (finrank ℤ X)) N
      (fun i => MvPolynomial.map (PowerSeries.map φ) (g i)) K (RingHom.id K)).2 _
      (sourceLocus_isLocallyClosed H N _ m) (truncate N a),
    (jetImagePoints k (Fin (finrank ℤ X)) N g K φ).2 _
      (sourceLocus_isLocallyClosed E N _ m) (truncate N a)]
  have hid : PowerSeries.map (RingHom.id K) = RingHom.id (PowerSeries K) :=
    RingHom.ext fun f => congrFun PowerSeries.map_id f
  simp only [hid, MvPolynomial.map_id]
  constructor
  · rintro ⟨z, hz, hz'⟩
    exact ⟨z, (hloc N m z).mpr hz, hz'⟩
  · rintro ⟨z, hz, hz'⟩
    exact ⟨z, (hloc N m z).mp hz, hz'⟩

/-- The comparison of root valuation strata over two algebraically closed
fields, from the jet description of a nonempty stratum over each field. -/
theorem geometricJets_of_stratumJets (hSk : StratumJetsStatement.{v₁, v₃, v₄, v₅})
    (hSK : StratumJetsStatement.{v₂, v₃, v₄, v₅}) :
    GeometricJetsStatement.{v₁, v₂, v₃, v₄, v₅} :=
  geometricJets_of_inputs cartanExtension.{v₁, v₂, v₃, v₄, v₅} hSk hSK

/-- Root valuation strata over two algebraically closed fields: nonemptiness
and the jet description agree along any field embedding. -/
theorem geometricJets : GeometricJetsStatement.{v₁, v₂, v₃, v₄, v₅} :=
  geometricJets_of_stratumJets stratumJets.{v₁, v₃, v₄, v₅} stratumJets.{v₂, v₃, v₄, v₅}

end Langlands.Ngo.DeltaCodimension
