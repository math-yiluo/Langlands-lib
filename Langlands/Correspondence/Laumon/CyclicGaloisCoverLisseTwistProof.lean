import Langlands.Correspondence.Laumon.CyclicCoverCharacterRealization
import Langlands.Correspondence.Laumon.FrobeniusPolynomialEuler
import Langlands.Correspondence.Laumon.LisseTensorPowerDescent
import WeilConjectures.Mathlib.NumberTheory.Padics.Complex
import WeilConjectures.ZetaFunction.TraceFormula
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ProEtale Polynomial

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Henniart.Laumon

private lemma exists_coprime_pow {Q : Type*} [Group Q] [Finite Q] [IsCyclic Q] (α : Q ≃* Q) :
    ∃ t : ℕ, t.Coprime (Nat.card Q) ∧ ∀ g, α g = g ^ t := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Q)
  have hp (x : Q) : x ∈ Submonoid.powers g := mem_powers_iff_mem_zpowers.mpr (hg x)
  obtain ⟨t, ht⟩ := hp (α g)
  have hgcard := orderOf_eq_card_of_forall_mem_powers hp
  have hdiv := α.orderOf_eq g
  rw [← ht, orderOf_pow, hgcard] at hdiv
  have hmul := Nat.div_mul_cancel (Nat.gcd_dvd_left (Nat.card Q) t)
  rw [hdiv] at hmul
  refine ⟨t, (Nat.coprime_comm.mp ?_), fun x ↦ ?_⟩
  · exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (hmul.trans (Nat.mul_one _).symm)
  · obtain ⟨j, rfl⟩ := hp x
    rw [map_pow, ← ht, ← pow_mul, ← pow_mul, Nat.mul_comm]

/-- Extend the cyclotomic power map to the whole coefficient field by prescribing the
image of one primitive root under an abstract complex embedding. -/
private lemma exists_cyclotomic_power_map (ℓ : ℕ) [Fact ℓ.Prime] {n t : ℕ} (hn : 0 < n)
    (ht : t.Coprime n) : ∃ σ : PadicAlgCl ℓ →+* PadicAlgCl ℓ,
      ∀ a : PadicAlgCl ℓ, a ^ n = 1 → σ a = a ^ t := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl ℓ) n
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringEquiv_complex ℓ
  have hp : IsPrimitiveRoot (ι (ζ ^ t)) n := (hζ.pow_of_coprime t ht).map_of_injective ι.injective
  have hz : aeval (ι (ζ ^ t)) (minpoly ℚ ζ) = 0 := by
    rw [← hζ.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hn),
      aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact hp.isRoot_cyclotomic hn
  obtain ⟨κ, hκ⟩ := PadicAlgCl.exists_ringEquiv_complex_apply_eq ℓ (hζ.isIntegral hn).tower_top hz
  refine ⟨(κ.trans ι.symm).toRingHom, fun a ha ↦ ?_⟩
  obtain ⟨j, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one ha
  have hζ' : (κ.trans ι.symm).toRingHom ζ = ζ ^ t := by
    change ι.symm (κ ζ) = _
    rw [hκ, RingEquiv.symm_apply_apply]
  rw [map_pow, hζ', ← pow_mul, ← pow_mul, Nat.mul_comm]

section Weil

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {Y : Scheme.{u}} [Y.Over (Spec (.of k))]

local notation "E" => PadicAlgCl ℓ

private lemma finrank_stalk_tensorPow (F : WeilSheaf k ℓ Y) (hF : F.IsLisse) (x : Y.finitePoints) :
    ∀ n : ℕ, Module.finrank E ((F.tensorPow hF n).stalk x).carrier =
      (Module.finrank E (F.stalk x).carrier) ^ n := by
  intro n
  induction n with
  | zero => rw [pow_zero]; exact WeilSheaf.finrank_stalkAt_adicConstant k ℓ _ _ _
  | succ n ih =>
    refine (WeilSheaf.stalkTensorObjEquiv F (F.tensorPow hF n) hF x).toLinearEquiv.finrank_eq.trans ?_
    change Module.finrank E (TensorProduct E (F.stalk x).carrier ((F.tensorPow hF n).stalk x).carrier) = _
    rw [Module.finrank_tensorProduct, ih, pow_succ']

private lemma charpoly_of_eigenvalue_of_finrank_one (M : FrobeniusModule.{u + 1, 0} E)
    (hM : Module.finrank E M.carrier = 1) {a : E} (ha : M.frobeniusEnd.HasEigenvalue a) :
    M.frobeniusEnd.charpoly = Polynomial.X - C a := by
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_X_sub_C a) M.frobeniusEnd.charpoly_monic
  · exact dvd_iff_isRoot.mpr ((M.frobeniusEnd.hasEigenvalue_iff_isRoot_charpoly a).mp ha)
  · rw [LinearMap.charpoly_natDegree, hM, natDegree_X_sub_C]

/-- An isomorphism of the `n`th tensor power with the unit forces each stalk Frobenius
to be multiplication by an `n`th root. The `t`th tensor power raises it to `t`. -/
private lemma localPolynomial_tensorPow (F : WeilSheaf k ℓ Y) (hF : F.IsLisse) {n : ℕ}
    (hn : n ≠ 0) (e : F.tensorPow hF n ≅ WeilSheaf.adicConstant k ℓ Y)
    (t : ℕ) (σ : E →+* E) (hσ : ∀ a, a ^ n = 1 → σ a = a ^ t) (x : Y.finitePoints) :
    (F.stalk x).localPolynomial.map σ = ((F.tensorPow hF t).stalk x).localPolynomial := by
  obtain ⟨eₓ⟩ := WeilSheaf.nonempty_equiv_stalk_of_iso e x
  have hdim : Module.finrank E (F.stalk x).carrier = 1 := by
    apply (pow_eq_one_iff_left hn).mp
    rw [← finrank_stalk_tensorPow F hF x n, eₓ.toLinearEquiv.finrank_eq]
    exact WeilSheaf.finrank_stalkAt_adicConstant k ℓ _ _ _
  have : Nontrivial (F.stalk x).carrier := Module.finrank_pos_iff.mp (by omega :
    0 < Module.finrank E (F.stalk x).carrier)
  obtain ⟨a, ha⟩ := (F.stalk x).frobeniusEnd.exists_eigenvalue
  have han : a ^ n = 1 := (WeilSheaf.hasEigenvalue_stalkAt_adicConstant_iff _ _ _).mp
    (eₓ.hasEigenvalue (WeilSheaf.hasEigenvalue_stalk_tensorPow hF ha n))
  have ht := WeilSheaf.hasEigenvalue_stalk_tensorPow hF ha t
  have hdim' : Module.finrank E ((F.tensorPow hF t).stalk x).carrier = 1 := by
    rw [finrank_stalk_tensorPow, hdim, one_pow]
  have hpoly : (F.stalk x).frobeniusEnd.charpoly.map σ =
      ((F.tensorPow hF t).stalk x).frobeniusEnd.charpoly := by
    rw [charpoly_of_eigenvalue_of_finrank_one _ hdim ha,
      charpoly_of_eigenvalue_of_finrank_one _ hdim' ht, Polynomial.map_sub, map_X, map_C, hσ a han]
  rw [FrobeniusModule.localPolynomial, FrobeniusModule.localPolynomial,
    LinearMap.charpolyRev, LinearMap.charpolyRev, Polynomial.reverse, Polynomial.reverse,
    ← reflect_map, ← hpoly, Polynomial.natDegree_map]

end Weil

private lemma compactEuler_lisseTensorPower {k : Type u} [Field k] [Fintype k] {ℓ : ℕ}
    [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] (Z : Over (Spec (.of k))) [LocallyOfFiniteType Z.hom]
    [QuasiCompact Z.hom] [IsSeparated Z.hom] [CompactSpace Z.left] [QuasiSeparatedSpace Z.left]
    (L : LisseSheaf ℓ Z.left) {n t : ℕ} (hn : 0 < n) (ht : t.Coprime n)
    (e : lisseTensorPower L n ≅ LisseSheaf.unit ℓ) :
    compactEulerCharacteristic k ℓ Z (lisseComplex ℓ Z.left L) =
      compactEulerCharacteristic k ℓ Z (lisseComplex ℓ Z.left (lisseTensorPower L t)) := by
  let : Z.left.Over (Spec (.of k)) := ⟨Z.hom⟩
  have : IsSeparated (Z.left ↘ Spec (.of k)) := ‹IsSeparated Z.hom›
  have : LocallyOfFiniteType (Z.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType Z.hom›
  have : QuasiCompact (Z.left ↘ Spec (.of k)) := ‹QuasiCompact Z.hom›
  let F := lisseWeilSheaf (k := k) L
  let hF : F.IsLisse := WeilSheaf.isLisse_geometricFiberPullback _
  let en : F.tensorPow hF n ≅ WeilSheaf.adicConstant k ℓ Z.left :=
    (lisseWeilSheafTensorPowerIso L n).symm ≪≫ lisseWeilSheafIsoOfIso e ≪≫
      ObjectProperty.isoMk _ (ProEtaleWeilSheaf.geometricFiberPullbackUnitIso k ℓ Z.left)
  obtain ⟨σ, hσ⟩ := exists_cyclotomic_power_map ℓ hn ht
  exact (WeilComplex.compactEulerCharacteristic_congr (lisseWeilSheafComplexIso Z L)).trans
    ((frobeniusPolynomialEuler k ℓ Z.left F (F.tensorPow hF t) σ
      (localPolynomial_tensorPow F hF hn.ne' en t σ hσ)).trans
      (WeilComplex.compactEulerCharacteristic_congr (lisseWeilSheafComplexIso Z (lisseTensorPower L t) ≪≫
        WeilSheaf.toComplex.mapIso (lisseWeilSheafTensorPowerIso L t))).symm)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The generic characters of the two lisse lines differ by the cyclic power automorphism,
which conjugates all their local Frobenius polynomials and preserves their Euler characteristics. -/
theorem cyclicGaloisCoverLisseTwist : CyclicGaloisCoverLisseTwistStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _ U _ Q _ _ _ c _ x hx ψ hψ θ α
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := {}
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have : IsRegular (U : Scheme.{u}) := IsRegular.of_smooth (U.ι ≫ X.hom)
  have : IsIntegral (U : Scheme.{u}) := isIntegral_of_isOpenImmersion U.ι
  let K := X.left.functionField
  let Ω := SeparableClosure K
  let s := fieldGeometricPoint K Ω ≫ curveGenericPoint X.left U
  let y := coverGenericLift U c x hx
  let d := cyclicCoverDeckHom c y
  let a (g : Aut (Scheme.FiniteEtale.fiber s)) : PadicAlgCl ℓ := θ (d g)
  let M := universalLisseMonodromy ℓ U Ω
  have hd (γ) : d (genericPathHom U γ) = ψ γ := cyclicCoverDeckHom_genericPathHom U c x hx ψ hψ γ
  obtain ⟨L, e, ha⟩ := exists_lisse_coverCharacter c y ℓ θ
  obtain ⟨t, ht, hα⟩ := exists_coprime_pow α
  let L' := lisseTensorPower L t
  let e₀ := e.trans ULift.moduleEquiv
  have hpow (g) (j : ℕ) (v) : M.rep s (lisseTensorPower L j) g v = a g ^ j • v :=
    lisseTensorPower_rep_scalar s M L g (a g) (ha g) j v
  obtain ⟨b, hb⟩ := exists_basis_generic_scalar U ℓ L e (fun γ ↦ (θ (ψ γ) : PadicAlgCl ℓ))
    (fun γ v ↦ (ha (genericPathHom U γ) v).trans (by rw [← hd]))
  obtain ⟨b', hb'⟩ := exists_basis_generic_scalar U ℓ L'
    ((lisseTensorPowerStalkEquiv s L e₀ t).trans ULift.moduleEquiv.symm)
    (fun γ ↦ (θ (α (ψ γ)) : PadicAlgCl ℓ)) (fun γ v ↦ (hpow (genericPathHom U γ) t v).trans (by
      simp only [a, hd, hα, map_pow, Units.val_pow_eq_pow_val]))
  refine ⟨L, L', b, b', hb, hb', ?_⟩
  obtain ⟨eN⟩ := lisseTensorPower_iso_unit_of_scalar s M
    (universalLisseMonodromy_isEquivalenceAt ℓ U Ω s) L e₀ a ha (Nat.card Q) (fun g ↦ by
      change (θ (d g) : PadicAlgCl ℓ) ^ Nat.card Q = 1
      rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one])
  exact compactEuler_lisseTensorPower (openOver X U) L Nat.card_pos ht eN

end Langlands.Henniart.Laumon
