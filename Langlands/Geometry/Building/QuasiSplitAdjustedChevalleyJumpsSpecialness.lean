import Langlands.Geometry.Building.IntegerValuationExtendedAffineRoots
import Langlands.Geometry.Building.ValuationAffineRootSystems
import Langlands.BruhatTits.SpecialCompact.LeviSpecialPoint
import Langlands.GroupScheme.Rational.ArthurRelativeCombinatorics
import Langlands.GroupScheme.Rational.RootRayFromFactorPairs

/-! # Special points from vanishing extended affine roots -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.RelativeRootSystem
open scoped CategoryTheory.MonObj

namespace Langlands.Geometry.Building.IntegerValuationBuildingData

variable {k : Type u} [Field k]
    {v : Valuation k (WithZero (Multiplicative ℤ))}
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (B : IntegerValuationBuildingData v G)

/-- In the direction `a`, an extended affine root vanishes at `x`. -/
def HasVanishingExtendedRoot (x : B.Apartment) (a : relativeRoots B.i) : Prop :=
  ∃ ψ ∈ B.apartment.extendedAffineRoots, ψ.linear = rootForm B.i a ∧ ψ x = 0

private theorem hasVanishingExtendedRoot_iff_exists (x : B.Apartment) (a : relativeRoots B.i) :
    B.HasVanishingExtendedRoot x a ↔
      ∃ u ∈ B.rootGroup a, u ≠ 1 ∧ x.val a u = 0 := by
  have hinj := Langlands.BruhatTits.SpecialCompact.rootForm_injective_of_split
    B.isMaximalSplitTorus.isSplitSubtorus.1 B.i
  constructor
  · rintro ⟨ψ, hψ, hlin, hzero⟩
    rw [← B.reflectionAffineRoots_eq] at hψ
    obtain ⟨b, u, hu, hu1, rfl⟩ := hψ
    have hba := hinj ((B.reflectionFunctional_linear b u).symm.trans hlin)
    subst b
    refine ⟨u, hu, hu1, ?_⟩
    rw [← B.coe_reflectionFunctional_apply hu hu1 x, hzero, WithTop.coe_zero]
  · rintro ⟨u, hu, hu1, hz⟩
    refine ⟨B.reflectionFunctional a u, ?_, rfl, ?_⟩
    · rw [← B.reflectionAffineRoots_eq]
      exact ⟨a, u, hu, hu1, rfl⟩
    · exact WithTop.coe_injective ((B.coe_reflectionFunctional_apply hu hu1 x).trans
        (hz.trans WithTop.coe_zero.symm))

/-- Normalizer elements fixing `x` transport the vanishing extended roots at `x`. -/
theorem HasVanishingExtendedRoot.weylAction {x : B.Apartment} {a : relativeRoots B.i}
    (h : B.HasVanishingExtendedRoot x a) (n : normalizerPoints B.i) (hn : n • x = x) :
    B.HasVanishingExtendedRoot x
      ⟨weylAction B.i n a, weylAction_mapsTo_relativeRoots B.i n a.property⟩ := by
  obtain ⟨ψ, hψ, hlin, hzero⟩ := h
  have hInv : n⁻¹ • x = x := inv_smul_eq_iff.mpr hn.symm
  exact ⟨_, B.apartment.conjugateAffineFunctional_mem_extendedAffineRoots n hψ,
    B.apartment.conjugateAffineFunctional_linear_eq_rootForm n hlin, by simpa [hInv] using hzero⟩

/-- If `2a` has a vanishing extended root, so does `a`. This is the doubling axiom for
root group depths applied to a nonidentity element of the doubled root group. -/
theorem hasVanishingExtendedRoot_of_double {x : B.Apartment} {a : relativeRoots B.i}
    {h2a : 2 • a.val ∈ relativeRoots B.i}
    (h : B.HasVanishingExtendedRoot x ⟨2 • a.val, h2a⟩) :
    B.HasVanishingExtendedRoot x a := by
  obtain ⟨u, hu, hu1, hz⟩ := (B.hasVanishingExtendedRoot_iff_exists _ _).mp h
  have hu' : u ∈ B.rootGroup a :=
    RelativeRoot.double_subgroup_le B.i a (Over.mk (𝟙 _)) hu
  have hfinite := B.val_apply_ne_top hu' hu1 x
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hfinite
  rw [x.isValuation.double a a.property h2a u hu, ← hr, two_nsmul,
    ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe] at hz
  have hr0 : r = 0 := by linarith
  exact (B.hasVanishingExtendedRoot_iff_exists _ _).mpr
    ⟨u, hu', hu1, by rw [← hr, hr0, WithTop.coe_zero]⟩

private theorem hasVanishingExtendedRoot_neg {x : B.Apartment} {a : relativeRoots B.i}
    {hna : -a.val ∈ relativeRoots B.i} (h : B.HasVanishingExtendedRoot x a) :
    B.HasVanishingExtendedRoot x ⟨-a.val, hna⟩ := by
  obtain ⟨u, hu, hu1, hz⟩ := (B.hasVanishingExtendedRoot_iff_exists x a).mp h
  obtain ⟨p, hp⟩ := B.hasOppositeFactorPairs a a.property u hu hu1
  have hfix := B.hasRootReflections a u hu hu1 p hp x hz
  have ha := hp.coroot_spec B.i B.isMaximalSplitTorus.isSplitSubtorus.1 a.property.1 hu hu1
  have heq : weylAction B.i (B.reflectionElement hp) a.val = -a.val := by
    have he := ha.2 a.val
    change weylAction B.i (B.reflectionElement hp) a.val =
      a.val - (latticePairing B.S a.val
        (hp.coroot B.i B.isMaximalSplitTorus.isSplitSubtorus.1 a.property.1 hu hu1)) • a.val at he
    rw [he, ha.1, two_smul]
    abel
  have ha' : (⟨weylAction B.i (B.reflectionElement hp) a.val,
    weylAction_mapsTo_relativeRoots B.i _ a.property⟩ : relativeRoots B.i) = ⟨-a.val, hna⟩ :=
    Subtype.ext heq
  exact ha' ▸ h.weylAction B (B.reflectionElement hp) hfix

/-- Indivisibility within the relative root system is detected by the absence of a half-root. -/
theorem mem_indivisibleRoots_iff_no_half (a : relativeRoots B.i) :
    a.val ∈ RelativeRoot.indivisibleRoots B.i ↔
      ∀ b ∈ relativeRoots B.i, 2 • b ≠ a.val := by
  refine ⟨fun h b hb => h.2 b hb 2 (by omega), fun h => ⟨a.property, ?_⟩⟩
  intro b hb m hm he
  have hR := ArthurRelative.hasRelativeRootSystem B.isConnectedReductive B.isMaximalSplitTorus
  rcases hR.eq_one_or_two_of_nsmul_mem hb (he.symm ▸ a.property) with hm' | hm'
  · omega
  · exact h b hb (hm' ▸ he)

set_option maxHeartbeats 600000 in
private theorem hasVanishingExtendedRoot_of_ker_eq {x : B.Apartment}
    (a b : relativeRoots B.i) (ha : a.val ∈ RelativeRoot.indivisibleRoots B.i)
    (hker : LinearMap.ker (rootForm B.i a) = LinearMap.ker (rootForm B.i b))
    (hb : B.HasVanishingExtendedRoot x b) : B.HasVanishingExtendedRoot x a := by
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let hS := B.isMaximalSplitTorus.isSplitSubtorus.1
  let c := B.hasOppositeFactorPairs.rootCoroot B.i hS a
  let q : TranslationSpace B.i := (rootAnnihilator B.i).mkQ ((1 : ℝ) ⊗ₜ[ℤ] c)
  let n := latticePairing B.S b.val c
  have hqa : rootForm B.i a q = 2 := by
    rw [show rootForm B.i a q = (latticePairing B.S a.val c : ℝ) by simp [q]]
    exact_mod_cast B.hasOppositeFactorPairs.rootCoroot_pairing B.i hS a
  have hqb : rootForm B.i b q = (n : ℝ) := by simp [q, n]
  have hmul (z : TranslationSpace B.i) :
      2 * rootForm B.i b z = (n : ℝ) * rootForm B.i a z := by
    have hv : (2 : ℝ) • z - rootForm B.i a z • q ∈ LinearMap.ker (rootForm B.i a) := by
      simp [LinearMap.mem_ker, hqa, smul_eq_mul, mul_comm]
    rw [hker, LinearMap.mem_ker] at hv
    simpa [hqb, smul_eq_mul, sub_eq_zero, mul_comm] using hv
  have hn : n ≠ 0 := by
    intro hn
    apply Langlands.BruhatTits.SpecialCompact.rootForm_ne_zero_of_split hS B.i b
    apply LinearMap.ext
    intro z
    rw [LinearMap.zero_apply]
    have hz := hmul z
    simp only [hn, Int.cast_zero, zero_mul] at hz
    linarith
  have hlat : (2 : ℤ) • b.val = n • a.val := by
    apply eval_injective hS
    apply LinearMap.ext
    intro w
    simp only [RootReflectionProof.eval_zsmul_char, Int.cast_ofNat]
    exact hmul ((rootAnnihilator B.i).mkQ w)
  have transfer (b' : relativeRoots B.i) (m : ℕ) (hm : 0 < m)
      (hmul : m • a.val = 2 • b'.val) (hb' : B.HasVanishingExtendedRoot x b') :
      B.HasVanishingExtendedRoot x a := by
    rcases B.hasOppositeFactorPairs.root_eq_or_twice_of_common_positive_multiple B.i hS
      a.property b'.property hm (by omega) hmul with h | h | h
    · exact (Subtype.ext h : a = b') ▸ hb'
    · exact (ha.2 b'.val b'.property 2 (by omega) h.symm).elim
    · have h2a : 2 • a.val ∈ relativeRoots B.i := h ▸ b'.property
      exact B.hasVanishingExtendedRoot_of_double (h2a := h2a)
        ((Subtype.ext h : b' = ⟨2 • a.val, h2a⟩) ▸ hb')
  rcases lt_or_gt_of_ne hn with hn' | hn'
  · have hR : HasRelativeRootSystem B.i :=
      ArthurRelative.hasRelativeRootSystem B.isConnectedReductive B.isMaximalSplitTorus
    have hnb : -b.val ∈ relativeRoots B.i :=
      HasRelativeRootSystem.neg_mem_relativeRoots (i := B.i) hR hS b.property
    have hpos : 0 < -n := neg_pos.mpr hn'
    have he : (-n).toNat • a.val = 2 • (-b.val) := by
      rw [← natCast_zsmul a.val, Int.toNat_of_nonneg hpos.le, neg_smul, ← hlat, smul_neg]
      simp only [two_smul ℤ, two_nsmul]
    exact transfer ⟨-b.val, hnb⟩ (-n).toNat (by omega) he
      (B.hasVanishingExtendedRoot_neg hb)
  · have he : n.toNat • a.val = 2 • b.val := by
      rw [← natCast_zsmul a.val, Int.toNat_of_nonneg hn'.le, ← hlat]
      simp only [two_smul ℤ, two_nsmul]
    exact transfer b n.toNat (by omega) he hb

/-- Specialness is equivalent to a vanishing extended affine root in every indivisible
relative direction. The ordinary and extended roots give the same hyperplanes. -/
theorem isSpecialPoint_iff_indivisible (x : B.Apartment) :
    AffineRootSystem.IsSpecialPoint B.affineRoots x ↔
      ∀ a : relativeRoots B.i, a.val ∈ RelativeRoot.indivisibleRoots B.i →
        B.HasVanishingExtendedRoot x a := by
  rw [AffineRootSystem.isSpecialPoint_iff_ker (fun _ => B.linear_ne_zero_affineRoots) x]
  have ordinary (ψ : B.Apartment →ᵃ[ℝ] ℝ) (hψ : ψ ∈ B.apartment.extendedAffineRoots) :
      ∃ ξ ∈ B.affineRoots, LinearMap.ker ξ.linear = LinearMap.ker ψ.linear ∧
        (ψ x = 0 → ξ x = 0) := by
    rcases B.mem_or_two_smul_mem_affineRoots hψ with h | h
    · exact ⟨ψ, h, rfl, id⟩
    · refine ⟨(2 : ℝ) • ψ, h, ?_, fun hz => ?_⟩
      · rw [AffineMap.smul_linear, LinearMap.ker_smul _ _ (by norm_num)]
      · change (2 : ℝ) * ψ x = 0
        rw [hz, mul_zero]
  constructor
  · intro hs a ha
    obtain ⟨u, hu, hfinite⟩ := x.isValuation.exists_ne_top a.property
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfinite
    let ψ := B.apartment.affineFunctional a x t
    obtain ⟨ξ, hξ, hker, _⟩ := ordinary ψ
      (B.apartment.affineFunctional_mem_extendedAffineRoots hu ht.symm)
    obtain ⟨ζ, ⟨hζ, hzero⟩, hker'⟩ := hs ξ hξ
    obtain ⟨b, hlin, _⟩ := B.apartment.affineRoots_subset_extendedAffineRoots hζ
    have hb : B.HasVanishingExtendedRoot x b :=
      ⟨ζ, B.apartment.affineRoots_subset_extendedAffineRoots hζ, hlin, hzero⟩
    exact B.hasVanishingExtendedRoot_of_ker_eq a b ha
      (by rw [← hlin]; exact hker.symm.trans hker') hb
  · intro hv ψ hψ
    obtain ⟨a, hlin, _⟩ := hψ
    let hR := ArthurRelative.hasRelativeRootSystem B.isConnectedReductive B.isMaximalSplitTorus
    obtain ⟨b, hba⟩ := exists_indivisible_eq_or_twice hR a
    let b' : relativeRoots B.i := ⟨b.val, b.property.1⟩
    obtain ⟨theta, htheta, hthetain, hthetax⟩ := hv b' b.property
    obtain ⟨ξ, hξ, hker, hz⟩ := ordinary theta htheta
    refine ⟨ξ, ⟨hξ, hz hthetax⟩, ?_⟩
    rw [hker, hthetain, hlin]
    rcases hba with he | he
    · rw [show a = b' from Subtype.ext he]
    · have h2b : 2 • b.val ∈ relativeRoots B.i := he ▸ a.property
      rw [show a = ⟨2 • b.val, h2b⟩ from Subtype.ext he, rootForm_nsmul b.property.1,
        LinearMap.ker_smul _ _ (by norm_num)]

set_option maxHeartbeats 800000 in
/-- If the simple relative directions have zero jumps at `x`, every indivisible root
is carried to a simple root by an actual normalizer element fixing `x`. -/
theorem exists_normalizer_to_simple (x : B.Apartment) {ν : cocharacterLattice B.S}
    (hν : IsGenericCocharacter B.i ν)
    (hx : ∀ a : relativeRoots B.i, a.val ∈ simpleRelativeRoots B.i ν →
      B.HasVanishingExtendedRoot x a)
    (a : RelativeRoot.indivisibleRoots B.i) :
    ∃ n : normalizerPoints B.i, n • x = x ∧
      weylAction B.i n a.val ∈ simpleRelativeRoots B.i ν := by
  classical
  let hG := B.isConnectedReductive
  let hi := B.isMaximalSplitTorus
  let hS := hi.isSplitSubtorus.1
  have hex (b : relativeRoots B.i) :
      ∃ (n : normalizerPoints B.i) (c : cocharacterLattice B.S),
        (b.val ∈ simpleRelativeRoots B.i ν → n • x = x) ∧
        latticePairing B.S b.val c = 2 ∧
        ∀ χ, weylAction B.i n χ = χ - latticePairing B.S χ c • b.val := by
    have hpoint : ∃ u ∈ B.rootGroup b, u ≠ 1 ∧
        (b.val ∈ simpleRelativeRoots B.i ν → x.val b u = 0) := by
      by_cases hb : b.val ∈ simpleRelativeRoots B.i ν
      · obtain ⟨u, hu, hu1, hzero⟩ := (B.hasVanishingExtendedRoot_iff_exists x b).mp (hx b hb)
        exact ⟨u, hu, hu1, fun _ => hzero⟩
      · obtain ⟨u, hu, hutop⟩ := x.isValuation.exists_ne_top b.property
        exact ⟨u, hu, fun he => hutop ((x.isValuation.eq_top_iff b b.property u hu).mpr he),
          fun he => (hb he).elim⟩
    obtain ⟨u, hu, hu1, hu0⟩ := hpoint
    obtain ⟨p, hp⟩ := B.hasOppositeFactorPairs b b.property u hu hu1
    obtain ⟨hc, hact⟩ := hp.coroot_spec B.i hS b.property.1 hu hu1
    exact ⟨B.reflectionElement hp, hp.coroot B.i hS b.property.1 hu hu1,
      fun hb => B.hasRootReflections b u hu hu1 p hp x (hu0 hb), hc, hact⟩
  choose n c hfix hpair haction using hex
  let D : RelativeRootReflectionData B.i := ⟨c, n, hpair, haction⟩
  let Q := ArthurRelative.rootPairing hG hi D
  let Δ := ArthurRelative.base hG hi hν D
  let : Finite (RelativeRoot.indivisibleRoots B.i) := ArthurRelative.finite_indivisibleRoots hG hi
  let asRoot (b : RelativeRoot.indivisibleRoots B.i) : relativeRoots B.i := ⟨b.val, b.property.1⟩
  have hreflect (r b : RelativeRoot.indivisibleRoots B.i) :
      (Q.reflectionPerm r b).val = weylAction B.i (D.representative (asRoot r)) b.val := by
    apply character_realTensor_injective hS
    change (↑(Q.root (Q.reflectionPerm r b)) : Vstar B.S) = _
    rw [← Q.reflectionPerm_root]
    change (1 : ℝ) ⊗ₜ[ℤ] b.val -
        pair B.S ((1 : ℝ) ⊗ₜ[ℤ] b.val) ((1 : ℝ) ⊗ₜ[ℤ] D.coroot (asRoot r)) •
          ((1 : ℝ) ⊗ₜ[ℤ] r.val) = _
    rw [← D.real_reflection B.i (asRoot r), relativeWeylFullRealAction_tmul,
      relativeWeylLatticeAction_mk]
  have hself (b : relativeRoots B.i) :
      weylAction B.i (D.representative b) b.val = -b.val := by
    rw [D.action, D.pair_self, two_smul]
    abel
  have hnegative (b : RelativeRoot.indivisibleRoots B.i) :
      (Q.reflectionPerm b b).val = -b.val := (hreflect b b).trans (hself (asRoot b))
  let p (b : RelativeRoot.indivisibleRoots B.i) : Prop :=
    ∃ m : normalizerPoints B.i, m • x = x ∧
      weylAction B.i m b.val ∈ simpleRelativeRoots B.i ν
  change p a
  refine Δ.induction_reflect a (p := p) ?_ ?_ ?_
  · intro b
    rintro ⟨m, hm, hs⟩
    let b' : relativeRoots B.i :=
      ⟨weylAction B.i m b.val, weylAction_mapsTo_relativeRoots B.i m b.property.1⟩
    refine ⟨D.representative b' * m, by rw [mul_smul, hm, hfix b' hs], ?_⟩
    rw [hnegative, map_mul, LinearEquiv.mul_apply, map_neg]
    change weylAction B.i (D.representative b') (-b'.val) ∈ simpleRelativeRoots B.i ν
    rwa [map_neg, hself, neg_neg]
  · intro b hb
    exact ⟨1, one_smul _ _, by
      simpa only [map_one, LinearEquiv.coe_one, id] using
        (ArthurRelative.mem_support_base hG hi hν D).mp hb⟩
  · intro b r
    rintro ⟨m, hm, hs⟩ hr
    let s := D.representative (asRoot r)
    have hsr : s • x = x :=
      hfix (asRoot r) ((ArthurRelative.mem_support_base hG hi hν D).mp hr)
    have hsi : s⁻¹ • x = x := inv_smul_eq_iff.mpr hsr.symm
    have hinv (χ : characterLattice B.S) :
        weylAction B.i s⁻¹ (weylAction B.i s χ) = χ := by
      rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, LinearEquiv.coe_one, id]
    refine ⟨m * s⁻¹, by rw [mul_smul, hsi, hm], ?_⟩
    change weylAction B.i (m * s⁻¹) (Q.reflectionPerm r b).val ∈ simpleRelativeRoots B.i ν
    rw [hreflect, map_mul, LinearEquiv.mul_apply]
    change weylAction B.i m (weylAction B.i s⁻¹ (weylAction B.i s b.val)) ∈
      simpleRelativeRoots B.i ν
    rwa [hinv]

/-- In the positive system of a generic integral cocharacter, testing zero extended jumps in
the simple relative directions suffices to characterize a special point. -/
theorem isSpecialPoint_iff_simple (x : B.Apartment) {ν : cocharacterLattice B.S}
    (hν : IsGenericCocharacter B.i ν) :
    AffineRootSystem.IsSpecialPoint B.affineRoots x ↔
      ∀ a : relativeRoots B.i, a.val ∈ simpleRelativeRoots B.i ν →
        B.HasVanishingExtendedRoot x a := by
  rw [B.isSpecialPoint_iff_indivisible x]
  constructor
  · intro h a ha
    exact h a (ArthurRelative.simpleRelativeRoots_subset_indivisibleRoots
      B.isConnectedReductive B.isMaximalSplitTorus ν ha)
  · intro h a ha
    obtain ⟨n, hn, hs⟩ := B.exists_normalizer_to_simple x hν h ⟨a.val, ha⟩
    let b : relativeRoots B.i :=
      ⟨weylAction B.i n a.val, weylAction_mapsTo_relativeRoots B.i n a.property⟩
    have hnb := (h b hs).weylAction B n⁻¹ (inv_smul_eq_iff.mpr hn.symm)
    have he : (⟨weylAction B.i n⁻¹ b.val, weylAction_mapsTo_relativeRoots B.i n⁻¹ b.property⟩ :
        relativeRoots B.i) = a := by
      apply Subtype.ext
      change weylAction B.i n⁻¹ (weylAction B.i n a.val) = _
      rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, LinearEquiv.coe_one, id]
    exact he ▸ hnb

end Langlands.Geometry.Building.IntegerValuationBuildingData
