import Langlands.Ngo.Local.CyclicCentreImage
import Langlands.Ngo.Local.CyclicLeadingTermProof
import Langlands.Ngo.Local.ImageDualProof

/-! # Proof of the cyclic centre image comparison -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Representation Multiplicative

universe u v t z

section Cyclic

variable {I G M : Type*} [Group I] [Group G] [AddCommGroup M]

private theorem mk_cyclic_zero (ρ : Representation ℤ G M) {w : I →* G} {s : G}
    (hs : Subgroup.zpowers s = w.range) (x : M) :
    Coinvariants.mk (ρ.comp w) x = 0 ↔ ∃ y, ρ s y - y = x := by
  rw [Coinvariants.mk_eq_zero]
  let U := LinearMap.range (ρ s - 1)
  let H : Subgroup G :=
    { carrier := {g | ∀ y, ρ g y - y ∈ U}
      one_mem' := by intro y; rw [map_one, Module.End.one_apply, sub_self]; exact U.zero_mem
      mul_mem' := by
        intro g h hg hh y
        rw [map_mul, Module.End.mul_apply]
        have e := U.add_mem (hg (ρ h y)) (hh y)
        rw [sub_add_sub_cancel] at e
        exact e
      inv_mem' := by
        intro g hg y
        have h := U.neg_mem (hg (ρ g⁻¹ y))
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
          neg_sub] at h
        exact h }
  constructor
  · intro hx
    have le : Coinvariants.ker (ρ.comp w) ≤ U := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨i, y⟩, rfl⟩
      have h : w.range ≤ H := by
        rw [← hs, Subgroup.zpowers_le]
        exact fun b => ⟨b, rfl⟩
      exact (show w i ∈ H from h ⟨i, rfl⟩) y
    exact le hx
  · rintro ⟨y, rfl⟩
    obtain ⟨i, hi⟩ : s ∈ w.range := hs ▸ Subgroup.mem_zpowers s
    rw [← hi]
    exact Submodule.subset_span ⟨(i, y), rfl⟩

end Cyclic

variable (D : BasedDatum.{u,v,v}) {I : Type t} [Group I] {w : I →* D.datum.weylGroup}
  {s : D.datum.weylGroup} (hs : Subgroup.zpowers s = w.range)

include hs

theorem mk_character_zero (x : D.X) :
    Coinvariants.mk (characterRep D w) x = 0 ↔ ∃ y, s.val.weightMap y - y = x :=
  mk_cyclic_zero D.datum.weylGroupRootRep hs x

theorem mk_cocharacter_zero (x : D.Y) :
    Coinvariants.mk (cocharacterRep D w) x = 0 ↔ ∃ y, s.val.coweightMap y - y = x := by
  have h := mk_cyclic_zero (cocharacterRep D (MonoidHom.id _))
    (Subgroup.zpowers_inv.trans hs) x
  change _ ↔ ∃ y, ((s⁻¹)⁻¹).val.coweightEquiv y - y = x at h
  rw [inv_inv] at h
  exact h

theorem auxiliary_weyl_generator :
    Subgroup.zpowers (weylEquiv D s) = (auxiliaryWeyl D w).range := by
  have e := MonoidHom.range_comp (weylEquiv D).toMonoidHom w
  rw [← hs, MonoidHom.map_zpowers] at e
  exact e.symm

theorem coinvariantMap_ker :
    LinearMap.ker (coinvariantMap D w) = LinearMap.range (boundary D w s) := by
  have hm : s ∈ w.range := hs ▸ Subgroup.mem_zpowers s
  ext z
  constructor
  · intro hz
    obtain ⟨y, rfl⟩ := Coinvariants.mk_surjective (cocharacterRep D w) z
    rw [LinearMap.mem_ker, coinvariantMap_mk] at hz
    obtain ⟨b, hb⟩ := (mk_cocharacter_zero (auxiliary D) (auxiliary_weyl_generator D hs) _).mp hz
    refine ⟨quotientCochar D b, ?_⟩
    refine (boundary_quotientCochar D w s hm b).trans ?_
    erw [hb, retractCochar_embed]
  · rintro ⟨z, rfl⟩
    let b := liftCochar D z
    rw [LinearMap.mem_ker]
    change coinvariantMap D w (Coinvariants.mk (cocharacterRep D w)
      (retractCochar D ((weylEquiv D s).val.coweightMap b - b))) = 0
    rw [coinvariantMap_mk, embed_retract_difference]
    exact (mk_cocharacter_zero (auxiliary D) (auxiliary_weyl_generator D hs) _).mpr ⟨b, rfl⟩

variable {n : ℕ} [NeZero n] (hn : s ^ n = 1)
  {K : Type z} [Field K] {ζ : Kˣ} (hζ : IsPrimitiveRoot (ζ : K) n)

omit hs [NeZero n] in
theorem weyl_weightMap_pow_one (hn : s ^ n = 1) : s.val.weightMap ^ n = 1 := by
  change D.datum.weylGroupRootRep s ^ n = 1
  rw [← map_pow, hn, map_one]

omit hs in
private theorem torsion_iff {M : Type*} [AddCommGroup M] (x : M) :
    x ∈ Submodule.torsion ℤ M ↔ ∃ m : ℕ, 0 < m ∧ m • x = 0 := by
  change x ∈ (Submodule.torsion ℤ M).toAddSubgroup ↔ _
  rw [Submodule.torsion_int]
  exact isOfFinAddOrder_iff_nsmul_eq_zero

include hn

theorem character_torsion (x : D.X) :
    Coinvariants.mk (characterRep D w) x ∈ Submodule.torsion ℤ _ ↔
      cyclicSum s.val.weightMap n x = 0 := by
  rw [torsion_iff, cyclicSum_zero_iff (weyl_weightMap_pow_one D hn)]
  simp_rw [← map_nsmul, mk_character_zero D hs]
  simp only [eq_comm]

include hζ

theorem cocharacter_zero_iff (y : D.Y) :
    Coinvariants.mk (cocharacterRep D w) y = 0 ↔
    (∀ x, D.datum.toLinearMap (cyclicSum s.val.weightMap n x) y = 0) ∧
    (∀ x, cyclicSum s.val.weightMap n x = 0 →
      ζ ^ D.datum.toLinearMap (cyclicWeight s.val.weightMap n x) y = 1) := by
  rw [mk_cocharacter_zero D hs]
  refine Iff.trans ?_ (cyclic_leading_ker (weyl_weightMap_pow_one D hn) hζ
    (D.datum.flip.toPerfPair y)).symm
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨D.datum.flip.toPerfPair b, fun x => ?_⟩
    change D.datum.toLinearMap x (s.val.coweightEquiv b - b) =
      D.datum.toLinearMap (s.val.weightEquiv x) b - D.datum.toLinearMap x b
    rw [map_sub, s.val.toLinearMap_weightEquiv]
  · rintro ⟨d, hd⟩
    obtain ⟨b, rfl⟩ := D.datum.flip.toPerfPair.surjective d
    refine ⟨b, D.datum.flip.toPerfPair.injective (LinearMap.ext fun x => ?_)⟩
    change D.datum.toLinearMap x (s.val.coweightEquiv b - b) = _
    rw [map_sub, ← s.val.toLinearMap_weightEquiv]
    exact (hd x).symm

theorem cocharacter_torsion (y : D.Y) :
    Coinvariants.mk (cocharacterRep D w) y ∈ Submodule.torsion ℤ _ ↔
    ∀ x, D.datum.toLinearMap (cyclicSum s.val.weightMap n x) y = 0 := by
  rw [torsion_iff]
  simp_rw [← map_nsmul, cocharacter_zero_iff D hs hn hζ]
  constructor
  · rintro ⟨m, hm, hv, _⟩ x
    have e := hv x
    rw [map_nsmul, nsmul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (Int.natCast_ne_zero.mpr hm.ne')
  · intro hv
    refine ⟨n, NeZero.pos n, fun x => ?_, fun x _ => ?_⟩
    · rw [map_nsmul, hv, smul_zero]
    · rw [map_nsmul, nsmul_eq_mul, zpow_mul,
        (IsPrimitiveRoot.coe_units_iff.mp hζ).zpow_eq_one, one_zpow]

private abbrev Tor (M : Type*) [AddCommGroup M] := Multiplicative (Submodule.torsion ℤ M)

private abbrev evalW (s : D.datum.weylGroup) (n : ℕ) (ζ : Kˣ) (y : D.Y) (x : D.X) :=
  ζ ^ D.datum.toLinearMap (cyclicWeight s.val.weightMap n x) y

private theorem evalW_congr (y y' : D.Y) (x x' : D.X)
    (hy : Coinvariants.mk (cocharacterRep D w) y ∈ Submodule.torsion ℤ _)
    (hx : Coinvariants.mk (characterRep D w) x ∈ Submodule.torsion ℤ _)
    (ey : Coinvariants.mk (cocharacterRep D w) y = Coinvariants.mk (cocharacterRep D w) y')
    (ex : Coinvariants.mk (characterRep D w) x = Coinvariants.mk (characterRep D w) x') :
    evalW D s n ζ y x = evalW D s n ζ y' x' := by
  have hN := (character_torsion D hs hn x).mp hx
  have hv := (cocharacter_torsion D hs hn hζ y').mp (ey ▸ hy)
  have hz := ((cocharacter_zero_iff D hs hn hζ (y - y')).mp
    (by rw [map_sub, ey, sub_self])).2 x hN
  rw [map_sub, zpow_sub, mul_inv_eq_one] at hz
  refine hz.trans ?_
  obtain ⟨b, hb⟩ := (mk_character_zero D hs (x - x')).mp (by rw [map_sub, ex, sub_self])
  have h := (cyclic_leading_act (weyl_weightMap_pow_one D hn) hζ (D.datum.flip.toPerfPair y') b).2
  change evalW D s n ζ y' (s.val.weightMap b) =
    ζ ^ D.datum.toLinearMap (cyclicSum s.val.weightMap n b) y' * evalW D s n ζ y' b at h
  rw [hv, zpow_zero, one_mul] at h
  have e : evalW D s n ζ y' (s.val.weightMap b - b) = 1 := by
    unfold evalW at h ⊢
    rw [map_sub, map_sub, LinearMap.sub_apply, zpow_sub, h, mul_inv_cancel]
  rw [hb] at e
  unfold evalW at e
  rw [map_sub, map_sub, LinearMap.sub_apply, zpow_sub, mul_inv_eq_one] at e
  exact e

private theorem evalW_hom :
    ∃ e : Tor (cocharacterRep D w).Coinvariants →* (Tor (characterRep D w).Coinvariants →* Kˣ),
      ∀ a b y x, Coinvariants.mk (cocharacterRep D w) y = a.toAdd.val →
        Coinvariants.mk (characterRep D w) x = b.toAdd.val → e a b = evalW D s n ζ y x := by
  let A := Tor (cocharacterRep D w).Coinvariants
  let B := Tor (characterRep D w).Coinvariants
  choose Y₀ hY using fun a : A => Coinvariants.mk_surjective (cocharacterRep D w) a.toAdd.val
  choose X₀ hX using fun b : B => Coinvariants.mk_surjective (characterRep D w) b.toAdd.val
  have h (a : A) (b : B) (y : D.Y) (x : D.X)
      (hy : Coinvariants.mk (cocharacterRep D w) y = a.toAdd.val)
      (hx : Coinvariants.mk (characterRep D w) x = b.toAdd.val) :
      evalW D s n ζ (Y₀ a) (X₀ b) = evalW D s n ζ y x :=
    evalW_congr D hs hn hζ _ _ _ _ (by rw [hY]; exact a.toAdd.property)
      (by rw [hX]; exact b.toAdd.property) ((hY a).trans hy.symm) ((hX b).trans hx.symm)
  let f (a : A) : B →* Kˣ := MonoidHom.mk' (evalW D s n ζ (Y₀ a) ∘ X₀) (by
    intro b b'
    simp only [Function.comp_apply]
    rw [h a (b * b') (Y₀ a) (X₀ b + X₀ b') (hY a) (by rw [map_add, hX, hX]; rfl)]
    unfold evalW
    rw [map_add, map_add, LinearMap.add_apply, zpow_add])
  refine ⟨MonoidHom.mk' f ?_, h⟩
  intro a a'
  apply MonoidHom.ext
  intro b
  change evalW D s n ζ (Y₀ (a * a')) (X₀ b) =
    evalW D s n ζ (Y₀ a) (X₀ b) * evalW D s n ζ (Y₀ a') (X₀ b)
  rw [h (a * a') b (Y₀ a + Y₀ a') (X₀ b) (by rw [map_add, hY, hY]; rfl) (hX b)]
  unfold evalW
  rw [map_add, zpow_add]

variable [IsAlgClosed K]

private theorem evalW_equiv :
    ∃ e : Tor (cocharacterRep D w).Coinvariants ≃* (Tor (characterRep D w).Coinvariants →* Kˣ),
      ∀ a b y x, Coinvariants.mk (cocharacterRep D w) y = a.toAdd.val →
        Coinvariants.mk (characterRep D w) x = b.toAdd.val → e a b = evalW D s n ζ y x := by
  obtain ⟨e, he⟩ := evalW_hom D hs hn hζ
  refine ⟨MulEquiv.ofBijective e ⟨?_, ?_⟩, he⟩
  · apply (injective_iff_map_eq_one e).mpr
    intro a ha
    obtain ⟨y, hy⟩ := Coinvariants.mk_surjective (cocharacterRep D w) a.toAdd.val
    apply toAdd.injective
    apply Subtype.ext
    rw [← hy]
    refine (cocharacter_zero_iff D hs hn hζ y).mpr
      ⟨(cocharacter_torsion D hs hn hζ y).mp (by rw [hy]; exact a.toAdd.property), ?_⟩
    intro x hx
    let b := ofAdd (⟨_, (character_torsion D hs hn x).mpr hx⟩ :
      Submodule.torsion ℤ (characterRep D w).Coinvariants)
    exact (he a b y x hy rfl).symm.trans (DFunLike.congr_fun ha b)
  · intro χ
    let j := (Submodule.torsion ℤ (characterRep D w).Coinvariants).subtype.toAddMonoidHom
    obtain ⟨ψ, hψ⟩ := ((imageDual j).2.2 K χ).mp (by
      intro b hb
      have eb : b = 0 := Subtype.ext hb
      rw [eb, ofAdd_zero, map_one])
    let π := Coinvariants.mk (characterRep D w)
    let c := ψ.comp π.toAddMonoidHom.toMultiplicative
    have hc (x : D.X) : c (ofAdd (s.val.weightMap x)) = ζ ^ (0 : D.X →ₗ[ℤ] ℤ) x * c (ofAdd x) := by
      have hx : π (s.val.weightMap x) = π x := sub_eq_zero.mp (by
        rw [← map_sub]
        exact (mk_character_zero D hs _).mpr ⟨x, rfl⟩)
      change ψ (ofAdd (π (s.val.weightMap x))) = ζ ^ (0 : ℤ) * ψ (ofAdd (π x))
      rw [hx, zpow_zero, one_mul]
    obtain ⟨d, hd, h⟩ := cyclic_leading_surjective (weyl_weightMap_pow_one D hn) hζ 0 c (fun _ => rfl) hc
    obtain ⟨y, rfl⟩ := D.datum.flip.toPerfPair.surjective d
    let a := ofAdd (⟨_, (cocharacter_torsion D hs hn hζ y).mpr hd⟩ :
      Submodule.torsion ℤ (cocharacterRep D w).Coinvariants)
    refine ⟨a, MonoidHom.ext fun b => ?_⟩
    obtain ⟨x, hx⟩ := Coinvariants.mk_surjective (characterRep D w) b.toAdd.val
    refine (he a b y x rfl hx).trans ((h x ((character_torsion D hs hn x).mp
      (by rw [hx]; exact b.toAdd.property))).trans ?_)
    change ψ (ofAdd (Coinvariants.mk (characterRep D w) x)) = χ b
    rw [hx]
    exact DFunLike.congr_fun hψ b

section Restriction

omit hs hn hζ [NeZero n] in
private theorem aux_pow (i : ℕ) (x : X D) :
    ((weylEquiv D s).val.weightMap ^ i) x = weylEquiv D (s ^ i) • x := by
  change ((datum D).weylGroupRootRep (weylEquiv D s) ^ i) x = _
  rw [← map_pow, ← map_pow]
  rfl

omit hs hn hζ [NeZero n] in
private theorem restrict_pow (i : ℕ) (x : X D) :
    restrict D (((weylEquiv D s).val.weightMap ^ i) x) = (s.val.weightMap ^ i) (restrict D x) := by
  rw [aux_pow, restrict_weyl]
  change _ = (D.datum.weylGroupRootRep s ^ i) (restrict D x)
  rw [← map_pow]
  rfl

omit hs hn hζ [NeZero n] in
theorem restrict_cyclicSum (x : X D) :
    restrict D (cyclicSum (weylEquiv D s).val.weightMap n x) =
      cyclicSum s.val.weightMap n (restrict D x) := by
  simp only [cyclicSum, LinearMap.sum_apply, map_sum, restrict_pow]

omit hs hn hζ [NeZero n] in
theorem restrict_cyclicWeight (x : X D) :
    restrict D (cyclicWeight (weylEquiv D s).val.weightMap n x) =
      cyclicWeight s.val.weightMap n (restrict D x) := by
  simp only [cyclicWeight, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    map_neg, map_sum, map_nsmul, restrict_pow]

omit hs hn hζ [NeZero n] in
private theorem snd_sum (x : X D) :
    (cyclicSum (weylEquiv D s).val.weightMap n x).2 = n • x.2 := by
  simp only [cyclicSum, LinearMap.sum_apply, Prod.snd_sum, aux_pow, snd_weyl, Finset.sum_const,
    Finset.card_range]

omit hs hn hζ in
private theorem restrict_ker_sum (x : D.X) :
    (∃ b, cyclicSum (weylEquiv D s).val.weightMap n b = 0 ∧ restrict D b = x) ↔
    cyclicSum s.val.weightMap n x = 0 ∧ x ∈ Q D := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    refine ⟨by rw [← restrict_cyclicSum, hb, map_zero], ?_⟩
    have e : b.2 = 0 := by
      apply smul_right_injective D.X (Int.natCast_ne_zero.mpr (NeZero.ne n))
      simp only [Nat.cast_smul_eq_nsmul, smul_zero]
      rw [← snd_sum (s := s) D, hb]
      rfl
    change b.1.val + b.2 ∈ Q D
    rw [e, add_zero]
    exact b.1.property
  · rintro ⟨hx, hq⟩
    let b : X D := (⟨x, hq⟩, 0)
    have he : restrict D b = x := add_zero _
    refine ⟨b, ?_, he⟩
    apply (pullbackEquiv D).injective
    rw [map_zero]
    apply Subtype.ext
    rw [pullbackEquiv_apply, restrict_cyclicSum, he, hx, snd_sum]
    change ((0 : D.X), n • (0 : D.X)) = (0, 0)
    rw [smul_zero]

end Restriction

omit [IsAlgClosed K] in
private theorem map_mk_zero_iff (y : D.Y) :
    coinvariantMap D w (Coinvariants.mk (cocharacterRep D w) y) = 0 ↔
    Coinvariants.mk (cocharacterRep D w) y ∈ Submodule.torsion ℤ _ ∧
      ∀ x, cyclicSum s.val.weightMap n x = 0 → x ∈ Q D → evalW D s n ζ y x = 1 := by
  have hn' : weylEquiv D s ^ n = 1 := by rw [← map_pow, hn, map_one]
  rw [coinvariantMap_mk, cocharacter_torsion D hs hn hζ]
  refine Iff.trans (cocharacter_zero_iff (auxiliary D) (auxiliary_weyl_generator D hs) hn' hζ (embed D y)) ?_
  change ((∀ b : X D, D.datum.toLinearMap
      (restrict D (cyclicSum (weylEquiv D s).val.weightMap n b)) y = 0) ∧
    (∀ b : X D, cyclicSum (weylEquiv D s).val.weightMap n b = 0 →
      ζ ^ D.datum.toLinearMap (restrict D (cyclicWeight (weylEquiv D s).val.weightMap n b)) y = 1)) ↔ _
  simp_rw [restrict_cyclicSum, restrict_cyclicWeight]
  constructor
  · rintro ⟨hv, ha⟩
    constructor
    · intro x
      obtain ⟨b, rfl⟩ := restrict_surjective D x
      exact hv b
    · intro x hx hq
      obtain ⟨b, hb, rfl⟩ := (restrict_ker_sum D (s := s) (n := n) x).mpr ⟨hx, hq⟩
      exact ha b hb
  · rintro ⟨hv, ha⟩
    refine ⟨fun b => hv _, fun b hb => ?_⟩
    obtain ⟨hx, hq⟩ := (restrict_ker_sum D (s := s) (n := n) (restrict D b)).mp ⟨b, hb, rfl⟩
    exact ha _ hx hq

omit hs hn hζ in
private theorem restrict_ker (x : D.X)
    (hx : Coinvariants.mk (characterRep D w) x ∈ Submodule.torsion ℤ _) :
    ⟨_, hx⟩ ∈ (restrictCentreTorsion D w).ker ↔ x ∈ Q D := by
  rw [AddMonoidHom.mem_ker, Subtype.ext_iff]
  exact Submodule.Quotient.mk_eq_zero (Q D)

private theorem map_zero_iff
    (e : Tor (cocharacterRep D w).Coinvariants ≃* (Tor (characterRep D w).Coinvariants →* Kˣ))
    (he : ∀ a b y x, Coinvariants.mk (cocharacterRep D w) y = a.toAdd.val →
        Coinvariants.mk (characterRep D w) x = b.toAdd.val → e a b = evalW D s n ζ y x)
    (a : (cocharacterRep D w).Coinvariants) :
    coinvariantMap D w a = 0 ↔ ∃ ha : a ∈ Submodule.torsion ℤ _,
      ∃ χ : Tor (D.X ⧸ Q D) →* Kˣ,
        χ.comp (restrictCentreTorsion D w).toMultiplicative = e (ofAdd ⟨a, ha⟩) := by
  obtain ⟨y, rfl⟩ := Coinvariants.mk_surjective (cocharacterRep D w) a
  rw [map_mk_zero_iff D hs hn hζ]
  constructor
  · rintro ⟨hy, h⟩
    refine ⟨hy, ((imageDual (restrictCentreTorsion D w)).2.2 K _).mp ?_⟩
    rintro ⟨b, hb⟩ hker
    obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective (characterRep D w) b
    rw [he _ _ y x rfl rfl]
    exact h x ((character_torsion D hs hn x).mp hb) ((restrict_ker D (w := w) x hb).mp hker)
  · rintro ⟨hy, h⟩
    refine ⟨hy, fun x hx hq => ?_⟩
    have hb := (character_torsion D hs hn x).mpr hx
    have hker := ((imageDual (restrictCentreTorsion D w)).2.2 K (e (ofAdd ⟨_, hy⟩))).mpr h
      ⟨_, hb⟩ ((restrict_ker D (w := w) x hb).mpr hq)
    exact (he _ _ y x rfl rfl).symm.trans hker

omit hs hn hζ in
/-- The cyclic centre image theorem for the connected-centre auxiliary datum. -/
theorem cyclicCentreImage : CyclicCentreImageStatement.{u,v,t,z} := by
  intro D I _ w s hs
  let h := coinvariantMap_ker D hs
  refine ⟨h, ⟨(Submodule.quotEquivOfEq _ _ h.symm).trans (coinvariantMap D w).quotKerEquivRange,
    fun _ => rfl⟩, ?_⟩
  intro n _ hn K _ _ ζ hζ
  obtain ⟨e, he⟩ := evalW_equiv D hs hn hζ
  refine ⟨e, ⟨fun y x _ _ => he _ _ y x rfl rfl, map_zero_iff D hs hn hζ e he⟩, ?_⟩
  rintro e' ⟨he', _⟩
  apply MulEquiv.ext
  intro a
  apply MonoidHom.ext
  intro b
  change e' (ofAdd a.toAdd) (ofAdd b.toAdd) = e (ofAdd a.toAdd) (ofAdd b.toAdd)
  generalize a.toAdd = c
  generalize b.toAdd = d
  obtain ⟨c, hc⟩ := c
  obtain ⟨d, hd⟩ := d
  obtain ⟨y, rfl⟩ := Coinvariants.mk_surjective (cocharacterRep D w) c
  obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective (characterRep D w) d
  exact (he' y x hc hd).trans (he _ _ y x rfl rfl).symm

end Langlands.Ngo.Local
