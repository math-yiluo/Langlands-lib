import Langlands.Endoscopy.Outer.RodierRestrictionStatement

/-! # Eventual restriction to the compact character space -/

noncomputable section

namespace Langlands.Endoscopy.Outer
open Filter Whittaker Jacquet.Localization Compact
open scoped Topology

universe g r

namespace RodierFiltration

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type r} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ G V} {U : Subgroup G} {χ : U →* ℂˣ}

section Average

variable (hπ : IsSmooth π) (hχ : IsOpen (χ.ker : Set U))
  (P : OpenSubgroup U) (hP : IsCompact (P : Set U))

private theorem average_eigen (v : V) (u : U) (hu : u ∈ P) :
    π u (characterAverage hπ hχ P hP v) =
      (χ u : ℂ) • characterAverage hπ hχ P hP v := by
  have h := averageMap_mem_fixedVectors _ (isSmooth_twistedRestriction hπ hχ) P hP v ⟨u, hu⟩
  change twistedRestriction π U χ u (characterAverage hπ hχ P hP v) =
    characterAverage hπ hχ P hP v at h
  rwa [twistedRestriction_apply, inv_smul_eq_iff₀ (Units.ne_zero _)] at h

private theorem average_fixes (v : V) (hv : ∀ u ∈ P, π u v = (χ u : ℂ) • v) :
    characterAverage hπ hχ P hP v = v := by
  refine averageMap_id _ (isSmooth_twistedRestriction hπ hχ) P hP v fun u => ?_
  change twistedRestriction π U χ u.val v = v
  rw [twistedRestriction_apply, inv_smul_eq_iff₀ (Units.ne_zero _)]
  exact hv _ u.property

private theorem average_translate (u : U) (hu : u ∈ P) (v : V) :
    characterAverage hπ hχ P hP (π u v) = (χ u : ℂ) • characterAverage hπ hχ P hP v := by
  have h := characterAverage_relation hπ hχ P hP hu v
  rwa [map_sub, map_smul, sub_eq_zero] at h

private theorem average_absorbs (Q : OpenSubgroup U) (hQ : IsCompact (Q : Set U))
    (hle : P ≤ Q) (v : V) :
    characterAverage hπ hχ Q hQ (characterAverage hπ hχ P hP v) =
      characterAverage hπ hχ Q hQ v := by
  let := finite_orbit_twistedRestriction hπ hχ P hP v
  symm
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, characterAverage_eq_orbitMean]
  refine sub_orbitMean_mem _ v _ fun u => ?_
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
  change _ = characterAverage hπ hχ Q hQ (twistedRestriction π U χ u.val v)
  rw [twistedRestriction_apply, map_smul, average_translate hπ hχ Q hQ _ (hle u.property),
    inv_smul_smul₀ (Units.ne_zero _)]

/-- A linear map fixing the starting point and killing all other orbit points
allows the starting point to be recovered from the vanishing of the mean. -/
private theorem zero_of_average_eq_zero (E : V →ₗ[ℂ] V) (v : V) (hfix : E v = v)
    (hkill : ∀ u ∈ P, π u v ≠ (χ u : ℂ) • v → E (π u v) = 0)
    (hz : characterAverage hπ hχ P hP v = 0) : v = 0 := by
  classical
  let τ := (twistedRestriction π U χ).comp P.toSubgroup.subtype
  let : Finite (orbit τ v) := finite_orbit_twistedRestriction hπ hχ P hP v
  let := Fintype.ofFinite (orbit τ v)
  let x : orbit τ v := ⟨v, ⟨1, by simp⟩⟩
  have other (y : orbit τ v) (_ : y ∈ Finset.univ) (hne : y ≠ x) : E y.val = 0 := by
    obtain ⟨u, hu⟩ := y.property
    change twistedRestriction π U χ u.val v = y.val at hu
    rw [twistedRestriction_apply] at hu
    have hd : π u.val.val v ≠ (χ u.val : ℂ) • v := by
      intro he
      apply hne
      exact Subtype.ext (hu.symm.trans ((inv_smul_eq_iff₀ (Units.ne_zero _)).mpr he))
    rw [← hu, map_smul, hkill _ u.property hd, smul_zero]
  have hc : (Fintype.card (orbit τ v) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change orbitMean τ v = 0 at hz
  have h := congrArg E hz
  rw [orbitMean_eq_smul_sum, map_smul, map_sum, Finset.sum_eq_single x other
    (by simp), map_zero, inv_smul_eq_iff₀ hc, smul_zero] at h
  exact hfix.symm.trans h

end Average

section Projector

variable (π) (L : OpenSubgroup G) (ξ : L →* ℂˣ) (a : G)

private def atCharacter (v : V) : Prop :=
  ∀ k : L, π (a * k.val * a⁻¹) v = (ξ k : ℂ) • v

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem mul_apply (g h : G) (v : V) : π (g * h) v = π g (π h v) := by
  rw [map_mul]; rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem undo (v : V) : π a (π a⁻¹ v) = v := by
  rw [← mul_apply, mul_inv_cancel, map_one]; rfl

omit [IsTopologicalGroup G] in
private theorem atCharacter_translate (v : V) :
    atCharacter π L ξ a (π a v) ↔ ∀ k : L, π k.val v = (ξ k : ℂ) • v := by
  have hi : Function.Injective (π a) := by
    intro x y h
    have h' := congrArg (π a⁻¹) h
    simpa only [← mul_apply, inv_mul_cancel, map_one, Module.End.one_apply] using h'
  unfold atCharacter
  apply forall_congr'
  intro k
  rw [← mul_apply, inv_mul_cancel_right, mul_apply, ← map_smul, hi.eq_iff]

variable {π}

private theorem conjugate_smooth (hπ : IsSmooth π) :
    IsSmooth (π.comp (MulAut.conj a).toMonoidHom) := by
  intro v
  obtain ⟨H, hH⟩ := hπ v
  have hc : Continuous ((MulAut.conj a).toMonoidHom : G → G) := by
    change Continuous (fun g : G => a * g * a⁻¹)
    fun_prop
  refine ⟨OpenSubgroup.comap _ hc H, fun k => ?_⟩
  exact hH ⟨_, OpenSubgroup.mem_comap.mp k.property⟩

omit [IsTopologicalGroup G] in
private theorem compact_top (hL : IsCompact (L : Set G)) :
    IsCompact ((⊤ : OpenSubgroup L.toSubgroup) : Set L) := by
  let : CompactSpace L := isCompact_iff_compactSpace.mp hL
  exact isCompact_univ

variable (hπ : IsSmooth π) (hL : IsCompact (L : Set G)) (hξ : IsOpen (ξ.ker : Set L))

/-- The twisted projection for the compact subgroup in the conjugated action. -/
private def projector : V →ₗ[ℂ] V :=
  characterAverage (N := L.toSubgroup) (χ := ξ) (conjugate_smooth a hπ) hξ ⊤ (compact_top L hL)

private theorem projector_eigen (v : V) :
    atCharacter π L ξ a (projector L ξ a hπ hL hξ v) := by
  intro k
  exact average_eigen (U := L.toSubgroup) (χ := ξ) (conjugate_smooth a hπ) hξ ⊤
    (compact_top L hL) v k (by trivial)

private theorem projector_fixes (v : V) (hv : atCharacter π L ξ a v) :
    projector L ξ a hπ hL hξ v = v := by
  exact average_fixes (U := L.toSubgroup) (χ := ξ) (conjugate_smooth a hπ) hξ ⊤
    (compact_top L hL) v fun k _ => hv k

private theorem projector_translate (k : L) (v : V) :
    projector L ξ a hπ hL hξ (π (a * k.val * a⁻¹) v) =
      (ξ k : ℂ) • projector L ξ a hπ hL hξ v := by
  exact average_translate (U := L.toSubgroup) (χ := ξ) (conjugate_smooth a hπ) hξ ⊤
    (compact_top L hL) k (by trivial) v

end Projector

variable {K : ℕ → OpenSubgroup G} {η : ∀ n, K n →* ℂˣ} {t : ℕ → G}
  (F : RodierFiltration U χ K η t)
  (hπ : IsSmooth π) (hχ : IsOpen (χ.ker : Set U))
  (hK : ∀ n, IsCompact (K n : Set G)) (hη : ∀ n, IsOpen ((η n).ker : Set (K n)))

private abbrev avg (n : ℕ) := characterAverage hπ hχ (F.P n) (F.compact n)

private theorem eventually_parts :
    ∀ᶠ n in atTop, ∀ v : V, atCharacter π (K n) (η n) (t n) v →
      (∀ u ∈ F.P n, π u.val v = (χ u : ℂ) • v) ∧ (∀ b ∈ F.B n, π b v = v) := by
  filter_upwards [F.positive, F.opposite] with n hp ho v hv
  constructor
  · intro u hu
    obtain ⟨k, hk, he⟩ := hp u hu
    rw [← hk, ← he]
    exact hv k
  · intro b hb
    obtain ⟨k, hk, he⟩ := ho b hb
    rw [← hk, hv k, he, Units.val_one, one_smul]

include hK hη in
/-- On a vector fixed by the opposite part, the two twisted orbits coincide. -/
private theorem eventually_project :
    ∀ᶠ n in atTop, ∀ v : V, (∀ b ∈ F.B n, π b v = v) →
      atCharacter π (K n) (η n) (t n) (F.avg hπ hχ n v) := by
  filter_upwards [F.positive, F.factors] with n hp hf v hv
  have he : F.avg hπ hχ n v = projector (K n) (η n) (t n) hπ (hK n) (hη n) v := by
    unfold avg projector
    rw [characterAverage_eq_orbitMean, characterAverage_eq_orbitMean]
    suffices horbit : orbit ((twistedRestriction π U χ).comp (F.P n).toSubgroup.subtype) v =
        orbit ((twistedRestriction (π.comp (MulAut.conj (t n)).toMonoidHom)
          (K n).toSubgroup (η n)).comp (⊤ : OpenSubgroup (K n).toSubgroup).toSubgroup.subtype) v by
      unfold orbitMean
      rw [horbit]
    ext w
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨k, hk, he⟩ := hp u.val u.property
      refine ⟨⟨k, by trivial⟩, ?_⟩
      change twistedRestriction (π.comp (MulAut.conj (t n)).toMonoidHom) (K n).toSubgroup
        (η n) k v = twistedRestriction π U χ u.val v
      rw [twistedRestriction_apply, twistedRestriction_apply, he]
      change _ • π (t n * k.val * (t n)⁻¹) v = _
      rw [hk]
    · rintro ⟨k, rfl⟩
      obtain ⟨u, hu, b, hb, hk, he⟩ := hf k.val
      refine ⟨⟨u, hu⟩, ?_⟩
      change twistedRestriction π U χ u v =
        twistedRestriction (π.comp (MulAut.conj (t n)).toMonoidHom) (K n).toSubgroup
          (η n) k.val v
      rw [twistedRestriction_apply, twistedRestriction_apply, he]
      change _ = _ • π (t n * k.val.val * (t n)⁻¹) v
      rw [hk, mul_apply, hv b hb]
  rw [he]
  exact projector_eigen _ _ _ _ _ _ v

include hK hη in
/-- A translate from the new part cannot survive the old projection because it
would have to transform by two distinct scalars. -/
private theorem eventually_detect :
    ∀ᶠ n in atTop, ∀ v : V, atCharacter π (K n) (η n) (t n) v →
      F.avg hπ hχ (n + 1) v = 0 → v = 0 := by
  filter_upwards [F.separates, F.eventually_parts (π := π)] with n hsep hparts v hv hz
  let E := projector (K n) (η n) (t n) hπ (hK n) (hη n)
  refine zero_of_average_eq_zero hπ hχ (F.P (n + 1)) (F.compact _) E v
    (projector_fixes _ _ _ _ _ _ v hv) ?_ hz
  intro u hu hne
  obtain ⟨k, l, hkl, hd⟩ := hsep u hu (fun h => hne ((hparts v hv).1 u h))
  have he : (η n k : ℂ) • E (π u.val v) = (η n l : ℂ) • E (π u.val v) := by
    calc
      _ = E (π (t n * k.val * (t n)⁻¹) (π u.val v)) :=
        (projector_translate _ _ _ _ _ _ k _).symm
      _ = _ := by rw [← mul_apply, hkl, mul_apply, hv l, map_smul, map_smul]
  by_contra h
  exact hd (Units.ext (smul_left_injective ℂ h he))

include F hπ hχ hK hη in
/-- Once all the hypotheses hold, a compact character vector cannot be a
nonzero Whittaker relation. -/
private theorem eventually_trivial_kernel :
    ∀ᶠ n in atTop, ∀ v : V, atCharacter π (K n) (η n) (t n) v →
      v ∈ relations π U χ → v = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((F.eventually_parts (π := π)).and
    ((F.eventually_project hπ hχ hK hη).and (F.eventually_detect hπ hχ hK hη)))
  filter_upwards [eventually_ge_atTop N] with n hn v hv hr
  have hstep (m : ℕ) (hm : n ≤ m) :
      atCharacter π (K m) (η m) (t m) (F.avg hπ hχ m v) ∧
        (F.avg hπ hχ m v = 0 → v = 0) := by
    induction m, hm using Nat.le_induction with
    | base =>
      have he : F.avg hπ hχ n v = v :=
        average_fixes hπ hχ _ _ v (((hN n hn).1 v hv).1)
      rw [he]
      exact ⟨hv, id⟩
    | succ m hm ih =>
      obtain ⟨hparts, _, hdet⟩ := hN m (hn.trans hm)
      have hproj := (hN (m + 1) (hn.trans (Nat.le_succ_of_le hm))).2.1
      have habs : F.avg hπ hχ (m + 1) (F.avg hπ hχ m v) = F.avg hπ hχ (m + 1) v :=
        average_absorbs hπ hχ _ _ _ _ (F.grows (Nat.le_succ m)) v
      rw [← habs]
      refine ⟨hproj _ (fun b hb => ?_), fun hz => ih.2 (hdet _ ih.1 hz)⟩
      exact (hparts _ ih.1).2 b (F.shrinks (Nat.le_succ m) hb)
  obtain ⟨m, hm⟩ := eventually_characterAverage_eq_zero hπ hχ F.P F.compact F.grows F.exhausts hr
  exact (hstep (max n m) (le_max_left _ _)).2 (hm _ (le_max_right _ _))

variable (S : ℕ → Submodule ℂ V)
  (hS : ∀ n v, v ∈ S n ↔ ∀ k : K n, π k.val v = (η n k : ℂ) • v)

private def toCoinvariants (π : Representation ℂ G V) (U : Subgroup G) (χ : U →* ℂˣ)
    (t : ℕ → G) (S : ℕ → Submodule ℂ V) (n : ℕ) :
    S n →ₗ[ℂ] Coinvariants π U χ :=
  (Jacquet.Localization.mk π U χ).comp ((π (t n)).comp (S n).subtype)

include F hπ hχ hK hη hS in
private theorem eventually_injective :
    ∀ᶠ n in atTop, Function.Injective (toCoinvariants π U χ t S n) := by
  filter_upwards [F.eventually_trivial_kernel hπ hχ hK hη] with n hker
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro v hv
  change Jacquet.Localization.mk π U χ (π (t n) v.val) = 0 at hv
  have he := (atCharacter_translate π (K n) (η n) (t n) v.val).2 ((hS n v.val).1 v.property)
  have hz := hker _ he ((mk_eq_zero _ _ _ _).1 hv)
  have h := congrArg (π (t n)⁻¹) hz
  rw [← mul_apply, inv_mul_cancel, map_one, Module.End.one_apply, map_zero] at h
  exact Subtype.ext h

include F hπ hχ hK hη hS in
private theorem eventually_mem_range (x : Coinvariants π U χ) :
    ∀ᶠ n in atTop, x ∈ LinearMap.range (toCoinvariants π U χ t S n) := by
  obtain ⟨v, rfl⟩ := mk_surjective π U χ x
  obtain ⟨H, hH⟩ := hπ v
  filter_upwards [F.contracts H H.mem_nhds_one, F.eventually_project hπ hχ hK hη]
    with n hB hp
  let w := F.avg hπ hχ n v
  have hw : atCharacter π (K n) (η n) (t n) w := hp v fun b hb => hH ⟨b, hB hb⟩
  have hs : π (t n)⁻¹ w ∈ S n := by
    rw [hS, ← atCharacter_translate π (K n) (η n) (t n), undo]
    exact hw
  refine ⟨⟨_, hs⟩, ?_⟩
  change Jacquet.Localization.mk π U χ (π (t n) (π (t n)⁻¹ w)) = _
  rw [undo]
  exact ((mk_eq_iff _ _ _ _ _).2 (sub_characterAverage_mem hπ hχ _ _ v)).symm

include F hπ hχ hK hη hS in
private theorem eventually_surjective (hd : FiniteDimensional ℂ (functionals U χ π)) :
    ∀ᶠ n in atTop, Function.Surjective (toCoinvariants π U χ t S n) := by
  let : FiniteDimensional ℂ (Module.Dual ℂ (Coinvariants π U χ)) :=
    (functionalsLocalizationDualEquiv U χ π).finiteDimensional
  let : FiniteDimensional ℂ (Coinvariants π U χ) :=
    FiniteDimensional.of_injective (Module.Dual.eval ℂ _) (Module.Free.chooseBasis ℂ _).eval_injective
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℂ) (M := Coinvariants π U χ)
  have h : ∀ᶠ n in atTop, ∀ x ∈ (s : Set (Coinvariants π U χ)),
      x ∈ LinearMap.range (toCoinvariants π U χ t S n) :=
    (eventually_all_finite s.finite_toSet).2 fun x _ => F.eventually_mem_range hπ hχ hK hη S hS x
  filter_upwards [h] with n hn
  rw [← LinearMap.range_eq_top, eq_top_iff, ← hs]
  exact Submodule.span_le.mpr (fun x hx => hn x hx)

end RodierFiltration

/-- Eventual restriction identifies Whittaker functionals with the dual of the
compact character space after translation. -/
theorem rodierRestriction : RodierRestrictionStatement.{g, r} := by
  intro G _ _ _ V _ _ U χ K η t π S hχ hK hη hF hπ hd hS
  obtain ⟨F⟩ := hF
  filter_upwards [F.eventually_injective hπ hχ hK hη S hS,
    F.eventually_surjective hπ hχ hK hη S hS hd] with n hinj hsurj
  let e := LinearEquiv.ofBijective (RodierFiltration.toCoinvariants π U χ t S n) ⟨hinj, hsurj⟩
  exact ((functionalsLocalizationDualEquiv U χ π).trans e.dualMap).bijective

end Langlands.Endoscopy.Outer
