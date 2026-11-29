import Langlands.Correspondence.Laumon.TameRootsTopology
import Langlands.Correspondence.Laumon.TameUniformizer
import Langlands.Weil.Local.SepClosedTopology

/-! # The tame quotient from the henselian completion comparisons -/

noncomputable section

universe u

open Langlands.LocalGalois.SepClosed Langlands.Weil.Local.SepClosed Langlands.Ramification.Local

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

variable (k : Type u) [Field k]

private abbrev Galois := Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k)

local notation "Index" => TameIndex (ringChar k)
local notation "Ω" => endGenericClosure k
local notation "t" => algebraMap (endField k) (endGenericClosure k)
  ((endUniformizer k FourierEnd.zero : endRing k) : endField k)

private theorem root_ne_zero {n : ℕ} {x : Ω} (hn : 0 < n) (hx : x ^ n = t) : x ≠ 0 := by
  intro h
  subst x
  exact endUniformizer_image_ne_zero k ((zero_pow hn.ne').symm.trans hx).symm

private theorem map_root (g : Gal(Ω/endField k)) {n : ℕ} {x : Ω} (hx : x ^ n = t) :
    (g x) ^ n = t := by
  rw [← map_pow, hx, AlgEquiv.commutes]

private theorem ratio_pow_eq_one {n : ℕ} {x y : Ω} (hx : x ^ n = t) (hy : y ^ n = t) :
    (x / y) ^ n = 1 := by
  rw [div_pow, hx, hy, div_self (endUniformizer_image_ne_zero k)]

private def uniformizerRoot (n : Index) : Ω :=
  (exists_endUniformizer_root k n.property.1 n.property.2).choose

private theorem uniformizerRoot_pow (n : Index) : uniformizerRoot k n ^ n.val = t :=
  (exists_endUniformizer_root k n.property.1 n.property.2).choose_spec

private def constantUnitEmbedding : (endConstants k)ˣ →* Ω :=
  (endConstants k).subtype.toMonoidHom.comp (Units.coeHom (endConstants k))

private theorem constantUnitEmbedding_injective : Function.Injective (constantUnitEmbedding k) :=
  Subtype.val_injective.comp Units.val_injective

private def tameUnit (g : Galois k) (n : Index) : (endConstants k)ˣ := by
  let r := uniformizerRoot k n
  have hr : r ^ n.val = t := uniformizerRoot_pow k n
  let z : endConstants k := ⟨completionRestriction k g r / r,
    endConstants_mem_of_pow_eq_one k n.property.1
      (ratio_pow_eq_one k (map_root k (completionRestriction k g) hr) hr)⟩
  exact Units.mk0 z (fun hz => div_ne_zero
    ((map_ne_zero (completionRestriction k g)).mpr (root_ne_zero k n.property.1 hr))
    (root_ne_zero k n.property.1 hr) (congrArg Subtype.val hz))

private theorem tameUnit_value (g : Galois k) (n : Index) :
    constantUnitEmbedding k (tameUnit k g n) =
      completionRestriction k g (uniformizerRoot k n) / uniformizerRoot k n := rfl

variable [Finite k]

private abbrev Inertia := absoluteInertia (LaurentSeries k) (SeparableClosure (LaurentSeries k))

private theorem restriction_mem_fixing (hRam : HenselianCompletionRamificationStatement.{u})
    (σ : Inertia k) : completionRestriction k σ ∈ (endUnramifiedField k).fixingSubgroup := by
  rw [← (hRam k).1]
  exact Subgroup.mem_map.mpr ⟨σ, σ.property, rfl⟩

private theorem restriction_fixes_constant (hRam : HenselianCompletionRamificationStatement.{u})
    (σ : Inertia k) {z : Ω} (hz : z ∈ endConstants k) : completionRestriction k σ z = z :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).mp (restriction_mem_fixing k hRam σ) z
    (IntermediateField.subset_adjoin _ _ hz)

private theorem tameUnit_action (hRam : HenselianCompletionRamificationStatement.{u})
    (σ : Inertia k) (n : Index) (x : Ω) (hx : x ^ n.val = t) :
    completionRestriction k σ x = constantUnitEmbedding k (tameUnit k σ n) * x := by
  let r := uniformizerRoot k n
  have hr : r ^ n.val = t := uniformizerRoot_pow k n
  have hr₀ : r ≠ 0 := root_ne_zero k n.property.1 hr
  have hfix := restriction_fixes_constant k hRam σ
    (endConstants_mem_of_pow_eq_one k n.property.1 (ratio_pow_eq_one k hx hr))
  calc
    completionRestriction k σ x =
        completionRestriction k σ (x / r) * completionRestriction k σ r := by
      rw [← map_mul, div_mul_cancel₀ _ hr₀]
    _ = (x / r) * completionRestriction k σ r := by rw [hfix]
    _ = constantUnitEmbedding k (tameUnit k σ n) * x := by
      rw [tameUnit_value]
      change (x / r) * completionRestriction k σ r = (completionRestriction k σ r / r) * x
      ring

set_option maxHeartbeats 600000 in
private def tameCoordinate (hRam : HenselianCompletionRamificationStatement.{u}) (n : Index) :
    Inertia k →* (endConstants k)ˣ where
  toFun σ := tameUnit k σ n
  map_one' := by
    apply constantUnitEmbedding_injective k
    rw [map_one]
    change constantUnitEmbedding k (tameUnit k (1 : Galois k) n) = 1
    rw [tameUnit_value, map_one, AlgEquiv.one_apply,
      div_self (root_ne_zero k n.property.1 (uniformizerRoot_pow k n))]
  map_mul' σ τ := by
    apply constantUnitEmbedding_injective k
    rw [map_mul (constantUnitEmbedding k)]
    let r := uniformizerRoot k n
    have hr : r ^ n.val = t := uniformizerRoot_pow k n
    have hr₀ : r ≠ 0 := root_ne_zero k n.property.1 hr
    change constantUnitEmbedding k (tameUnit k ((σ : Galois k) * τ) n) = _
    rw [tameUnit_value, map_mul, AlgEquiv.mul_apply]
    change completionRestriction k σ (completionRestriction k τ r) / r = _
    rw [tameUnit_action k hRam σ n _ (map_root k (completionRestriction k τ) hr),
      tameUnit_action k hRam τ n r hr, ← mul_assoc, mul_div_cancel_right₀ _ hr₀]

private theorem tameUnit_compat (hRam : HenselianCompletionRamificationStatement.{u})
    (σ : Inertia k) (n m : Index) (h : n.val ∣ m.val) :
    tameUnit k σ m ^ (m.val / n.val) = tameUnit k σ n := by
  let r := uniformizerRoot k m
  have hr : r ^ m.val = t := uniformizerRoot_pow k m
  have hrn : (r ^ (m.val / n.val)) ^ n.val = t := by rw [← pow_mul, Nat.div_mul_cancel h, hr]
  have hid := congrArg (fun x : Ω => x ^ (m.val / n.val)) (tameUnit_action k hRam σ m r hr)
  change completionRestriction k σ r ^ (m.val / n.val) =
    (constantUnitEmbedding k (tameUnit k σ m) * r) ^ (m.val / n.val) at hid
  rw [← map_pow, mul_pow] at hid
  apply constantUnitEmbedding_injective k
  rw [map_pow]
  exact mul_right_cancel₀ (root_ne_zero k n.property.1 hrn)
    (hid.symm.trans (tameUnit_action k hRam σ n _ hrn))

private def tameCharacter (hRam : HenselianCompletionRamificationStatement.{u}) :
    Inertia k →* TameRoots (endConstants k) (ringChar k) :=
  (MonoidHom.pi (tameCoordinate k hRam)).codRestrict (tameRootsSubgroup _ _) (fun σ => by
    refine ⟨fun n => ?_, fun n m h => tameUnit_compat k hRam σ n m h⟩
    change tameUnit k σ n ^ n.val = 1
    apply constantUnitEmbedding_injective k
    rw [map_pow, map_one, tameUnit_value]
    exact ratio_pow_eq_one k (map_root k (completionRestriction k σ) (uniformizerRoot_pow k n))
      (uniformizerRoot_pow k n))

private theorem tameCharacter_action (hRam : HenselianCompletionRamificationStatement.{u})
    (σ : Inertia k) (n : Index) (x : Ω) (hx : x ^ n.val = t) :
    completionRestriction k σ x = ((tameCharacter k hRam σ).component n : Ω) * x :=
  tameUnit_action k hRam σ n x hx

private theorem tameCharacter_continuous (hGal : HenselianCompletionGaloisStatement.{u})
    (hRam : HenselianCompletionRamificationStatement.{u}) : Continuous (tameCharacter k hRam) := by
  apply (TameRoots.continuous_iff_unitComponent _).mpr
  intro n
  let : TopologicalSpace (endConstants k)ˣ := ⊥
  let : DiscreteTopology (endConstants k)ˣ := ⟨rfl⟩
  let : Algebra.IsSeparable (endField k) Ω := IsSepClosure.separable
  let : Algebra.IsIntegral (endField k) Ω := ⟨Algebra.IsSeparable.isIntegral (endField k)⟩
  change Continuous (tameCoordinate k hRam n)
  let r := uniformizerRoot k n
  have hr := root_ne_zero k n.property.1 (uniformizerRoot_pow k n)
  have hopen : IsOpen ((tameCoordinate k hRam n).ker : Set (Inertia k)) := by
    let f : Inertia k → Gal(Ω/endField k) := fun σ => completionRestriction k σ
    have hf : Continuous f := (hGal k).continuous.comp continuous_subtype_val
    convert (stabilizer_isOpen_of_isIntegral r).preimage hf using 1
    ext σ
    change tameUnit k σ n = 1 ↔ completionRestriction k σ r = r
    rw [← (constantUnitEmbedding_injective k).eq_iff, map_one, tameUnit_value,
      div_eq_one_iff_eq hr]
  apply continuous_of_continuousAt_one (tameCoordinate k hRam n)
  rw [ContinuousAt, map_one, nhds_discrete ((endConstants k)ˣ), Filter.tendsto_pure]
  exact hopen.mem_nhds ((tameCoordinate k hRam n).ker.one_mem)

private theorem tameCharacter_surjective (hGal : HenselianCompletionGaloisStatement.{u})
    (hRam : HenselianCompletionRamificationStatement.{u}) :
    Function.Surjective (tameCharacter k hRam) := by
  apply TameRoots.surjective_of_unitComponents (CharP.char_is_prime k (ringChar k))
    (tameCharacter_continuous k hGal hRam)
  intro n ζ hζ
  let r := uniformizerRoot k n
  have hr : r ^ n.val = t := uniformizerRoot_pow k n
  have hy : (constantUnitEmbedding k ζ * r) ^ n.val = t := by
    rw [mul_pow, ← map_pow, hζ, map_one, one_mul, hr]
  obtain ⟨g, hg, hgr⟩ := endUniformizer_roots_conjugate k n.property.1.ne' hr hy
  rw [← (hRam k).1] at hg
  obtain ⟨σ, hσ, hσg⟩ := Subgroup.mem_map.mp hg
  refine ⟨⟨σ, hσ⟩, ?_⟩
  change tameUnit k σ n = ζ
  apply constantUnitEmbedding_injective k
  rw [tameUnit_value, hσg, hgr, mul_div_cancel_right₀ _ (root_ne_zero k n.property.1 hr)]

private abbrev Wild := localWildInertia (LaurentSeries k) (SeparableClosure (LaurentSeries k))

private theorem tameCharacter_ker (hGal : HenselianCompletionGaloisStatement.{u})
    (hRam : HenselianCompletionRamificationStatement.{u}) :
    (tameCharacter k hRam).ker = (Wild k).subgroupOf (Inertia k) := by
  ext σ
  change tameCharacter k hRam σ = 1 ↔ (σ : Galois k) ∈ Wild k
  have hwild :
      (σ : Galois k) ∈ Wild k ↔ completionRestriction k σ ∈
        (Wild k).map (completionRestriction k) := by
    constructor
    · intro h
      exact Subgroup.mem_map.mpr ⟨σ, h, rfl⟩
    · intro h
      obtain ⟨g, hg, hEq⟩ := Subgroup.mem_map.mp h
      simpa only [(hGal k).injective hEq] using hg
  rw [hwild, (hRam k).2.2.2.1, and_iff_right (restriction_mem_fixing k hRam σ)]
  constructor
  · intro h N hN x hx
    have hN₀ : 0 < N := Nat.pos_of_ne_zero fun h0 => hN (h0 ▸ dvd_zero _)
    let n : Index := ⟨N, hN₀, hN⟩
    simpa only [h, show ((1 : TameRoots (endConstants k) (ringChar k)).component n : Ω) = 1
      from rfl, one_mul] using tameCharacter_action k hRam σ n x hx
  · intro h
    apply TameRoots.ext
    intro n
    change tameUnit k σ n = 1
    apply constantUnitEmbedding_injective k
    rw [tameUnit_value, map_one, h _ n.property.2 _ (uniformizerRoot_pow k n),
      div_self (root_ne_zero k n.property.1 (uniformizerRoot_pow k n))]

private theorem tameCharacter_conj (hRam : HenselianCompletionRamificationStatement.{u})
    (g : Galois k) (σ τ : Inertia k) (h : (τ : Galois k) = g * σ * g⁻¹) (n : Index) :
    ((tameCharacter k hRam τ).component n : Ω) =
      completionRestriction k g ((tameCharacter k hRam σ).component n) := by
  let x := uniformizerRoot k n
  have hx : x ^ n.val = t := uniformizerRoot_pow k n
  have hgx := map_root k (completionRestriction k g) hx
  have hcomm : (τ : Galois k) * g = g * σ := by
    rw [h, mul_assoc (g * (σ : Galois k)) g⁻¹ g, inv_mul_cancel, mul_one]
  have hcommx := congrArg (fun a : Galois k => completionRestriction k a x) hcomm
  simp only [map_mul, AlgEquiv.mul_apply] at hcommx
  apply mul_right_cancel₀ (root_ne_zero k n.property.1 hgx)
  calc
    _ = completionRestriction k τ (completionRestriction k g x) :=
      (tameCharacter_action k hRam τ n _ hgx).symm
    _ = completionRestriction k g (completionRestriction k σ x) := hcommx
    _ = _ := by rw [tameCharacter_action k hRam σ n x hx, map_mul]

private def quotientEquivOfKer {G H : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [T2Space H] (N : Subgroup G) [N.Normal] (f : G →* H)
    (hker : f.ker = N) (hf : Continuous f) (hs : Function.Surjective f) : G ⧸ N ≃ₜ* H := by
  subst N
  let e := QuotientGroup.quotientKerEquivOfSurjective f hs
  have he : Continuous e := (QuotientGroup.isQuotientMap_mk f.ker).continuous_iff.mpr hf
  exact { Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) he with
    map_mul' := e.map_mul }

private theorem quotientEquivOfKer_mk {G H : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [T2Space H] (N : Subgroup G) [N.Normal] (f : G →* H)
    (hker : f.ker = N) (hf : Continuous f) (hs : Function.Surjective f) (g : G) :
    quotientEquivOfKer N f hker hf hs (QuotientGroup.mk g) = f g := by
  subst N
  rfl

private abbrev WeilInertia := localInertia (LaurentSeries k) (SeparableClosure (LaurentSeries k))
private abbrev weilProjection := localProjection (LaurentSeries k) (SeparableClosure (LaurentSeries k))

private def projectInertia : WeilInertia k →* Inertia k :=
  ((weilProjection k).toMonoidHom.comp (WeilInertia k).subtype).codRestrict (Inertia k)
    fun w => localProjection_mem_absoluteInertia _ _ w.property

private theorem projectInertia_surjective : Function.Surjective (projectInertia k) := by
  intro σ
  refine ⟨⟨localInertiaInclusion _ _ σ, localInertiaInclusion_mem _ _ σ⟩, Subtype.ext ?_⟩
  exact localProjection_localInertiaInclusion _ _ σ

private theorem projectInertia_continuous : Continuous (projectInertia k) :=
  ((weilProjection k).continuous.comp continuous_subtype_val).subtype_mk _

private theorem projectInertia_conj
    (g : localWeilGroup (LaurentSeries k) (SeparableClosure (LaurentSeries k)))
    (w w' : WeilInertia k) (h : (w' : localWeilGroup (LaurentSeries k)
      (SeparableClosure (LaurentSeries k))) = g * w * g⁻¹) :
    (projectInertia k w' : Galois k) =
      weilProjection k g * (projectInertia k w : Galois k) * (weilProjection k g)⁻¹ := by
  change weilProjection k w' = weilProjection k g * weilProjection k w * (weilProjection k g)⁻¹
  rw [h, map_mul, map_mul, map_inv]

/-- The completion isomorphism and the ramification comparison give the tame inertia quotient.
On the Weil side the character is obtained by composing with projection to Galois inertia. -/
theorem localTameInertiaQuotient_of_completion
    (hGal : HenselianCompletionGaloisStatement.{u})
    (hRam : HenselianCompletionRamificationStatement.{u}) :
    LocalTameInertiaQuotientStatement.{u} := by
  intro k _ _
  let f := tameCharacter k hRam
  have hf : Continuous f := tameCharacter_continuous k hGal hRam
  have hs : Function.Surjective f := tameCharacter_surjective k hGal hRam
  have hk : f.ker = (Wild k).subgroupOf (Inertia k) := tameCharacter_ker k hGal hRam
  constructor
  · refine ⟨quotientEquivOfKer _ f hk hf hs, ?_, ?_⟩
    · intro σ n x hx
      rw [quotientEquivOfKer_mk]
      exact tameCharacter_action k hRam σ n x hx
    · intro g σ τ h n
      rw [quotientEquivOfKer_mk, quotientEquivOfKer_mk]
      exact tameCharacter_conj k hRam g σ τ h n
  · let : CompactSpace (WeilInertia k) :=
      isCompact_iff_compactSpace.mp (localInertia_isCompact _ _)
    let fw := f.comp (projectInertia k)
    have hfw : Continuous fw := hf.comp (projectInertia_continuous k)
    have hsw : Function.Surjective fw := hs.comp (projectInertia_surjective k)
    have hkw : fw.ker =
        ((Wild k).comap (weilProjection k).toMonoidHom).subgroupOf (WeilInertia k) := by
      ext w
      change projectInertia k w ∈ f.ker ↔ weilProjection k w ∈ Wild k
      rw [hk]
      rfl
    refine ⟨quotientEquivOfKer _ fw hkw hfw hsw, ?_, ?_⟩
    · intro w n x hx
      rw [quotientEquivOfKer_mk]
      exact tameCharacter_action k hRam (projectInertia k w) n x hx
    · intro g w w' h n
      rw [quotientEquivOfKer_mk, quotientEquivOfKer_mk]
      exact tameCharacter_conj k hRam (weilProjection k g) (projectInertia k w)
        (projectInertia k w') (projectInertia_conj k g w w' h) n

end Langlands.Henniart.Laumon
