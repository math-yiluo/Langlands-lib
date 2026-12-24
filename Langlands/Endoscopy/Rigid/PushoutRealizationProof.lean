import Langlands.Endoscopy.Rigid.IsocrystalStatement
import Langlands.Endoscopy.Rigid.DExtensionCoordinate
import Langlands.Endoscopy.Rigid.GerbeUniqueness
import Langlands.Endoscopy.Rigid.LevelCoboundary
import Langlands.Endoscopy.Rigid.LevelCocycles
import Langlands.Endoscopy.Rigid.CanonicalExtension.Invariants
import Mathlib.Algebra.Category.Grp.Injective

/-! # The push-out of the canonical rigid extension along `phiToD` -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

namespace PushoutRealization

/-- A homomorphism with divisible kernel admits a multiplicative choice of representatives
on its image. Projecting off the kernel makes the representative depend only on the image. -/
private theorem project {A B : Type*} [CommGroup A] [CommGroup B] (δ : A →* B)
    (hdiv : ∀ n : ℕ, n ≠ 0 → ∀ x : δ.ker, ∃ y : δ.ker, y ^ n = x) :
    ∃ p : A →* A, (∀ a, δ (p a) = δ a) ∧ ∀ a b, δ a = δ b → p a = p b := by
  let : DivisibleBy (Additive δ.ker) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} hn x => by
    obtain ⟨y, hy⟩ := hdiv n hn x.toMul
    exact ⟨Additive.ofMul y, congrArg Additive.ofMul hy⟩
  let : DivisibleBy (Additive δ.ker) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  obtain ⟨r, hr⟩ := (Module.Baer.of_divisible (Additive δ.ker)).extension_property_addMonoidHom
    δ.ker.subtype.toAdditive Subtype.val_injective (AddMonoidHom.id _)
  let R : A →* δ.ker := MonoidHom.toAdditive.symm r
  have hR (x : δ.ker) : R x.val = x :=
    congrArg Additive.toMul (DFunLike.congr_fun hr (Additive.ofMul x))
  let p := (MonoidHom.id A) / δ.ker.subtype.comp R
  refine ⟨p, fun a => ?_, fun a b h => ?_⟩
  · change δ (a / (R a).val) = δ a
    rw [map_div, show δ (R a).val = 1 from (R a).property, div_one]
  · rw [← div_eq_one, ← map_div]
    let x : δ.ker := ⟨a / b, by rw [MonoidHom.mem_ker, map_div, h, div_self']⟩
    change x.val / (R x.val).val = 1
    rw [hR, div_self']

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

/-- Locally constant unit cochains mapping to a given coboundary can be chosen compatibly
with all power maps. Hilbert 90 makes the kernel a quotient of `Kˣ`. -/
private theorem lift [IsSepClosed K] [CharZero K]
    (c : Gal(K/F) → Gal(K/F) → DPoints F K)
    (hc : ∀ N, IsTwoCoboundary fun σ τ => (c σ τ).val N) :
    ∃ b : Gal(K/F) → DPoints F K, Continuous b ∧ ∀ σ τ,
      c σ τ = dAction σ (b τ) * (b (σ * τ))⁻¹ * b σ := by
  let δ : LocallyConstant Gal(K/F) Kˣ →* (Gal(K/F) → Gal(K/F) → Kˣ) :=
    { toFun := fun b σ τ => σ • b τ * (b (σ * τ))⁻¹ * b σ
      map_one' := by funext σ τ; simp
      map_mul' := by
        intro a b
        funext σ τ
        simp only [LocallyConstant.mul_apply, Pi.mul_apply, smul_mul', mul_inv]
        ac_rfl }
  have hdiv (n : ℕ) (hn : n ≠ 0) (x : δ.ker) : ∃ y : δ.ker, y ^ n = x := by
    obtain ⟨a, ha⟩ := exists_eq_of_crossedHom x.val x.val.isLocallyConstant (by
      intro σ τ
      have he := congrFun (congrFun (show δ x.val = 1 from x.property) σ) τ
      change σ • x.val τ * (x.val (σ * τ))⁻¹ * x.val σ = 1 at he
      change x.val (σ * τ) = x.val σ * σ • x.val τ
      symm
      rw [← mul_inv_eq_one, mul_assoc, mul_comm (x.val σ)]
      exact he)
    obtain ⟨z, hz⟩ := exists_units_pow_eq a (Nat.pos_of_ne_zero hn)
    let y : LocallyConstant Gal(K/F) Kˣ :=
      ⟨fun σ => σ • z * z⁻¹, (isLocallyConstant_units_map z).mul (IsLocallyConstant.const _)⟩
    have hy : y ∈ δ.ker := by
      rw [MonoidHom.mem_ker]
      funext σ τ
      change σ • (τ • z * z⁻¹) * ((σ * τ) • z * z⁻¹)⁻¹ * (σ • z * z⁻¹) = 1
      rw [smul_mul', smul_inv', ← mul_smul]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_one]
      abel
    refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
    ext σ : 1
    change (Units.map (σ : K →* K) z * z⁻¹) ^ n = x.val σ
    rw [mul_pow, inv_pow, ← map_pow, hz, ha]
  obtain ⟨p, hp, hker⟩ := project δ hdiv
  have he (N : OpenNormalSubgroup Gal(K/F)) : ∃ x, δ x = fun σ τ => (c σ τ).val N := by
    obtain ⟨b, hb, hcb⟩ := hc N
    exact ⟨⟨b, hb⟩, funext fun σ => funext fun τ => (hcb σ τ).symm⟩
  choose x hx using he
  have hpow (N N' : OpenNormalSubgroup Gal(K/F)) (h : (N' : Subgroup Gal(K/F)) ≤ N) :
      p (x N') ^ (N' : Subgroup Gal(K/F)).relIndex N = p (x N) := by
    rw [← map_pow]
    apply hker
    rw [map_pow, hx, hx]
    exact funext fun σ => funext fun τ => (c σ τ).property N N' h
  refine ⟨fun σ => ⟨fun N => p (x N) σ, fun N N' h =>
    DFunLike.congr_fun (hpow N N' h) σ⟩, ?_, fun σ τ => Subtype.ext (funext fun N => ?_)⟩
  · let _ : TopologicalSpace Kˣ := ⊥
    exact continuous_induced_rng.2 (continuous_pi fun N => (p (x N)).continuous)
  · exact congrFun (congrFun ((hp (x N)).trans (hx N)).symm σ) τ

/-- Detect scalar coboundaries directly in the locally constant cochain model. -/
private theorem scalar (inv : cohomology (unitsModule F K) 2 ≃+ RationalModIntegers)
    {c : Gal(K/F) → Gal(K/F) → Kˣ} (hc : HasInvariant inv c 0) : IsTwoCoboundary c := by
  obtain ⟨z, hz, hzero⟩ := hc
  have he : cohomologyπ (unitsModule F K) 2 z = 0 :=
    inv.injective (hzero.trans (map_zero inv).symm)
  obtain ⟨b, hb, hcb⟩ := (cohomologyπ_two_eq_zero_iff _ _).mp he
  refine ⟨fun σ => Additive.toMul (α := Kˣ) (b σ), hb.comp _, fun σ τ => ?_⟩
  have h := hcb σ τ
  change cocycleFunction (unitsModule F K) z ![σ, τ] = _ at h
  rw [hz] at h
  let b' : Gal(K/F) → Additive Kˣ := b
  change Additive.ofMul (c σ τ) = Additive.ofMul (σ • (b' τ).toMul) - b' (σ * τ) + b' σ at h
  rw [sub_eq_add_neg] at h
  exact congrArg Additive.toMul h

private theorem continuous_phi : Continuous (phiToD : U F K → DPoints F K) := by
  let _ : TopologicalSpace Kˣ := ⊥
  refine continuous_induced_rng.2 (continuous_pi fun N => ?_)
  exact (continuous_of_discreteTopology (f := fun x : LevelU (Level.ofSubgroup N) =>
    (levelCharacter _ 1 (Level.ofSubgroup_dvd N) x)⁻¹)).comp (continuous_levelProj _)

private theorem phi_action (σ : Gal(K/F)) (x : U F K) :
    phiToD (σ • x) = dAction σ (phiToD x) := by
  apply Subtype.ext
  funext N
  let i := Level.ofSubgroup N
  let χ := levelCharacter i 1 (Level.ofSubgroup_dvd N)
  change (χ (σ • levelProj i x))⁻¹ = σ • (χ (levelProj i x))⁻¹
  rw [smul_inv', levelCharacter_smul]

variable {W : UExtension F K} {E : DExtension F K} {t : Gal(K/F) → E.carrier}

omit [IsGalois F K] in
private theorem mul_section (ht : ∀ σ, E.proj (t σ) = σ)
    {η : Gal(K/F) → Gal(K/F) → DPoints F K}
    (hη : ∀ σ τ, t σ * t τ = E.incl (η σ τ) * t (σ * τ))
    (x y : DPoints F K) (σ τ : Gal(K/F)) :
    E.incl x * t σ * (E.incl y * t τ) = E.incl (x * dAction σ y * η σ τ) * t (σ * τ) := by
  have h : t σ * E.incl y = E.incl (dAction σ y) * t σ := by
    have he := E.conj_incl (t σ) y
    rw [ht] at he
    rw [← he, inv_mul_cancel_right]
  rw [mul_assoc, ← mul_assoc (t σ), h, mul_assoc (E.incl _), hη]
  simp only [map_mul, mul_assoc]

/-- Transport in section coordinates, including the case of unnormalized sections. -/
private theorem transport {s : Gal(K/F) → W.carrier} {ξ : Gal(K/F) → Gal(K/F) → U F K}
    (hs : Continuous s) (hps : ∀ σ, W.proj (s σ) = σ)
    (hξ : ∀ σ τ, W.incl (ξ σ τ) = s σ * s τ * (s (σ * τ))⁻¹)
    (ht : Continuous t) (hpt : ∀ σ, E.proj (t σ) = σ)
    (hη : ∀ σ τ, t σ * t τ = E.incl (phiToD (ξ σ τ)) * t (σ * τ)) :
    ∃ f : W.carrier →* E.carrier, IsPushoutMap W E f := by
  let f (w : W.carrier) := E.incl (phiToD (UExtension.coord s w)) * t (W.proj w)
  have hf (x : U F K) (σ : Gal(K/F)) : f (W.incl x * s σ) = E.incl (phiToD x) * t σ := by
    unfold f
    rw [UExtension.coord_incl_mul hps, UExtension.proj_incl_mul hps]
  have hm (v w : W.carrier) : f (v * w) = f v * f w := by
    conv_lhs =>
      rw [← UExtension.incl_coord_mul hps v, ← UExtension.incl_coord_mul hps w,
        UExtension.incl_mul_section_mul hps hξ, hf, map_mul phiToD, map_mul phiToD, phi_action]
    exact (mul_section hpt (η := fun σ τ => phiToD (ξ σ τ)) hη _ _ _ _).symm
  refine ⟨MonoidHom.mk' f hm, ?_, fun x => ?_, fun w => ?_⟩
  · exact (E.continuous_incl.comp (continuous_phi.comp (UExtension.continuous_coord hps hs))).mul
      (ht.comp W.continuous_proj)
  · change f (W.incl x) = _
    apply mul_right_cancel (b := f (s 1))
    rw [← hm, hf]
    have h1 := hf 1 1
    rw [map_one, one_mul, map_one, map_one, one_mul] at h1
    rw [h1]
  · change E.proj (E.incl _ * t (W.proj w)) = _
    rw [map_mul, E.proj_incl, one_mul, hpt]

end PushoutRealization

open PushoutRealization in
/-- Kaletha, *Rigid inner forms vs isocrystals*, §3.3, diagram (3.13). -/
theorem pushoutRealization : PushoutRealizationStatement.{u} := by
  intro F K _ _ _ _ _ _ _ _ W hW E hE
  obtain ⟨s, ξ, hs, hps, hξ, hw⟩ := hW
  obtain ⟨t, η, ht, hpt, hη, he⟩ := hE
  let c (σ τ : Gal(K/F)) := phiToD (ξ σ τ) * (η σ τ)⁻¹
  have hc (N : OpenNormalSubgroup Gal(K/F)) : IsTwoCoboundary fun σ τ => (c σ τ).val N := by
    let inv := Local.invariant F K
    have hw' := hw (Level.ofSubgroup N) 1 (Level.ofSubgroup_dvd N)
    have hp := hw'.inv' (map_add inv)
    rw [neg_neg, Nat.cast_one] at hp
    have h := hp.mul (map_add inv) ((he N).inv' (map_add inv))
    change HasInvariant inv (fun σ τ => (c σ τ).val N)
      (rationalClass (1 / ((N : Subgroup Gal(K/F)).index : ℚ)) +
        -rationalClass (1 / ((N : Subgroup Gal(K/F)).index : ℚ))) at h
    rw [add_neg_cancel] at h
    exact scalar inv h
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsSepClosed K := IsSepClosure.sep_closed F
  obtain ⟨b, hb, hcb⟩ := lift c hc
  refine transport hs hps hξ (t := fun σ => E.incl (b σ) * t σ)
    ((E.continuous_incl.comp hb).mul ht) (fun σ => ?_) (fun σ τ => ?_)
  · rw [map_mul, E.proj_incl, one_mul, hpt]
  · have htη (g h : Gal(K/F)) : t g * t h = E.incl (η g h) * t (g * h) := by
      rw [hη, inv_mul_cancel_right]
    have h : b σ * dAction σ (b τ) * η σ τ = phiToD (ξ σ τ) * b (σ * τ) := by
      have h' := hcb σ τ
      unfold c at h'
      rw [mul_inv_eq_iff_eq_mul] at h'
      rw [h']
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel
    rw [mul_section hpt htη, h, map_mul, mul_assoc]

end Langlands.Endoscopy.Rigid
