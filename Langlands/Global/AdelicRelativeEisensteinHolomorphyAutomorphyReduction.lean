import Langlands.Global.AdelicParabolicSliceAutomorphyStatement
import Langlands.Global.AdelicRelativeEisensteinHolomorphyAutomorphyStatement
import Langlands.Global.AdelicRelativeEisensteinImaginaryContinuationReduction
import Langlands.Global.AdelicEisensteinHolomorphicGrowthLift
import Langlands.Global.AdelicEisensteinContinuationProof
import Langlands.Global.AdelicNormalizedNestedLeviAutomorphy
import Langlands.Global.AdelicStandardParabolicIwasawa
import Langlands.Global.EisensteinConstantTerm.Height

/-! # Automorphy of continued relative Eisenstein series, from the slice criterion

This module proves that `ParabolicSliceAutomorphyCriterionStatement` (Mœglin–Waldspurger I.2.17,
"if" direction) implies `RelativeEisensteinHolomorphyAutomorphyStatement`. The normalized slices
of a continued relative Eisenstein series on `M_J` are continued Eisenstein series of `M_J`, hence
automorphic by `eisensteinHolomorphyAutomorphy`. Left invariance under `U_J(𝔸)` and the
relation between right `K`-translates pass from the convergent region to the whole domain of
holomorphy by the identity theorem; continuity, finite level and `K_∞`-finiteness follow from
them and from the slices. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

/-- `ParabolicSliceAutomorphyCriterionStatement` (Mœglin–Waldspurger I.2.17) implies
`RelativeEisensteinHolomorphyAutomorphyStatement`. -/
def RelativeEisensteinHolomorphyAutomorphyReductionStatement : Prop :=
  ParabolicSliceAutomorphyCriterionStatement → RelativeEisensteinHolomorphyAutomorphyStatement

section Helpers

/-- Two scalar functions, meromorphic in linear coordinates, that agree wherever a linear
image of the parameter lies in a set which is open and nonempty in every chart, agree on the
intersection of their domains of holomorphy. -/
private theorem eq_of_eq_of_mem_chartOpen {X Y : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (eqv : X ≃ₗ[ℂ] Y) (O : Set Y)
    (hO : ∀ {n : ℕ} (e : (Fin n → ℂ) ≃ₗ[ℂ] Y), IsOpen (e ⁻¹' O) ∧ (e ⁻¹' O).Nonempty)
    {a b : X → ℂ} {S T : Set X} (ha : IsMeromorphicInCoordinatesOn a S)
    (hb : IsMeromorphicInCoordinatesOn b T) (hab : ∀ x, eqv x ∈ O → a x = b x)
    (x : X) (hxS : x ∈ S) (hxT : x ∈ T) : a x = b x := by
  have : FiniteDimensional ℂ X := ha.1
  have : FiniteDimensional ℂ Y := LinearEquiv.finiteDimensional eqv
  let e₀ : (Fin (Module.finrank ℂ Y) → ℂ) ≃ₗ[ℂ] Y := (Module.finBasis ℂ Y).equivFun.symm
  let e : (Fin (Module.finrank ℂ Y) → ℂ) ≃ₗ[ℂ] X := e₀.trans eqv.symm
  obtain ⟨hOo, hOne⟩ := hO e₀
  refine ha.eqOn_of_eqOn_open hb e hOo hOne (fun z hz => hab _ ?_) ⟨hxS, hxT⟩
  simpa [e] using hz.1

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

omit [LocallyOfFiniteType G.X.hom] in
/-- Right translates of a smooth `K_∞`-finite function by a maximal compact `K` are finite
linear combinations of finitely many of them, with continuous coefficients on `K` that depend
only on the translate. -/
private theorem exists_compactTranslateBasis {K : Subgroup (AdelicGroupPoints F G)}
    (hK : IsMaximalCompactSubgroup F G K) (ψ : AdelicGroupPoints F G → ℂ)
    (hs : IsAdelicSmoothFunction F G ψ)
    (hfin : IsInfiniteSubgroupFiniteFunction F G (K.comap (ofInfinite F G).toMonoidHom) ψ) :
    ∃ (n : ℕ) (k₀ : Fin n → K) (c : K → Fin n → ℂ),
      (∀ i, Continuous fun k => c k i) ∧
      (∀ k g, ψ (g * k.val) = ∑ i, c k i * ψ (g * (k₀ i).val)) ∧
      ∀ k k' : K, (fun g => ψ (g * k.val)) = (fun g => ψ (g * k'.val)) → c k = c k' := by
  let W := Submodule.span ℂ (Set.range fun k : K => fun g : AdelicGroupPoints F G => ψ (g * k.val))
  let : FiniteDimensional ℂ W := finiteDimensional_compactRightTranslateSpan_of_adelicSmooth hK hs hfin
  let v (k : K) : AdelicGroupPoints F G → ℂ := fun g => ψ (g * k.val)
  obtain ⟨w, hw, hspan, hindep⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range v)
  choose k₀ hk₀ using hw
  let T := Submodule.span ℂ (Set.range w)
  let E := LinearEquiv.ofEq T W hspan
  let b := (Module.Basis.span hindep).map E
  let vel (k : K) : W := ⟨v k, Submodule.subset_span ⟨k, rfl⟩⟩
  let c (k : K) (i : Fin (Module.finrank ℂ W)) := b.equivFun (vel k) i
  refine ⟨_, k₀, c, ?_, ?_, ?_⟩
  · have hc (g : AdelicGroupPoints F G) : Continuous (fun k : K => v k g) :=
      hs.1.comp (continuous_const.mul continuous_subtype_val)
    have hvel : Continuous vel := (continuous_pi hc).subtype_mk _
    intro i
    exact (continuous_apply i).comp ((b.equivFun.toLinearMap.continuous_of_finiteDimensional).comp hvel)
  · intro k g
    have he (i : Fin (Module.finrank ℂ W)) : (b i : AdelicGroupPoints F G → ℂ) = v (k₀ i) := by
      change (E (Module.Basis.span hindep i) : AdelicGroupPoints F G → ℂ) = v (k₀ i)
      rw [LinearEquiv.coe_ofEq_apply, Module.Basis.coe_span_apply, hk₀]
    have h := congrArg (fun z : W => (z : AdelicGroupPoints F G → ℂ) g) (b.sum_equivFun (vel k))
    simpa only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      he, c, vel, v] using h.symm
  · intro k k' hkk'
    have hvel : vel k = vel k' := Subtype.ext hkk'
    funext i
    simp only [c, hvel]

end Helpers

section StandardDecomposition

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)

/-- A point of `P_J(𝔸)` is a point of `U_J(𝔸)` times the point of `M_J(𝔸)` given by the Levi
projection. -/
private theorem exists_map_eq_radical_mul_leviProjection (q : AdelicGroupPoints F (fam.P J)) :
    ∃ u : AdelicGroupPoints F (fam.U J),
      map F (fam.P J) G (fam.p J) q =
        map F (fam.U J) G (fam.iU J ≫ fam.p J) u *
          map F (fam.M J) G (fam.l J ≫ fam.p J) (fam.leviProjection J q) := by
  let : IsIso (subgroupMultiplication (fam.l J) (fam.iU J)) :=
    fam.isIso_subgroupMultiplication_levi_radical J
  let u : AdelicGroupPoints F (fam.U J) := radicalComponent (fam.l J) (fam.iU J) q⁻¹
  let m : AdelicGroupPoints F (fam.M J) := leviComponent (fam.l J) (fam.iU J) q⁻¹
  have he : map F (fam.M J) (fam.P J) (fam.l J) m * map F (fam.U J) (fam.P J) (fam.iU J) u = q⁻¹ :=
    leviComponent_mul_radicalComponent (fam.l J) (fam.iU J) q⁻¹
  have hq : q = map F (fam.U J) (fam.P J) (fam.iU J) u⁻¹ * map F (fam.M J) (fam.P J) (fam.l J) m⁻¹ := by
    simpa only [mul_inv_rev, map_inv, inv_inv] using (congrArg Inv.inv he).symm
  have hπ : fam.leviProjection J q = m⁻¹ := by
    rw [hq, map_mul, fam.leviProjection_radical, fam.leviProjection_levi, one_mul]
  refine ⟨u⁻¹, ?_⟩
  rw [hπ]
  conv_lhs => rw [hq]
  rw [map_mul, ← map_comp_apply_of_hom, ← map_comp_apply_of_hom]

/-- Conjugation by a point of `P_J(𝔸)` preserves `U_J(𝔸)`. -/
private theorem exists_map_mul_radical_eq (q : AdelicGroupPoints F (fam.P J))
    (u : AdelicGroupPoints F (fam.U J)) :
    ∃ v : AdelicGroupPoints F (fam.U J),
      map F (fam.P J) G (fam.p J) q * map F (fam.U J) G (fam.iU J ≫ fam.p J) u =
        map F (fam.U J) G (fam.iU J ≫ fam.p J) v * map F (fam.P J) G (fam.p J) q := by
  let X := (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (Adeles F)))
  have hnormal : q * map F (fam.U J) (fam.P J) (fam.iU J) u * q⁻¹ ∈
      (SubgroupFunctor.range (fam.iU J)).carrier X :=
    (fam.isUnipotentRadical J).1.isNormal X q _ (Subgroup.mem_top _) ⟨u, rfl⟩
  obtain ⟨v, hv⟩ := SubgroupFunctor.mem_range.mp hnormal
  change map F (fam.U J) (fam.P J) (fam.iU J) v = q * map F (fam.U J) (fam.P J) (fam.iU J) u * q⁻¹
    at hv
  refine ⟨v, ?_⟩
  rw [map_comp_apply_of_hom, map_comp_apply_of_hom, hv, map_mul, map_mul, map_inv]
  group

/-- Every point of `G(𝔸)` is `u m k` with `u ∈ U_J(𝔸)`, `m ∈ M_J(𝔸)` and `k ∈ K`. -/
private theorem exists_radical_levi_compact {K : Subgroup (AdelicGroupPoints F G)}
    (hKJ : IsIwasawaCompact (fam.p J) K) (g : AdelicGroupPoints F G) :
    ∃ (u : AdelicGroupPoints F (fam.U J)) (m : AdelicGroupPoints F (fam.M J)) (k : K),
      g = map F (fam.U J) G (fam.iU J ≫ fam.p J) u *
        (map F (fam.M J) G (fam.l J ≫ fam.p J) m * k.val) := by
  let : IsClosedImmersion (fam.p J).hom.hom.left := fam.isClosedImmersion_p J
  obtain ⟨q, k, hk, rfl⟩ := hKJ.exists_eq g
  obtain ⟨u, hu⟩ := exists_map_eq_radical_mul_leviProjection fam J q
  exact ⟨u, fam.leviProjection J q, ⟨k, hk⟩, by rw [hu, mul_assoc]⟩

/-- A function on `G(𝔸)` that is left invariant under `U_J(𝔸)` and whose normalized slices are
left invariant under `M_J(F)` is left invariant under `U_J(𝔸) M_J(F)`. -/
private theorem isLeftInvariantUnder_parabolicQuotient_of_slices
    {K : Subgroup (AdelicGroupPoints F G)} (hKJ : IsIwasawaCompact (fam.p J) K)
    {f : AdelicGroupPoints F G → ℂ}
    (hU : ∀ (u : AdelicGroupPoints F (fam.U J)) g,
      f (map F (fam.U J) G (fam.iU J ≫ fam.p J) u * g) = f g)
    (hM : ∀ k : K, IsLeftInvariantUnder F (fam.M J) (rationalSubgroup F (fam.M J))
      (fun m => normalizedLeviValue (fam.p J) (fam.l J) f m k.val)) :
    IsLeftInvariantUnder F G (parabolicQuotientSubgroup F (fam.p J) (fam.iU J) (fam.l J)) f := by
  apply isLeftInvariantUnder_sup
  · rintro _ ⟨u, rfl⟩ g
    exact hU u g
  · rintro _ ⟨y₀, rfl⟩ g
    obtain ⟨u, m, k, rfl⟩ := exists_radical_levi_compact fam J hKJ g
    let x := map F (fam.M J) (fam.P J) (fam.l J) (rational F (fam.M J) y₀)
    have hx : ((map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom.comp (rational F (fam.M J))) y₀ =
        map F (fam.P J) G (fam.p J) x :=
      map_comp_apply_of_hom (fam.l J) (rational F (fam.M J) y₀)
    have hm : map F (fam.M J) G (fam.l J ≫ fam.p J) m =
        map F (fam.P J) G (fam.p J) (map F (fam.M J) (fam.P J) (fam.l J) m) :=
      map_comp_apply_of_hom (fam.l J) m
    obtain ⟨v, hv⟩ := exists_map_mul_radical_eq fam J x u
    rw [hx, ← mul_assoc, hv, mul_assoc, hU, hU, hm]
    have hx1 : parameterPower F (fam.P J) (-halfModulusParameter F (fam.P J)) x = 1 := by
      simp only [x, map_rational_eq_rational, parameterPower, characterLog_rational, map_zero,
        Complex.exp_zero]
    have hmul : ∀ a b : AdelicGroupPoints F (fam.P J),
        parameterPower F (fam.P J) (-halfModulusParameter F (fam.P J)) (a * b) =
          parameterPower F (fam.P J) (-halfModulusParameter F (fam.P J)) a *
            parameterPower F (fam.P J) (-halfModulusParameter F (fam.P J)) b := fun a b => by
      simp only [parameterPower, characterLog_mul, map_add, Complex.exp_add]
    have h := hM k (rational F (fam.M J) y₀) ⟨y₀, rfl⟩ m
    simp only [normalizedLeviValue, map_mul, hmul, mul_assoc] at h
    rw [hx1, one_mul] at h
    exact mul_left_cancel₀ (parameterPower_ne_zero _ _) h

/-- A function on `G(𝔸)` that is left invariant under `U_J(𝔸)`, whose right `K`-translates are
combinations of finitely many of them with continuous coefficients, and whose normalized slices
are continuous, is continuous. -/
private theorem continuous_of_slices {K : Subgroup (AdelicGroupPoints F G)}
    (hKJ : IsIwasawaCompact (fam.p J) K) {f : AdelicGroupPoints F G → ℂ}
    (hU : ∀ (u : AdelicGroupPoints F (fam.U J)) g,
      f (map F (fam.U J) G (fam.iU J ≫ fam.p J) u * g) = f g)
    {n : ℕ} (k₀ : Fin n → K) (c : K → Fin n → ℂ) (hc : ∀ i, Continuous fun k => c k i)
    (hfc : ∀ (k : K) g, f (g * k.val) = ∑ i, c k i * f (g * (k₀ i).val))
    (hcont : ∀ k : K, Continuous fun m => normalizedLeviValue (fam.p J) (fam.l J) f m k.val) :
    Continuous f := by
  let : IsClosedImmersion (fam.p J).hom.hom.left := fam.isClosedImmersion_p J
  let Φ : AdelicGroupPoints F (fam.P J) × K → AdelicGroupPoints F G :=
    fun x => map F (fam.P J) G (fam.p J) x.1 * (x.2 : AdelicGroupPoints F G)
  have hΦc : Continuous Φ :=
    ((map F (fam.P J) G (fam.p J)).continuous.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
  have hΦs : Function.Surjective Φ := by
    intro g
    obtain ⟨q, k, hk, rfl⟩ := hKJ.exists_eq g
    exact ⟨(q, ⟨k, hk⟩), rfl⟩
  have hΦ := hKJ.isClosedMap_mul.isQuotientMap hΦc hΦs
  have hq : ∀ κ : K, Continuous fun q : AdelicGroupPoints F (fam.P J) =>
      f (map F (fam.P J) G (fam.p J) q * κ.val) := by
    intro κ
    have heq : (fun q : AdelicGroupPoints F (fam.P J) =>
        f (map F (fam.P J) G (fam.p J) q * κ.val)) = fun q =>
          (parameterPower F (fam.P J) (-halfModulusParameter F (fam.P J))
            (map F (fam.M J) (fam.P J) (fam.l J) (fam.leviProjection J q)))⁻¹ *
          normalizedLeviValue (fam.p J) (fam.l J) f (fam.leviProjection J q) κ.val := by
      funext q
      obtain ⟨u, hu⟩ := exists_map_eq_radical_mul_leviProjection fam J q
      rw [hu, mul_assoc, hU, normalizedLeviValue, ← mul_assoc,
        inv_mul_cancel₀ (parameterPower_ne_zero _ _), one_mul, map_comp_apply_of_hom]
    rw [heq]
    exact (((continuous_parameterPower_univ _).comp
      ((map F (fam.M J) (fam.P J) (fam.l J)).continuous.comp
        (fam.leviProjection J).continuous)).inv₀ fun _ => parameterPower_ne_zero _ _).mul
      ((hcont κ).comp (fam.leviProjection J).continuous)
  refine hΦ.continuous_iff.mpr ?_
  have heq : f ∘ Φ = fun x => ∑ i, c x.2 i * f (map F (fam.P J) G (fam.p J) x.1 * (k₀ i).val) := by
    funext x
    exact hfc x.2 _
  rw [heq]
  exact continuous_finsetSum _ fun i _ =>
    ((hc i).comp continuous_snd).mul ((hq (k₀ i)).comp continuous_fst)

end StandardDecomposition

section Twist

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) {L J : StandardIndex F G fam.i fam.ν}
  [IsClosedImmersion (fam.p L).hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hKL : IsIwasawaCompact (fam.p L) K)
  {ψ : AdelicGroupPoints F G → ℂ}

/-- For `L ≤ J`, left translation by `U_J(𝔸)` after a point of `P_J(F)` does not change the
twist `ψ_μ` of a function `ψ` on `U_L(𝔸) M_L(F) \ G(𝔸)`. -/
private theorem parameterTwist_rational_radical_mul (hLJ : L ≤ J)
    (hψ : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F (fam.p L) (fam.iU L) (fam.l L)) ψ)
    (mu : ComplexCharacterParameter F (fam.P L)) {y : AdelicGroupPoints F G}
    (hy : y ∈ rationalImage F (fam.p J)) (u : AdelicGroupPoints F (fam.U J))
    (x : AdelicGroupPoints F G) :
    hKL.parameterTwist ψ mu (y * (map F (fam.U J) G (fam.iU J ≫ fam.p J) u * x)) =
      hKL.parameterTwist ψ mu (y * x) := by
  obtain ⟨q, rfl⟩ := hy
  obtain ⟨v, hv⟩ := exists_map_mul_radical_eq fam J (rational F (fam.P J) q) u
  have hinv := hKL.isLeftInvariantUnder_parameterTwist (fam.iU L) (fam.l L)
    (fam.isUnipotentRadical L).1.isUnipotent hψ mu
  change hKL.parameterTwist ψ mu (map F (fam.P J) G (fam.p J) (rational F (fam.P J) q) *
      (map F (fam.U J) G (fam.iU J ≫ fam.p J) u * x)) =
    hKL.parameterTwist ψ mu (map F (fam.P J) G (fam.p J) (rational F (fam.P J) q) * x)
  rw [← mul_assoc, hv, mul_assoc]
  exact hinv _ (Subgroup.mem_sup_left (fam.radical_le_of_le hLJ _ ⟨v, rfl⟩)) _

/-- If the right `K`-translates of `ψ` are combinations of finitely many of them, the same
combinations express the right `K`-translates of the twist `ψ_μ`. -/
private theorem parameterTwist_mul_compact {n : ℕ} (k₀ : Fin n → K) (c : K → Fin n → ℂ)
    (hc : ∀ (k : K) g, ψ (g * k.val) = ∑ i, c k i * ψ (g * (k₀ i).val))
    (mu : ComplexCharacterParameter F (fam.P L)) (y x : AdelicGroupPoints F G) (k : K) :
    hKL.parameterTwist ψ mu (y * (x * k.val)) =
      ∑ i, c k i * hKL.parameterTwist ψ mu (y * (x * (k₀ i).val)) := by
  have hh : ∀ (z : AdelicGroupPoints F G) (κ : K),
      hKL.heightPower mu (z * κ.val) = hKL.heightPower mu z :=
    fun z κ => hKL.heightPower_mul_right mu z κ.2
  simp only [← mul_assoc y x]
  generalize y * x = z
  simp only [IsIwasawaCompact.parameterTwist, hc k z, hh, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

end Twist

local notation "root[" sfam "," L "]" =>
  (⟨⟨(sfam).T, (sfam).i, (sfam).ν, (L).val, (sfam).f L⟩, (sfam).isCompatible L⟩ :
    ParabolicRootPresentation ((sfam).p L) ((sfam).l L) ((sfam).a L))

attribute [local instance] relativeHolomorphyIsAffineHomLevi relativeHolomorphyMonoSplit
  relativeHolomorphyFintypeWeyl relativeHolomorphyMonoRoot

set_option maxHeartbeats 4000000 in
/-- `ParabolicSliceAutomorphyCriterionStatement` implies
`RelativeEisensteinHolomorphyAutomorphyStatement`. -/
theorem relativeEisensteinHolomorphyAutomorphyReduction :
    RelativeEisensteinHolomorphyAutomorphyReductionStatement := by
  intro hS F _ _ G _ _ _ fam L J hLJ t K hKL hKbot hKmax hKlevi N d rho hsmooth hrho ψ hψ
    E D hE hreg mu₀ hmu₀
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · -- `N = 0`: `G(𝔸)` has one point.
    have hsub := subsingleton_adelicGroupPoints_of_rank_zero rho hrho
    refine isAutomorphicFunctionOn_of_subsingleton hsmooth _ _ _ rho
      (fun y _ g => congrArg _ (Subsingleton.elim _ _))
      ⟨‖E mu₀ 1‖ + 1, by positivity, 0, fun g => ?_⟩
    rw [Subsingleton.elim g 1, Real.rpow_zero, mul_one]
    linarith
  -- Iwasawa coverage of the ambient and inherited compact subgroups.
  have hbot : fam.indexOfSimpleRoots ∅ = fam.bot :=
    Subtype.ext (Langlands.Aubert.General.RationalPointFamily.rootSet_empty fam.i fam.ν)
  have hKbot' : IsIwasawaCompact (fam.p fam.bot) K := hbot ▸ hKbot
  have hKJ : IsIwasawaCompact (fam.p J) K := fam.isIwasawaCompact_of_bot hKbot' J
  have hKMmax := hKlevi J
  -- The intrinsic presentation of `P_L ∩ M_J` and its instances.
  let t' := t.intrinsicPresentation hLJ
  have : IsAffine t'.P.X.left :=
    (fam.intrinsicStandardFamily J).affineP (fam.intrinsicStandardIndex J L hLJ)
  have : LocallyOfFiniteType t'.P.X.hom :=
    (fam.intrinsicStandardFamily J).finiteTypeP (fam.intrinsicStandardIndex J L hLJ)
  have : IsClosedImmersion t'.p.hom.hom.left :=
    (fam.intrinsicStandardFamily J).isClosedImmersion_p (fam.intrinsicStandardIndex J L hLJ)
  have : IsAffine t'.M.X.left :=
    (fam.intrinsicStandardFamily J).affineM (fam.intrinsicStandardIndex J L hLJ)
  have : LocallyOfFiniteType t'.M.X.hom :=
    (fam.intrinsicStandardFamily J).finiteTypeM (fam.intrinsicStandardIndex J L hLJ)
  have : IsClosedImmersion (t'.inclusion ≫ fam.p J).hom.hom.left := by
    rw [t.intrinsicPresentation_inclusion, t.inclusion_comp]
    exact fam.isClosedImmersion_p L
  have : IsClosedImmersion (fam.p L).hom.hom.left := fam.isClosedImmersion_p L
  have : IsClosedImmersion ((fam.intrinsicStandardFamily J).p
      (fam.intrinsicStandardIndex J L hLJ)).hom.hom.left :=
    (fam.intrinsicStandardFamily J).isClosedImmersion_p (fam.intrinsicStandardIndex J L hLJ)
  have hKM : IsIwasawaCompact t'.p
      (K.comap (map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom) :=
    t.intrinsicPresentation_isIwasawaCompact hLJ hKbot' hKMmax
  have hK' : IsIwasawaCompact (t'.inclusion ≫ fam.p J) K := by
    rw [t.intrinsicPresentation_inclusion, t.inclusion_comp]
    exact hKL
  have htwist : ∀ lam, hK'.parameterTwist ψ lam = hKL.parameterTwist ψ lam := by
    have key : ∀ (q : fam.P L ⟶ G), q = fam.p L → ∀ (h₁ : IsIwasawaCompact q K) lam,
        h₁.parameterTwist ψ lam = hKL.parameterTwist ψ lam := by
      intro q hq h₁ lam
      subst hq
      rfl
    exact key _ t.inclusion_comp hK'
  have hρM : IsClosedSubgroup (rho.restrict (fam.l J ≫ fam.p J)) :=
    (fam.isClosedSubgroup_levi J).comp hrho
  have hrat : IsLeftInvariantUnder F G (rationalImage F (t'.inclusion ≫ fam.p J)) ψ := by
    intro x hx g
    have hx' : x ∈ rationalImage F (fam.p L) := by
      rw [← t.inclusion_comp]
      exact hx
    exact hψ.1 x (fam.rationalImage_le_parabolicQuotientSubgroup_of_le le_rfl hx') g
  -- The restriction along the ambient parabolic is the intrinsic parameter equivalence.
  have hamb : t'.ambientParabolicHom = fam.intrinsicNestedParabolicHom hLJ := by
    have := fam.isClosedImmersion_p L
    apply cancel_mono_of_left (fam.p L)
    rw [fam.intrinsicNestedParabolicHom_comp hLJ, ← t.inclusion_comp]
    exact t'.ambientParabolicHom_comp =≫ fam.p J
  have hπ : ∀ lam, parameterRestrict (F := F) t'.ambientParabolicHom lam =
      fam.intrinsicNestedParameterEquiv hLJ lam := by
    intro lam
    rw [hamb, ← fam.intrinsicNestedParameterEquiv_toLinearMap hLJ]
    rfl
  -- Data of the Levi `M_J` and its parabolic `P_L ∩ M_J`.
  have hA := ((fam.intrinsicStandardFamily J).isCompatible
    (fam.intrinsicStandardIndex J L hLJ)).splitComponent.1.isSplitSubtorus.1
  have hT := fam.maximalSplit.isSplitSubtorus.1
  have hGM : IsConnectedReductive (fam.M J) := (fam.intrinsicStandardFamily J).connectedReductive
  have hUR := (fam.intrinsicStandardFamily J).isUnipotentRadical
    (fam.intrinsicStandardIndex J L hLJ)
  obtain ⟨R₀, hR₀⟩ := hreg
  have hO : ∀ (R : ℝ) {n : ℕ}
      (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F t'.P),
      IsOpen (e ⁻¹' {nu | (root[fam.intrinsicStandardFamily J,
        fam.intrinsicStandardIndex J L hLJ]).IsRegularParameter hA hT R nu}) ∧
      (e ⁻¹' {nu | (root[fam.intrinsicStandardFamily J,
        fam.intrinsicStandardIndex J L hLJ]).IsRegularParameter hA hT R nu}).Nonempty :=
    fun R _ e => ⟨ParabolicRootPresentation.isOpen_regularParameter_inCoordinates
      root[fam.intrinsicStandardFamily J, fam.intrinsicStandardIndex J L hLJ] hA hT R e,
      ParabolicRootPresentation.nonempty_regularParameter_inCoordinates
      root[fam.intrinsicStandardFamily J, fam.intrinsicStandardIndex J L hLJ] hA hT R e⟩
  have : FiniteDimensional ℂ (ComplexCharacterParameter F (fam.P L)) := (hE 1).1
  have hDS : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F (fam.P L)),
      IsOpen (e ⁻¹' D) ∧ Dense (e ⁻¹' D) :=
    fun n e => ⟨((hE 1).2 n e).1, ((hE 1).2 n e).2.1⟩
  -- Normalized slices of `ψ` are automorphic for the parabolic `P_L ∩ M_J` of `M_J`.
  have hsliceψ : ∀ κ : K, IsAutomorphicFunctionOn F (fam.M J) (fam.leviSmooth J)
      (adelicDifferentialCommutator_of_smooth F (fam.M J) (fam.leviSmooth J))
      (parabolicQuotientSubgroup F t'.p t'.iU t'.l)
      ((K.comap (map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom).comap
        (ofInfinite F (fam.M J)).toMonoidHom)
      (rho.restrict (fam.l J ≫ fam.p J))
      (fun m => normalizedLeviValue (fam.p J) (fam.l J) ψ m κ.val) :=
    fun κ => t'.normalizedNestedLeviAutomorphy rho hsmooth (fam.leviSmooth J)
      (KM := K.comap (map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom) hLJ hKmax hKbot'
      hKlevi hrho (fun _ hm => hm) ψ κ hψ
  -- Summability thresholds of the Eisenstein series of these slices.
  have hsum : ∀ κ : K, ∃ R : ℝ, ∀ lam, (root[fam.intrinsicStandardFamily J,
      fam.intrinsicStandardIndex J L hLJ]).IsRegularParameter hA hT R lam →
      ∀ m, Summable (hKM.eisensteinTerm
        (fun m => normalizedLeviValue (fam.p J) (fam.l J) ψ m κ.val) lam m) :=
    fun κ => eisensteinAbsoluteConvergence.exists_summable_eisensteinTerm
      root[fam.intrinsicStandardFamily J, fam.intrinsicStandardIndex J L hLJ] hA hT hGM hUR hKM
      (rho.restrict (fam.l J ≫ fam.p J)) (fam.leviSmooth J)
      (adelicDifferentialCommutator_of_smooth F (fam.M J) (fam.leviSmooth J)) hKMmax hρM
      (hsliceψ κ)
  choose Rs hRs using hsum
  -- Left invariance under `U_J(𝔸)`.
  have hUf : ∀ (u : AdelicGroupPoints F (fam.U J)) g,
      E mu₀ (map F (fam.U J) G (fam.iU J ≫ fam.p J) u * g) = E mu₀ g := by
    intro u g
    refine eq_of_eq_of_mem_chartOpen (fam.intrinsicNestedParameterEquiv hLJ) _ (hO R₀) (hE _)
      (hE g) (fun mu hmu => ?_) mu₀ hmu₀ hmu₀
    rw [hR₀ mu hmu]
    unfold StandardParabolicFamily.NestedLeviParabolic.relativeEisensteinSeries
    exact tsum_congr fun c => parameterTwist_rational_radical_mul fam hKL hLJ hψ.1 mu
      (c.out : rationalImage F (fam.p J)).2 u g
  -- Right `K`-translates.
  obtain ⟨n, k₀, c, hc, hcψ, hcdep⟩ := exists_compactTranslateBasis hKmax ψ hψ.2.1 hψ.2.2.1
  have hcf : ∀ (k' : K) g, E mu₀ (g * k'.val) = ∑ i, c k' i * E mu₀ (g * (k₀ i).val) := by
    intro k' g
    obtain ⟨u, m, k, hg⟩ := exists_radical_levi_compact fam J hKJ g
    let R := |R₀| + ∑ i, |Rs (k * k₀ i)|
    have hR0 : R₀ ≤ R := (le_abs_self R₀).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _))
    have hRi : ∀ i, Rs (k * k₀ i) ≤ R := fun i => (le_abs_self _).trans
      ((Finset.single_le_sum (fun j _ => abs_nonneg (Rs (k * k₀ j))) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left (abs_nonneg _)))
    have hb : IsMeromorphicInCoordinatesOn
        (fun mu => ∑ i, c k' i * E mu (g * (k₀ i).val)) D := by
      have h := IsMeromorphicInCoordinatesOn.sum Finset.univ
        (h := fun i mu => c k' i * E mu (g * (k₀ i).val)) hDS fun i _ => by
          have h' := (Langlands.Analysis.Meromorphic.isMeromorphicInCoordinatesOn_const
            (X := ComplexCharacterParameter F (fam.P L)) (c k' i)).mul (hE (g * (k₀ i).val))
          rw [Set.univ_inter] at h'
          exact h'
      convert h using 1
      funext mu
      simp only [Finset.sum_apply]
    refine eq_of_eq_of_mem_chartOpen (fam.intrinsicNestedParameterEquiv hLJ) _ (hO R) (hE _) hb
      (fun mu hmu => ?_) mu₀ hmu₀ hmu₀
    have hsumm : ∀ i, Summable (fun cc : t.RelativeCosets => hKL.parameterTwist ψ mu
        (((cc.out : rationalImage F (fam.p J)) : AdelicGroupPoints F G) * (g * (k₀ i).val))) := by
      intro i
      have hs := hRs (k * k₀ i) _ (ParabolicRootPresentation.IsRegularParameter.mono _ hA hT
        (hRi i) hmu) m
      rw [← hπ mu] at hs
      have h2 := (t'.relativeEisensteinLeviComparison hK' hKM (fun _ hm => hm) ψ hrat mu m
        (k * k₀ i)).2 hs
      simp only [htwist] at h2
      refine h2.congr fun cc => ?_
      rw [hg]
      simp only [Subgroup.coe_mul, mul_assoc]
      rw [parameterTwist_rational_radical_mul fam hKL hLJ hψ.1 mu (cc.out).2 u]
    rw [hR₀ mu (ParabolicRootPresentation.IsRegularParameter.mono _ hA hT hR0 hmu)]
    unfold StandardParabolicFamily.NestedLeviParabolic.relativeEisensteinSeries
    refine (tsum_congr fun cc => parameterTwist_mul_compact fam hKL k₀ c hcψ mu _ g k').trans ?_
    refine (Summable.tsum_finsetSum fun i _ => (hsumm i).mul_left (c k' i)).trans ?_
    exact Finset.sum_congr rfl fun i _ => tsum_mul_left
  -- Normalized slices of `E(μ₀)` are automorphic on `M_J(F) \ M_J(𝔸)`.
  have hsliceF : ∀ k : K, IsAutomorphicFunctionOn F (fam.M J) (fam.leviSmooth J)
      (adelicDifferentialCommutator_of_smooth F (fam.M J) (fam.leviSmooth J))
      (rationalSubgroup F (fam.M J))
      ((K.comap (map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom).comap
        (ofInfinite F (fam.M J)).toMonoidHom)
      (rho.restrict (fam.l J ≫ fam.p J))
      (fun m => normalizedLeviValue (fam.p J) (fam.l J) (E mu₀) m k.val) := by
    intro k
    have : FiniteDimensional ℂ (ComplexCharacterParameter F t'.P) :=
      LinearEquiv.finiteDimensional (fam.intrinsicNestedParameterEquiv hLJ)
    have hE' : ∀ m, IsMeromorphicInCoordinatesOn (fun nu => normalizedLeviValue (fam.p J)
        (fam.l J) (E ((fam.intrinsicNestedParameterEquiv hLJ).symm nu)) m k.val)
        ((fam.intrinsicNestedParameterEquiv hLJ).symm ⁻¹' D) := by
      intro m
      have h := (Langlands.Analysis.Meromorphic.isMeromorphicInCoordinatesOn_const
        (X := ComplexCharacterParameter F t'.P)
        (parameterPower F (fam.P J) (-halfModulusParameter F (fam.P J))
          (map F (fam.M J) (fam.P J) (fam.l J) m))).mul
        ((hE (map F (fam.P J) G (fam.p J) (map F (fam.M J) (fam.P J) (fam.l J) m) *
          k.val)).comp_linearEquiv (fam.intrinsicNestedParameterEquiv hLJ).symm)
      rw [Set.univ_inter] at h
      exact h
    have hreg' : ∃ R, ∀ nu, (root[fam.intrinsicStandardFamily J,
        fam.intrinsicStandardIndex J L hLJ]).IsRegularParameter hA hT R nu →
        (fun m => normalizedLeviValue (fam.p J) (fam.l J)
          (E ((fam.intrinsicNestedParameterEquiv hLJ).symm nu)) m k.val) =
        hKM.eisensteinSeries (fun m => normalizedLeviValue (fam.p J) (fam.l J) ψ m k.val) nu := by
      refine ⟨R₀, fun nu hnu => funext fun m => ?_⟩
      have hmu : (root[fam.intrinsicStandardFamily J,
          fam.intrinsicStandardIndex J L hLJ]).IsRegularParameter hA hT R₀
          (fam.intrinsicNestedParameterEquiv hLJ
            ((fam.intrinsicNestedParameterEquiv hLJ).symm nu)) := by
        rwa [LinearEquiv.apply_symm_apply]
      have hcmp := (t'.relativeEisensteinLeviComparison hK' hKM (fun _ hm => hm) ψ hrat
        ((fam.intrinsicNestedParameterEquiv hLJ).symm nu) m k).1
      simp only [htwist, hπ, LinearEquiv.apply_symm_apply] at hcmp
      simp only [normalizedLeviValue]
      rw [hR₀ _ hmu, ← map_comp_apply_of_hom]
      change parameterPower F (fam.P J) (-halfModulusParameter F (fam.P J))
          (map F (fam.M J) (fam.P J) (fam.l J) m) *
        t'.relativeEisensteinSeries (hKL.parameterTwist ψ
          ((fam.intrinsicNestedParameterEquiv hLJ).symm nu))
          (map F (fam.M J) G (fam.l J ≫ fam.p J) m * k.val) = _
      rw [hcmp, parameterPower_neg, ← mul_assoc, inv_mul_cancel₀ (parameterPower_ne_zero _ _),
        one_mul]
      rfl
    have h := eisensteinHolomorphyAutomorphy t'.iU
      root[fam.intrinsicStandardFamily J, fam.intrinsicStandardIndex J L hLJ] hA hT hKM
      (rho.restrict (fam.l J ≫ fam.p J)) (fam.leviSmooth J)
      (adelicDifferentialCommutator_of_smooth F (fam.M J) (fam.leviSmooth J))
      eisensteinMeromorphicContinuation hGM hUR hKMmax hN hρM _ (hsliceψ k) _ _ hE' hreg'
      (fam.intrinsicNestedParameterEquiv hLJ mu₀)
      (by rw [Set.mem_preimage, LinearEquiv.symm_apply_apply]; exact hmu₀)
    simpa only [LinearEquiv.symm_apply_apply] using h
  -- Left invariance under `U_J(𝔸) M_J(F)`, continuity, finite level and `K_∞`-finiteness.
  have hinv := isLeftInvariantUnder_parabolicQuotient_of_slices fam J hKJ hUf
    (fun k => (hsliceF k).1)
  have hcont := continuous_of_slices fam J hKJ hUf k₀ c hc hcf (fun k => (hsliceF k).2.1.1)
  have hlevel : ∃ L : Subgroup (FiniteAdelicGroupPoints F G),
      IsOpen (L : Set (FiniteAdelicGroupPoints F G)) ∧
        ∀ l ∈ L, ∀ g : AdelicGroupPoints F G, E mu₀ (g * ofFinite F G l) = E mu₀ g := by
    obtain ⟨Lψ, hLo, hLψ⟩ := hψ.2.1.2.2
    refine ⟨Lψ ⊓ K.map (finite F G).toMonoidHom,
      hLo.inter (IsMaximalCompactSubgroup.isOpen_finite F G K hKmax), fun l hl g => ?_⟩
    have hlK : ofFinite F G l ∈ K :=
      IsMaximalCompactSubgroup.map_finite_le_comap_ofFinite hKmax hl.2
    have hc1 : c ⟨ofFinite F G l, hlK⟩ = c 1 := hcdep _ _ (funext fun x => by
      change ψ (x * ofFinite F G l) = ψ (x * 1)
      rw [hLψ l hl.1 x, mul_one])
    have h1 := hcf ⟨ofFinite F G l, hlK⟩ g
    rw [hc1, ← hcf 1 g] at h1
    simpa using h1
  have hfin : IsInfiniteSubgroupFiniteFunction F G (K.comap (ofInfinite F G).toMonoidHom)
      (E mu₀) := by
    unfold IsInfiniteSubgroupFiniteFunction
    have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun i =>
        fun g : AdelicGroupPoints F G => E mu₀ (g * (k₀ i).val))) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range fun i =>
        fun g : AdelicGroupPoints F G => E mu₀ (g * (k₀ i).val))) (Submodule.span_le.mpr ?_)
    rintro _ ⟨κ, rfl⟩
    have hκ : ofInfinite F G κ ∈ K := κ.2
    have heq : (fun g : AdelicGroupPoints F G => E mu₀ (g * ofInfinite F G κ)) =
        ∑ i, c ⟨_, hκ⟩ i • fun g : AdelicGroupPoints F G => E mu₀ (g * (k₀ i).val) := by
      funext g
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact hcf ⟨_, hκ⟩ g
    beta_reduce
    rw [SetLike.mem_coe, heq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact hS F G fam J K hKbot hKmax hKlevi rho hsmooth hrho (E mu₀) hinv hcont hlevel hfin hsliceF

end Langlands.Global
