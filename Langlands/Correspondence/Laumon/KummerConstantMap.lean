import Langlands.Correspondence.Laumon.GmPowerMaps
import Langlands.Correspondence.Laumon.ArtinSchreierComparison
import Langlands.Correspondence.Laumon.FieldMonodromy.GaloisAut

/-!
# The Kummer and constant-extension cover of the punctured line and its end

Katz (1986), in the proof of Main Theorem (1.4.1), p. 77, fixes an integer `N ≥ 1` invertible
in the base field `K` and a finite Galois extension `K'` of `K` containing the `N`-th roots of
unity. He tests the coverings of `𝔾_m` over `K` after inverse image under the composite
`𝔾_m,K' → 𝔾_m,K' → 𝔾_m,K` of the `N`-th power map and the extension of constants, and the
coverings of the punctured formal neighbourhood `Spec K((T⁻¹))` of infinity after inverse image
under the map `Spec K'((T'⁻¹)) → Spec K((T⁻¹))` induced by the inclusion of the constants and
`T⁻¹ ↦ (T'⁻¹) ^ N`.

This module constructs the first map for fields `k ⊆ k'`, an exponent `n : ℕ` and an end `e` of
the Library (`kummerConstantMap`): the coordinate `x` of `𝔾_m,k` pulls back to `x' ^ n` at the
ends `∞, ∞'` and to `x' ^ (-n)` at the ends `0, 0'`. For `n > 0` the point at infinity of the
compactification of `𝔾_m,k'` therefore maps to the end `e` of `𝔾_m,k`. The module constructs the
map of the punctured formal neighbourhood `Spec k'((u))` of infinity to `𝔾_m,k'` (`laurentLoc`,
with `x' ↦ u⁻¹`) and, for `n ≠ 0`, the second map in the form of the homomorphism
`endField k → k'((u))`, `t ↦ u ^ n`, of the end field (`endKummerMap`). It proves that the two
maps are compatible: `Spec k'((u)) → 𝔾_m,k' → 𝔾_m,k` is `Spec k'((u)) → Spec (endField k)`
followed by the punctured end trait at `e`; and that `Spec k'((u)) → 𝔾_m,k' → 𝔸¹_{k'}` is the map
of `artinSchreierLaurentHom`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial

namespace Langlands.Henniart.Laumon

/-- A natural number with nonzero image in the ring is positive. -/
private theorem pos_of_neZero_cast (K : Type*) [Ring K] (n : ℕ) [NeZero (n : K)] : 0 < n :=
  Nat.pos_of_ne_zero fun h => NeZero.ne (n : K) (by rw [h, Nat.cast_zero])

section Cover

variable (k k' : Type u) [Field k] [Field k'] [Algebra k k'] (n : ℕ) (e : FourierEnd)

/-- The composite `𝔾_m,k' → 𝔾_m,k' → 𝔾_m,k` of the power map of exponent `-ε n` and the
extension of constants, `ε` the coordinate exponent of the end `e`. -/
def kummerConstantMap : (gmOpen k' : Scheme.{u}) ⟶ gmOpen k :=
  gmZPow k' (-e.coordinateExponent * n) ≫ gmConstantMap k k'

@[reassoc (attr := simp)]
theorem kummerConstantMap_comp_gmStructure :
    kummerConstantMap k k' n e ≫ gmStructure k =
      gmStructure k' ≫ Spec.map (CommRingCat.ofHom (algebraMap k k')) := by
  rw [kummerConstantMap, Category.assoc, gmConstantMap_comp_gmStructure,
    gmZPow_comp_gmStructure_assoc]

@[simp]
theorem kummerConstantMap_appTop_gmCoordinate :
    (kummerConstantMap k k' n e).appTop (gmCoordinate k) =
      ((gmUnit k' ^ (-e.coordinateExponent * n) : Γ(gmOpen k', ⊤)ˣ) : Γ(gmOpen k', ⊤)) := by
  rw [kummerConstantMap, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    gmConstantMap_appTop_gmCoordinate, gmZPow_appTop_gmCoordinate]

/-- The power map of exponent `-ε` is an isomorphism, `ε = ± 1` being the coordinate exponent of
an end. -/
instance isIso_gmZPow_neg_coordinateExponent : IsIso (gmZPow k (-e.coordinateExponent)) := by
  cases e
  · exact gmZPow_neg_one_isIso k
  · rw [show (-FourierEnd.infinity.coordinateExponent : ℤ) = 1 from rfl, gmZPow_one]
    infer_instance
  · exact gmZPow_neg_one_isIso k
  · rw [show (-FourierEnd.dualInfinity.coordinateExponent : ℤ) = 1 from rfl, gmZPow_one]
    infer_instance

variable [NeZero (n : k')] [Module.Finite k k'] [Algebra.IsSeparable k k']

omit [NeZero (n : k')] [Module.Finite k k'] [Algebra.IsSeparable k k'] in
private theorem kummerConstantMap_eq :
    kummerConstantMap k k' n e =
      gmZPow k' (n : ℤ) ≫ gmZPow k' (-e.coordinateExponent) ≫ gmConstantMap k k' := by
  rw [kummerConstantMap, ← Category.assoc, gmZPow_comp_gmZPow, mul_comm]

/-- The Kummer and constant-extension cover is finite. -/
instance isFinite_kummerConstantMap : IsFinite (kummerConstantMap k k' n e) := by
  have := isFinite_gmZPow_natCast k' (pos_of_neZero_cast k' n)
  rw [kummerConstantMap_eq]
  infer_instance

/-- The Kummer and constant-extension cover is étale. -/
instance etale_kummerConstantMap : Etale (kummerConstantMap k k' n e) := by
  have := etale_gmZPow_natCast k' (pos_of_neZero_cast k' n) (NeZero.ne (n : k'))
  rw [kummerConstantMap_eq]
  infer_instance

end Cover

section Laurent

variable (k' : Type u) [Field k']

/-- The variable `u` of `k'((u))`, as a unit. -/
def laurentUnit : (LaurentSeries k')ˣ where
  val := HahnSeries.single 1 1
  inv := HahnSeries.single (-1) 1
  val_inv := by rw [HahnSeries.single_mul_single]; simp
  inv_val := by rw [HahnSeries.single_mul_single]; simp

@[simp]
theorem laurentUnit_val : (laurentUnit k' : LaurentSeries k') = HahnSeries.single 1 1 := rfl

@[simp]
theorem laurentUnit_inv_val :
    ((laurentUnit k')⁻¹ : (LaurentSeries k')ˣ) = (HahnSeries.single (-1) 1 : LaurentSeries k') :=
  rfl

/-- The map `Spec k'((u)) → 𝔾_m,k'` of the punctured formal neighbourhood of infinity: the
coordinate `x'` pulls back to `u⁻¹`. -/
def laurentLoc : Spec (.of (LaurentSeries k')) ⟶ gmOpen k' :=
  gmSpecHom (HahnSeries.C : k' →+* LaurentSeries k') (laurentUnit k')⁻¹

/-- The punctured formal neighbourhood of infinity, mapped to the affine line, is the spectrum
of `artinSchreierLaurentHom`, the map `k'[T] → k'((T⁻¹))` of Katz's Proposition (1.4.2). -/
theorem laurentLoc_ι_isoSpecPolynomial_hom :
    laurentLoc k' ≫ (gmOpen k').ι ≫ (affineLine.isoSpecPolynomial k').hom =
      Spec.map (CommRingCat.ofHom (artinSchreierLaurentHom k')) := by
  rw [← Category.assoc, ← Iso.eq_comp_inv]
  apply AffineSpace.hom_ext
  · rw [Category.assoc, Category.assoc, affineLine.isoSpecPolynomial_inv_over, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    refine (gmSpecHom_comp_gmStructure _ _).trans ?_
    congr 2
    ext c
    simp [artinSchreierLaurentHom]
  · intro i
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply]
    change (laurentLoc k').appTop (gmCoordinate k') =
      (Spec.map (CommRingCat.ofHom (artinSchreierLaurentHom k'))).appTop
        ((affineLine.isoSpecPolynomial k').inv.appTop (lineCoordinate k'))
    rw [lineCoordinate_pullback_isoSpecPolynomial_inv, ← CommRingCat.comp_apply,
      ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply, laurentLoc,
      gmSpecHom_appTop_gmCoordinate]
    congr 1
    simp [artinSchreierLaurentHom]

end Laurent

section EndField

variable (k k' : Type u) [Field k] [Field k'] [Algebra k k'] (n : ℕ) [NeZero n]

/-- The homomorphism `k((t)) → k'((u))` extending the constants and sending `t` to `u ^ n`:
`∑ aᵢ tⁱ ↦ ∑ aᵢ u^(n i)`. -/
def laurentKummerMap : LaurentSeries k →+* LaurentSeries k' :=
  (HahnSeries.embDomainRingHom (n • AddMonoidHom.id ℤ)
    (fun a b h => by
      have h' : (n : ℤ) * a = n * b := by simpa using h
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)) h')
    (fun a b => by
      have hn : (0 : ℤ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
      simp only [AddMonoidHom.smul_apply, AddMonoidHom.id_apply, nsmul_eq_mul]
      exact ⟨fun h => le_of_mul_le_mul_left h hn, fun h => mul_le_mul_of_nonneg_left h hn.le⟩)).comp
    { toFun := fun x => x.map (algebraMap k k')
      map_one' := by
        ext i
        simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
        split_ifs <;> simp
      map_mul' := fun x y => HahnSeries.map_mul (algebraMap k k' : k →ₙ+* k')
      map_zero' := by ext; simp
      map_add' := fun x y => HahnSeries.map_add (algebraMap k k' : k →+ k') }

theorem laurentKummerMap_single (i : ℤ) (c : k) :
    laurentKummerMap k k' n (HahnSeries.single i c) =
      HahnSeries.single (n * i) (algebraMap k k' c) := by
  have hmap : (HahnSeries.single i c).map (algebraMap k k') =
      (HahnSeries.single i (algebraMap k k' c) : LaurentSeries k') := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [HahnSeries.coeff_single_of_ne hj]
  change HahnSeries.embDomain _ ((HahnSeries.single i c).map (algebraMap k k')) = _
  rw [hmap, HahnSeries.embDomain_single]
  refine congrArg (fun j => (HahnSeries.single j (algebraMap k k' c) : LaurentSeries k')) ?_
  change (n • AddMonoidHom.id ℤ) i = _
  simp

/-- The homomorphism `endField k → k'((u))` of the end field: the constants extend and the
uniformizer `t` goes to `u ^ n`. -/
def endKummerMap : endField k →+* LaurentSeries k' :=
  (laurentKummerMap k k' n).comp (endField k).val.toRingHom

theorem endKummerMap_constant (c : k) :
    endKummerMap k k' n (((endRing k).subtype.comp (endConstantHom k)) c) =
      HahnSeries.C (algebraMap k k' c) := by
  change laurentKummerMap k k' n (algebraMap (RatFunc k) (LaurentSeries k)
    (algebraMap k (RatFunc k) c)) = _
  rw [algebraMap_ratFunc_algebraMap, HahnSeries.ofPowerSeries_C]
  exact (laurentKummerMap_single k k' n 0 c).trans (by simp)

theorem endKummerMap_endUniformizer (e : FourierEnd) :
    endKummerMap k k' n ((endUniformizer k e : endRing k) : endField k) =
      (laurentUnit k' : LaurentSeries k') ^ n := by
  change laurentKummerMap k k' n (algebraMap (RatFunc k) (LaurentSeries k) RatFunc.X) = _
  rw [algebraMap_ratFunc_X, HahnSeries.ofPowerSeries_X, laurentKummerMap_single,
    laurentUnit_val, HahnSeries.single_pow]
  simp

end EndField

section Square

variable (k k' : Type u) [Field k] [Field k'] [Algebra k k'] (n : ℕ) [NeZero n] (e : FourierEnd)

/-- The coordinate `t ^ ε` of the punctured end is not zero. -/
theorem endLineCoordinate_ne_zero : endLineCoordinate k e ≠ 0 := by
  refine zpow_ne_zero _ ?_
  intro h
  exact RatFunc.X_ne_zero
    ((map_eq_zero_iff _ (algebraMap (RatFunc k) (endField k)).injective).mp h)

/-- The coordinate `t ^ ε` of the punctured end, as a unit of the end field. -/
def endLineUnit : (endField k)ˣ :=
  Units.mk0 (endLineCoordinate k e) (endLineCoordinate_ne_zero k e)

/-- The map of the punctured end trait to `𝔾_m` is attached to the constants and the unit
`t ^ ε`. -/
theorem puncturedEndToGm_eq_gmSpecHom :
    puncturedEndToGm k e =
      gmSpecHom ((endRing k).subtype.comp (endConstantHom k)) (endLineUnit k e) :=
  gm_hom_ext (by rw [puncturedEndToGm_comp_gmStructure, gmSpecHom_comp_gmStructure]; rfl)
    (by rw [puncturedEndToGm_appTop_gmCoordinate, gmSpecHom_appTop_gmCoordinate]; rfl)

omit [NeZero n] in
/-- The composite `Spec k'((u)) → 𝔾_m,k' → 𝔾_m,k` is attached to the constants and the unit
`u ^ (ε n)`. -/
theorem laurentLoc_comp_kummerConstantMap_eq :
    laurentLoc k' ≫ kummerConstantMap k k' n e =
      gmSpecHom ((HahnSeries.C : k' →+* LaurentSeries k').comp (algebraMap k k'))
        (laurentUnit k' ^ (e.coordinateExponent * n)) := by
  refine gm_hom_ext ?_ ?_
  · rw [Category.assoc, kummerConstantMap_comp_gmStructure, laurentLoc,
      gmSpecHom_comp_gmStructure_assoc, gmSpecHom_comp_gmStructure, ← Spec.map_comp]
    rfl
  · have hu : Units.map (laurentLoc k').appTop.hom.toMonoidHom (gmUnit k') =
        Units.map (Scheme.ΓSpecIso (.of (LaurentSeries k'))).inv.hom.toMonoidHom
          (laurentUnit k')⁻¹ :=
      Units.ext (gmSpecHom_appTop_gmCoordinate _ _)
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, kummerConstantMap_appTop_gmCoordinate,
      gmSpecHom_appTop_gmCoordinate]
    have h := congrArg (fun a : Γ(Spec (.of (LaurentSeries k')), ⊤)ˣ =>
        (a : Γ(Spec (.of (LaurentSeries k')), ⊤)))
      (map_zpow (Units.map (laurentLoc k').appTop.hom.toMonoidHom) (gmUnit k')
        (-e.coordinateExponent * n))
    have hexp : (laurentUnit k')⁻¹ ^ (-e.coordinateExponent * n) =
        laurentUnit k' ^ (e.coordinateExponent * n) := by
      rw [inv_zpow', neg_mul, neg_neg]
    rw [hu, ← map_zpow, hexp] at h
    exact h

/-- **The end of the Kummer and constant-extension cover.** The composite
`Spec k'((u)) → 𝔾_m,k' → 𝔾_m,k` factors through the punctured end trait at `e` by the map
`endKummerMap` of the end field. -/
theorem laurentLoc_comp_kummerConstantMap :
    laurentLoc k' ≫ kummerConstantMap k k' n e =
      Spec.map (CommRingCat.ofHom (endKummerMap k k' n)) ≫ puncturedEndToGm k e := by
  rw [laurentLoc_comp_kummerConstantMap_eq, puncturedEndToGm_eq_gmSpecHom, specMap_comp_gmSpecHom]
  have h1 : (HahnSeries.C : k' →+* LaurentSeries k').comp (algebraMap k k') =
      (endKummerMap k k' n).comp ((endRing k).subtype.comp (endConstantHom k)) :=
    RingHom.ext fun c => (endKummerMap_constant k k' n c).symm
  have h2 : laurentUnit k' ^ (e.coordinateExponent * n) =
      Units.map (endKummerMap k k' n).toMonoidHom (endLineUnit k e) := by
    apply Units.ext
    change ((laurentUnit k' ^ (e.coordinateExponent * n) : (LaurentSeries k')ˣ) :
      LaurentSeries k') = endKummerMap k k' n (endLineCoordinate k e)
    rw [endLineCoordinate, map_zpow₀, endKummerMap_endUniformizer, Units.val_zpow_eq_zpow_val,
      ← zpow_natCast, ← zpow_mul, mul_comm]
  rw [h1, h2]
  rfl

end Square

section Points

/-- A homomorphism `j : K → Λ` of fields extends to a homomorphism from the algebraic closure
of an algebraic extension `Ω` of `K` to the algebraic closure of `Λ`. -/
theorem exists_ringHom_algebraicClosure_extending {K Ω Λ : Type u} [Field K] [Field Ω] [Field Λ]
    [Algebra K Ω] [Algebra.IsAlgebraic K Ω] (j : K →+* Λ) :
    ∃ ψ : AlgebraicClosure Ω →+* AlgebraicClosure Λ, ∀ a : K,
      ψ (algebraMap K (AlgebraicClosure Ω) a) = algebraMap Λ (AlgebraicClosure Λ) (j a) := by
  let _ : Algebra K (AlgebraicClosure Λ) :=
    ((algebraMap Λ (AlgebraicClosure Λ)).comp j).toAlgebra
  have : Algebra.IsAlgebraic K (AlgebraicClosure Ω) := Algebra.IsAlgebraic.trans K Ω _
  let ψ : AlgebraicClosure Ω →ₐ[K] AlgebraicClosure Λ := IsAlgClosed.lift
  exact ⟨ψ.toRingHom, fun a => ψ.commutes a⟩

variable (k k' : Type u) [Field k] [Field k'] [Algebra k k'] (n : ℕ) [NeZero n] (e : FourierEnd)

/-- The end field homomorphism `endField k → k'((u))` extends to the algebraic closures of the
separable generic closure and of `k'((u))`. -/
theorem exists_endClosureLaurentMap :
    ∃ ψ : AlgebraicClosure (endGenericClosure k) →+* AlgebraicClosure (LaurentSeries k'),
      ∀ a : endField k,
        ψ (algebraMap (endField k) (AlgebraicClosure (endGenericClosure k)) a) =
          algebraMap (LaurentSeries k') (AlgebraicClosure (LaurentSeries k'))
            (endKummerMap k k' n a) := by
  have h1 : Algebra.IsSeparable (endField k) (endGenericClosure k) :=
    (endGenericClosure_isSepClosure k).separable
  have h2 : Algebra.IsAlgebraic (endField k) (endGenericClosure k) := inferInstance
  exact exists_ringHom_algebraicClosure_extending (endKummerMap k k' n)

/-- A chosen extension of `endKummerMap` to the algebraic closures. -/
def endClosureLaurentMap :
    AlgebraicClosure (endGenericClosure k) →+* AlgebraicClosure (LaurentSeries k') :=
  (exists_endClosureLaurentMap k k' n).choose

theorem endClosureLaurentMap_algebraMap (a : endField k) :
    endClosureLaurentMap k k' n
        (algebraMap (endField k) (AlgebraicClosure (endGenericClosure k)) a) =
      algebraMap (LaurentSeries k') (AlgebraicClosure (LaurentSeries k'))
        (endKummerMap k k' n a) :=
  (exists_endClosureLaurentMap k k' n).choose_spec a

/-- The geometric point `Spec k'((u))^alg → Spec k'((u))`. -/
abbrev laurentPoint :
    Spec (.of (AlgebraicClosure (LaurentSeries k'))) ⟶ Spec (.of (LaurentSeries k')) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (LaurentSeries k') (AlgebraicClosure (LaurentSeries k'))))

/-- The geometric point of `Spec k'((u))`, mapped to the punctured end trait, is the geometric
point of the end trait extended along `endClosureLaurentMap`. -/
theorem laurentPoint_comp_specMap_endKummerMap :
    laurentPoint k' ≫ Spec.map (CommRingCat.ofHom (endKummerMap k k' n)) =
      Spec.map (CommRingCat.ofHom (endClosureLaurentMap k k' n)) ≫
        fieldGeometricPoint (endField k) (endGenericClosure k) := by
  rw [fieldGeometricPoint_eq_specAlgebraMap, Scheme.specAlgebraMap, ← Spec.map_comp,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun a => (endClosureLaurentMap_algebraMap k k' n a).symm

/-- The geometric point of `Spec k'((u))`, mapped to `𝔾_m,k` through the Kummer and
constant-extension cover, is the geometric point of the end `e` extended along
`endClosureLaurentMap`. -/
theorem laurentPoint_comp_laurentLoc_comp_kummerConstantMap :
    (laurentPoint k' ≫ laurentLoc k') ≫ kummerConstantMap k k' n e =
      Spec.map (CommRingCat.ofHom (endClosureLaurentMap k k' n)) ≫ gmEndPoint k e := by
  rw [Category.assoc, laurentLoc_comp_kummerConstantMap, ← Category.assoc,
    laurentPoint_comp_specMap_endKummerMap, Category.assoc]

end Points

end Langlands.Henniart.Laumon
