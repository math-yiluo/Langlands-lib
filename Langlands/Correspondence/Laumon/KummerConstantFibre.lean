import Langlands.Correspondence.Laumon.KummerConstantMap
import Langlands.Correspondence.Laumon.CoverStabilizer
import Langlands.Correspondence.Laumon.TameCoverFibres

/-!
# The fibre of the Kummer and constant-extension cover at an end

For fields `k ⊆ k'`, an exponent `n` and an end `e`, the map
`kummerConstantMap k k' n e : 𝔾_m,k' → 𝔾_m,k` of
`Langlands.Correspondence.Laumon.KummerConstantMap` (the composite of a power map and the
extension of constants used in Katz 1986, Lemma (1.3.2), p. 75, and the proof of (1.4.1), p. 77)
is a finite étale cover of `𝔾_m,k` when `n` is invertible in `k'` and `k'` is finite separable
over `k` (`kummerConstantCover`). This module describes its fibre at the geometric point of an
end `e₀` of `𝔾_m,k`: the points are the pairs of a homomorphism `c : k' → Ω̄` extending the
constants and a unit `a` of `Ω̄` with `a ^ (-ε n) = t ^ ε₀` (`exists_eq_gmSpecHom_of_fiber`), the
local monodromy acts on these pairs through the Galois action on `Ω̄`
(`gmLocalMonodromy_smul_eq_self_iff`), and for a perfect field `k` the cover is tame at every
end (`isTameCoverAt_kummerConstantCover`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial Scheme.FiniteEtale

namespace Langlands.Henniart.Laumon

section Comp

variable (k k' : Type u) [Field k] [Field k'] [Algebra k k'] (n : ℕ) (e : FourierEnd)

/-- The morphism `Spec A → 𝔾_m,k'` attached to `c : k' → A` and a unit `a`, followed by the
Kummer and constant-extension map, is attached to the restriction of `c` to `k` and the unit
`a ^ (-ε n)`. -/
theorem gmSpecHom_comp_kummerConstantMap {A : Type u} [CommRing A] (c : k' →+* A) (a : Aˣ) :
    gmSpecHom c a ≫ kummerConstantMap k k' n e =
      gmSpecHom (c.comp (algebraMap k k')) (a ^ (-e.coordinateExponent * n)) := by
  refine gm_hom_ext ?_ ?_
  · rw [Category.assoc, kummerConstantMap_comp_gmStructure, gmSpecHom_comp_gmStructure_assoc,
      gmSpecHom_comp_gmStructure, ← Spec.map_comp]
    rfl
  · have hu : Units.map (gmSpecHom c a).appTop.hom.toMonoidHom (gmUnit k') =
        Units.map (Scheme.ΓSpecIso (.of A)).inv.hom.toMonoidHom a :=
      Units.ext (gmSpecHom_appTop_gmCoordinate _ _)
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, kummerConstantMap_appTop_gmCoordinate,
      gmSpecHom_appTop_gmCoordinate]
    have h := congrArg (fun a' : Γ(Spec (.of A), ⊤)ˣ => (a' : Γ(Spec (.of A), ⊤)))
      (map_zpow (Units.map (gmSpecHom c a).appTop.hom.toMonoidHom) (gmUnit k')
        (-e.coordinateExponent * n))
    rw [hu, ← map_zpow] at h
    exact h

end Comp

section EndPoint

variable (k : Type u) [Field k]

/-- The coordinate `t ^ ε` of the end `e`, as a unit of `Ω̄`, the algebraic closure of the
separable generic closure. -/
abbrev endPointUnit (e : FourierEnd) : (AlgebraicClosure (endGenericClosure k))ˣ :=
  Units.map (algebraMap (endField k) (AlgebraicClosure (endGenericClosure k))) (endLineUnit k e)

/-- The geometric point of `𝔾_m` at the end `e` is attached to the constants and the unit
`t ^ ε`. -/
theorem gmEndPoint_eq_gmSpecHom (e : FourierEnd) :
    gmEndPoint k e = gmSpecHom (endPointConstantHom k) (endPointUnit k e) := by
  rw [gmEndPoint, fieldGeometricPoint_eq_specAlgebraMap, Scheme.specAlgebraMap,
    puncturedEndToGm_eq_gmSpecHom, specMap_comp_gmSpecHom]

end EndPoint

/-- An integer that is not zero in an extension `K'` of a field `K` is prime to the
characteristic of `K`. -/
theorem not_ringChar_dvd_of_neZero (K K' : Type*) [Field K] [Field K'] [Algebra K K'] (n : ℕ)
    [NeZero (n : K')] : ¬ ringChar K ∣ n := fun h =>
  NeZero.ne (n : K') (by
    have h0 : (n : K) = 0 := (CharP.cast_eq_zero_iff K (ringChar K) n).mpr h
    rw [← map_natCast (algebraMap K K'), h0, map_zero])

section Fibre

variable (k k' : Type u) [Field k] [Field k'] [Algebra k k'] (n : ℕ) (e : FourierEnd)
  [NeZero (n : k')] [Module.Finite k k'] [Algebra.IsSeparable k k']

/-- The Kummer and constant-extension map `𝔾_m,k' → 𝔾_m,k`, for `k'` finite separable over `k`
and `n` not zero in `k'`, as a finite étale cover of `𝔾_m,k`. -/
def kummerConstantCover : (gmOpen k : Scheme.{u}).FiniteEtale :=
  ofFiniteEtaleHom (kummerConstantMap k k' n e)

variable {k k' n e}

/-- **Points of the fibre at an end.** A point of the fibre of the Kummer and constant-extension
cover at the geometric point of the end `e₀` is the morphism attached to a homomorphism
`c : k' → Ω̄` extending the constants and a unit `a` with `a ^ (-ε n) = t ^ ε₀`. -/
theorem exists_eq_gmSpecHom_of_fiber {e₀ : FourierEnd}
    (z : (fiber (gmEndPoint k e₀)).obj (kummerConstantCover k k' n e)) :
    ∃ (c : k' →+* AlgebraicClosure (endGenericClosure k))
      (a : (AlgebraicClosure (endGenericClosure k))ˣ),
      z.left = gmSpecHom c a ∧ c.comp (algebraMap k k') = endPointConstantHom k ∧
        a ^ (-e.coordinateExponent * n) = endPointUnit k e₀ := by
  obtain ⟨c, a, hz⟩ := exists_eq_gmSpecHom
    (show Spec (.of (AlgebraicClosure (endGenericClosure k))) ⟶ (gmOpen k' : Scheme.{u}) from
      z.left)
  have h : gmSpecHom c a ≫ kummerConstantMap k k' n e = gmEndPoint k e₀ :=
    hz ▸ fiber_left_comp _ z
  rw [gmSpecHom_comp_kummerConstantMap, gmEndPoint_eq_gmSpecHom] at h
  exact ⟨c, a, hz, (gmSpecHom_injective h).1, (gmSpecHom_injective h).2⟩

/-- **The local monodromy on the fibre.** The local monodromy of `σ` at the end `e₀` fixes the
point attached to `c` and `a` if and only if the extension `σ̄` of `σ` to `Ω̄` fixes the values
of `c` and the unit `a`. -/
theorem gmLocalMonodromy_smul_eq_self_iff {e₀ : FourierEnd}
    (σ : Gal(endGenericClosure k/endField k))
    (z : (fiber (gmEndPoint k e₀)).obj (kummerConstantCover k k' n e))
    {c : k' →+* AlgebraicClosure (endGenericClosure k)}
    {a : (AlgebraicClosure (endGenericClosure k))ˣ} (hz : z.left = gmSpecHom c a) :
    gmLocalMonodromy k e₀ σ • z = z ↔
      (∀ x, fieldGaloisLift (endField k) (endGenericClosure k) σ (c x) = c x) ∧
        fieldGaloisLift (endField k) (endGenericClosure k) σ (a : AlgebraicClosure _) = a := by
  have key : (gmLocalMonodromy k e₀ σ • z).left =
      gmSpecHom ((fieldGaloisLift (endField k) (endGenericClosure k) σ :
          AlgebraicClosure (endGenericClosure k) →+* AlgebraicClosure (endGenericClosure k)).comp c)
        (Units.map (fieldGaloisLift (endField k) (endGenericClosure k) σ :
          AlgebraicClosure (endGenericClosure k) →+* AlgebraicClosure (endGenericClosure k)) a) := by
    rw [gmLocalMonodromy_smul_left, endGaloisSpec]
    exact (congrArg (Spec.map _ ≫ ·) hz).trans (specMap_comp_gmSpecHom _ _ _)
  constructor
  · intro h
    have h1 := key.symm.trans ((congrArg (fun w => w.left) h).trans hz)
    obtain ⟨h2, h3⟩ := gmSpecHom_injective h1
    exact ⟨fun x => RingHom.congr_fun h2 x, congrArg Units.val h3⟩
  · rintro ⟨h2, h3⟩
    refine fiber_ext _ (key.trans (Eq.trans ?_ hz.symm))
    congr 1
    · exact RingHom.ext h2
    · exact Units.ext h3

omit [NeZero (n : k')] [Algebra.IsSeparable k k'] in
/-- Let `k` be a perfect field and `k'` a finite extension of `k`. An automorphism of the
separable generic closure fixing the constants `endConstants k`, extended to `Ω̄`, fixes the
values of every homomorphism `c : k' → Ω̄` extending the constants of `k`. -/
theorem fieldGaloisLift_apply_eq_of_comp_eq [PerfectField k]
    (σ : Gal(endGenericClosure k/endField k)) (hσ : ∀ c' ∈ endConstants k, σ c' = c')
    {c : k' →+* AlgebraicClosure (endGenericClosure k)}
    (hc : c.comp (algebraMap k k') = endPointConstantHom k) (x : k') :
    fieldGaloisLift (endField k) (endGenericClosure k) σ (c x) = c x := by
  refine fieldGaloisLift_eq_self_of_eval₂_eq_zero k σ hσ (c x) (minpoly k x)
    (minpoly.monic (Algebra.IsIntegral.isIntegral x)) ?_
  rw [← hc, ← Polynomial.hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]

omit [Field k'] [Algebra k k'] [NeZero (n : k')] [Module.Finite k k'] [Algebra.IsSeparable k k'] in
/-- For `n ≥ 1` prime to the characteristic and a unit `a` of `Ω̄` with `a ^ (-ε n) = t ^ ε₀`,
the element `a ^ (-ε)` is the image of an element of the tame closure of the end field. -/
theorem exists_mem_endTameField_of_zpow_eq (hn0 : n ≠ 0) (hn : ¬ ringChar k ∣ n)
    {e₀ : FourierEnd} {a : (AlgebraicClosure (endGenericClosure k))ˣ}
    (ha : a ^ (-e.coordinateExponent * n) = endPointUnit k e₀) :
    ∃ ϖ ∈ endTameField k, endClosureInclusion k ϖ =
      ((a ^ (-e.coordinateExponent) : (AlgebraicClosure (endGenericClosure k))ˣ) :
        AlgebraicClosure (endGenericClosure k)) := by
  have : NeZero n := ⟨hn0⟩
  refine exists_mem_endTameField_of_pow_eq k e₀ n hn _ ?_
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, ha]
  rfl

/-- **The Kummer and constant-extension cover is tame at every end**, for a perfect field `k`, a
finite separable extension `k'` and an exponent `n` that is not zero in `k'`. -/
theorem isTameCoverAt_kummerConstantCover [PerfectField k] (e₀ : FourierEnd) :
    IsTameCoverAt k e₀ (kummerConstantCover k k' n e) := by
  intro σ hσ z
  obtain ⟨c, a, hz, hc, ha⟩ := exists_eq_gmSpecHom_of_fiber z
  have hfix : ∀ x ∈ endTameField k, σ x = x := fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ x hx
  rw [gmLocalMonodromy_smul_eq_self_iff σ z hz]
  refine ⟨fun x => fieldGaloisLift_apply_eq_of_comp_eq σ
    (fun c' hc' => hfix c' (endConstants_le_endTameField k c' hc')) hc x, ?_⟩
  obtain ⟨ϖ, hϖ, hw⟩ := exists_mem_endTameField_of_zpow_eq
    (fun h => NeZero.ne (n : k') (by rw [h, Nat.cast_zero])) (not_ringChar_dvd_of_neZero k k' n) ha
  have h1 : fieldGaloisLift (endField k) (endGenericClosure k) σ
      ((a ^ (-e.coordinateExponent) : (AlgebraicClosure (endGenericClosure k))ˣ) :
        AlgebraicClosure (endGenericClosure k)) =
      ((a ^ (-e.coordinateExponent) : (AlgebraicClosure (endGenericClosure k))ˣ) :
        AlgebraicClosure (endGenericClosure k)) := by
    rw [← hw, endClosureInclusion, fieldGaloisLift_algebraMap, hfix ϖ hϖ]
  have h2 : (a : AlgebraicClosure (endGenericClosure k)) =
      ((a ^ (-e.coordinateExponent) : (AlgebraicClosure (endGenericClosure k))ˣ) :
        AlgebraicClosure (endGenericClosure k)) ^ (-e.coordinateExponent) := by
    rw [← Units.val_zpow_eq_zpow_val, ← zpow_mul, neg_mul_neg,
      FourierEnd.coordinateExponent_mul_self, zpow_one]
  rw [h2, map_zpow₀, h1]

end Fibre

end Langlands.Henniart.Laumon
