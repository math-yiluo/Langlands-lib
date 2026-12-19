import Langlands.Endoscopy.Weighted.HenselianFixedCoset
import Langlands.GroupScheme.HenselianIwasawaFactorization
import Langlands.GroupScheme.Dynamic.Uniqueness
import Langlands.GroupScheme.Dynamic.Decomposition
import Langlands.GroupScheme.Dynamic.Functoriality
import Langlands.GroupScheme.EndomorphismFixedSubgroup

/-! # The fixed-coset assertion over a strictly Henselian ring from its four ingredients -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme

universe u

/-- The neutral fixed group is fixed: `i ≫ α = i`. -/
theorem IsConnectedFixed.comp_eq {F : Type u} [Field F]
    {G D : GroupScheme (Spec (CommRingCat.of F))} {α : Aut G} {i : D ⟶ G}
    (hi : IsConnectedFixed α i) : i ≫ α.asIso.hom = i := by
  obtain ⟨-, C, g, j, ⟨-, hrange⟩, -, hj⟩ := hi
  have hg : g ≫ α.asIso.hom = g :=
    (range_le_endomorphismFixedSubgroup_iff α.asIso.hom g).mp hrange.le
  rw [← hj, Category.assoc, hg]

/-- The generic fibre of `χ ≫ e` for a model morphism `e` over `i` factors through `i`. -/
theorem baseChangeCocharacter_comp_modelHom {R K : Type u} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {G D : GroupScheme (Spec (CommRingCat.of K))}
    {M : IntegralModel R K G} {N : IntegralModel R K D} {i : D ⟶ G} (e : N.Hom M i)
    (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ N.group) :
    Dynamic.baseChangeCocharacter (Spec.algebraMap R K) (χ ≫ e.hom) ≫ M.genericIso.hom =
      (Dynamic.baseChangeCocharacter (Spec.algebraMap R K) χ ≫ N.genericIso.hom) ≫ i := by
  simp only [Dynamic.baseChangeCocharacter, Functor.map_comp, Category.assoc, e.generic_comm]

/-- The fixed-coset assertion over a strictly Henselian discrete valuation ring follows from
integrality of limits and the regular-cocharacter, torus and unipotent cases, through the
integral Iwasawa factorization `x = q k` with `q ∈ P_G(λ)(K)`. -/
theorem henselianFixedCosetReduction : HenselianFixedCosetReductionStatement.{u} := by
  intro hB hA hC hD R K _ _ _ _ _ _ _ _ _ _ G hG M hM α m hm hmR hαm hf D i hi N e hN he x hx
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨f, hfiso⟩ := hf
  have hfix : i ≫ α.asIso.hom = i := hi.comp_eq
  obtain ⟨χN, T, t, hT, htc, hrep⟩ := hA R K G hG M hM α m hm hαm D i hi N e hN he
  clear hA
  obtain ⟨lam, hlam⟩ : ∃ lam, Dynamic.baseChangeCocharacter (Spec.algebraMap R K)
      (χN ≫ e.hom) ≫ M.genericIso.hom = lam := ⟨_, rfl⟩
  have hlamα : lam ≫ α.asIso.hom = lam := by
    rw [← hlam, baseChangeCocharacter_comp_modelHom e χN, Category.assoc, hfix]
  have hB' := hB R K G M (χN ≫ e.hom) lam hlam
  clear hB
  have hC' := hC R K G hG M hM α ⟨f, hfiso⟩ D i hi (χN ≫ e.hom) lam hlam hlamα
    ⟨T, t, hT, htc, hlam ▸ hrep⟩
  clear hC
  have hD' := hD R K G hG M hM α m hm hmR hαm ⟨f, hfiso⟩ D i hi (χN ≫ e.hom) lam hlam hlamα
  clear hD
  obtain ⟨κ, hκ, p, hp, hxp⟩ :=
    HenselianParabolicCovering.exists_integral_mul_parabolic M hM (χN ≫ e.hom) hlam x⁻¹
  -- the action of `α` on limits
  have haj : ∀ d : rationalPoints D,
      rationalPoints.map α.asIso.hom (rationalPoints.map i d) = rationalPoints.map i d :=
    fun d => by
      change (d ≫ i.hom.hom) ≫ α.asIso.hom.hom.hom = d ≫ i.hom.hom
      rw [Category.assoc, ← Grp.comp_hom_hom, hfix]
  have hαlim : ∀ {g l : rationalPoints G}, Dynamic.HasLimit lam g l →
      Dynamic.HasLimit lam (rationalPoints.map α.asIso.hom g)
        (rationalPoints.map α.asIso.hom l) := by
    intro g l h
    have h' := h.comp_hom lam α.asIso.hom
    rw [hlamα] at h'
    exact h'
  have haM : ∀ {k : rationalPoints G}, k ∈ M.integralPoints →
      rationalPoints.map α.asIso.hom k ∈ M.integralPoints :=
    fun hk => f.map_mem_integralPoints hk
  -- the Iwasawa factorization `x = q k`
  obtain ⟨q, rfl⟩ : ∃ q, p = q⁻¹ := ⟨p⁻¹, (inv_inv p).symm⟩
  obtain ⟨k, rfl⟩ : ∃ k, κ = k⁻¹ := ⟨κ⁻¹, (inv_inv κ).symm⟩
  have hk : k ∈ M.integralPoints := by simpa using inv_mem hκ
  have hxqk : x = q * k := by
    rw [← inv_inv x, hxp, ← mul_inv_rev, inv_inv]
  have hq : q ∈ (Dynamic.parabolic lam).carrier (Over.mk (𝟙 _)) := by simpa using inv_mem hp
  obtain ⟨z, hz⟩ := Dynamic.exists_hasLimit lam hq
  -- `q⁻¹ α(q)` is integral, hence so is its limit `z⁻¹ α(z)`
  have hqα : q⁻¹ * rationalPoints.map α.asIso.hom q ∈ M.integralPoints := by
    have h : q⁻¹ * rationalPoints.map α.asIso.hom q =
        k * (x⁻¹ * rationalPoints.map α.asIso.hom x) * (rationalPoints.map α.asIso.hom k)⁻¹ := by
      rw [hxqk, map_mul]
      group
    rw [h]
    exact mul_mem (mul_mem hk hx) (inv_mem (haM hk))
  have hzα : z⁻¹ * rationalPoints.map α.asIso.hom z ∈ M.integralPoints :=
    hB' _ _ hqα (Dynamic.HasLimit.mul lam (Dynamic.HasLimit.inv lam hz) (hαlim hz))
  have hzc : z ∈ (Dynamic.centralizer lam).carrier (Over.mk (𝟙 _)) := hz.mem_centralizer lam
  -- the torus case
  obtain ⟨d, hdc, hdz⟩ := hC' z hzc hzα
  have hwlim : Dynamic.HasLimit lam (rationalPoints.map i d) (rationalPoints.map i d) :=
    Dynamic.hasLimit_of_mem_centralizer lam hdc
  -- the unipotent part
  have hu' : (rationalPoints.map i d)⁻¹ * (q * z⁻¹) * rationalPoints.map i d ∈
      (Dynamic.unipotent lam).carrier (Over.mk (𝟙 _)) := by
    have h := Dynamic.HasLimit.mul lam
      (Dynamic.HasLimit.mul lam (Dynamic.HasLimit.inv lam hwlim)
        (Dynamic.HasLimit.mul lam hz
          (Dynamic.HasLimit.inv lam (Dynamic.hasLimit_of_mem_centralizer lam hzc))))
      hwlim
    rw [Dynamic.mem_unipotent]
    simpa only [mul_inv_cancel, mul_one, inv_mul_cancel] using h
  generalize hw : rationalPoints.map i d = w at hu' hdz
  generalize hu'def : w⁻¹ * (q * z⁻¹) * w = u' at hu'
  have hk' : (w⁻¹ * z) * k ∈ M.integralPoints := mul_mem hdz hk
  generalize hk'def : (w⁻¹ * z) * k = k' at hk'
  have hxw : x = w * u' * k' := by
    rw [hxqk, ← hu'def, ← hk'def]
    group
  have hu'α : u'⁻¹ * rationalPoints.map α.asIso.hom u' ∈ M.integralPoints := by
    have h1 : u' = w⁻¹ * x * k'⁻¹ := by
      rw [hxw]
      group
    have h : u'⁻¹ * rationalPoints.map α.asIso.hom u' =
        k' * (x⁻¹ * rationalPoints.map α.asIso.hom x) * (rationalPoints.map α.asIso.hom k')⁻¹ := by
      rw [h1, map_mul, map_mul, map_inv, map_inv, ← hw, haj, hw]
      group
    rw [h]
    exact mul_mem (mul_mem hk' hx) (inv_mem (haM hk'))
  -- the unipotent case
  obtain ⟨d', hd'⟩ := hD' u' hu' hu'α
  refine ⟨d * d', (rationalPoints.map i d')⁻¹ * u' * k', mul_mem hd' hk', ?_⟩
  rw [map_mul, hw, hxw]
  group

end Langlands.Endoscopy.Weighted
