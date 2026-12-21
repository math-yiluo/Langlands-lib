import Langlands.Endoscopy.Weighted.ScalarWeights
import Langlands.Geometry.Building.KPApartmentGaloisTransport

noncomputable section

namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Plancherel
open GroupScheme.GaloisPointComparison Nonstandard
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj RationalLie Pointwise

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

namespace LeviExtension

variable {G M : GroupScheme (Spec (CommRingCat.of F))}
    {G' M' : GroupScheme (Spec (CommRingCat.of K))} {i : M ⟶ G} {j : M' ⟶ G'}
    {E : LeviExtension i j}

local notation "bc" => GroupScheme.baseChange (baseMap F K)
local notation "eG" => rationalPoints.map E.ambient.hom

private theorem points_comp {H₁ H₂ H₃ : GroupScheme (Spec (CommRingCat.of K))}
    (f : H₁ ⟶ H₂) (g : H₂ ⟶ H₃) (x : rationalPoints H₁) :
    rationalPoints.map g (rationalPoints.map f x) = rationalPoints.map (f ≫ g) x := by
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

private theorem height_restrict (f : M' ⟶ G') (x : rationalPoints M') (χ : rationalCharacters G') :
    valuationHeight G' (rationalPoints.map f x) χ =
      valuationHeight M' x (characterRestrict f χ) := by
  simp only [valuationHeight, AddMonoidHom.neg_apply, AddMonoidHom.comp_apply,
    rationalCharacterValuation_characterRestrict]

/-- The valuation height on extended characters is fixed by order-preserving automorphisms. -/
theorem valuationHeight_conjugate (σ : K ≃ₐ[F] K) (hσ : ∀ x : K, FML.ord K (σ x) = FML.ord K x)
    (x : rationalPoints (baseChanged F K M)) (χ : rationalCharacters M) :
    valuationHeight (baseChanged F K M) (rationalConjugate F K M σ x)
        (rationalCharacters.baseChange (baseMap F K) χ) =
      valuationHeight (baseChanged F K M) x (rationalCharacters.baseChange (baseMap F K) χ) := by
  let χ' := rationalCharacters.baseChange (baseMap F K) χ
  have he : (rationalCharacterValuation (baseChanged F K M) (rationalConjugate F K M σ x)).toAdd χ' =
      (rationalCharacterValuation (baseChanged F K M) x).toAdd χ' := by
    apply WithTop.coe_injective
    unfold χ'
    rw [← rationalCharacterValuation_ord, ← rationalCharacterValuation_ord,
      rationalCharacterEval_conjugate]
    exact hσ (rationalCharacterEval χ' x)
  simp only [valuationHeight, AddMonoidHom.neg_apply, AddMonoidHom.comp_apply, he, χ']

variable [ValuativeRel F] {B : IntegralModel ↥𝒪[F] F G} {B' : IntegralModel ↥𝒪[K] K G'}
    {C : LocalParabolic B i} {D : LocalParabolic B' j} [IsAffineHom G'.X.hom]

/-- The upper integral subgroup in the coordinates of the base changed group. -/
def upperIntegralPoints (E : LeviExtension i j) (B' : IntegralModel ↥𝒪[K] K G') :
    Subgroup (rationalPoints (baseChanged F K G)) :=
  B'.integralPoints.comap (rationalPoints.map E.ambient.hom)

private theorem Matches.eval (h : E.Matches C D) (g : rationalPoints (baseChanged F K G))
    (y : rationalPoints (baseChanged F K C.P))
    (hy : eG ((rationalPoints.map ((bc).map C.p) y)⁻¹ * g) ∈ B'.integralPoints)
    (χ : rationalCharacters M) :
    D.height (eG g) (E.character χ) = valuationHeight (baseChanged F K C.P) y
      (rationalCharacters.baseChange (baseMap F K) (characterRestrict C.retract χ)) := by
  obtain ⟨φ, ψ, hφ, hl, hψ⟩ := h.factors
  have hz : (rationalPoints.map D.p (rationalPoints.map φ y))⁻¹ * eG g ∈ B'.integralPoints := by
    rw [points_comp, hφ, ← points_comp, ← map_inv, ← map_mul]
    exact hy
  rw [D.height_eq _ _ hz, height_restrict D.retract, retract_character ψ hl,
    ← height_restrict ψ, points_comp, hψ]
  simp [rationalPoints.map_apply]

/-- A matching upper chart has invariant heights on extended characters, even
at upper points that need not descend. -/
theorem Matches.height_conjugate (h : E.Matches C D) (σ : K ≃ₐ[F] K)
    (hσ : ∀ x : K, FML.ord K (σ x) = FML.ord K x)
    (hint : ∀ x ∈ E.upperIntegralPoints B', rationalConjugate F K G σ x ∈ E.upperIntegralPoints B')
    (g : rationalPoints (baseChanged F K G)) (χ : rationalCharacters M) :
    D.height (eG (rationalConjugate F K G σ g)) (E.character χ) = D.height (eG g) (E.character χ) := by
  obtain ⟨_, ⟨x, rfl⟩, k, hk, hg⟩ := Set.eq_univ_iff_forall.mp D.covering (eG g)
  have hx : rationalPoints.map (D.p ≫ E.ambient.inv) x ∈
      (SubgroupFunctor.range ((bc).map C.p)).carrier (Over.mk (𝟙 _)) := by
    rw [show SubgroupFunctor.range ((bc).map C.p) = _ from h]
    exact ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp hx
  change rationalPoints.map ((bc).map C.p) y = rationalPoints.map (D.p ≫ E.ambient.inv) x at hy
  have h₁ : eG ((rationalPoints.map ((bc).map C.p) y)⁻¹ * g) ∈ B'.integralPoints := by
    rw [map_mul, map_inv, hy, points_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      ← hg, inv_mul_cancel_left]
    exact hk
  have h₂ : eG (rationalConjugate F K G σ ((rationalPoints.map ((bc).map C.p) y)⁻¹ * g)) ∈
      B'.integralPoints := hint _ h₁
  rw [map_mul, map_inv, rationalConjugate_map] at h₂
  rw [h.eval _ _ h₂, h.eval _ _ h₁, valuationHeight_conjugate σ hσ]

end LeviExtension

namespace TorusAlignment

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient K Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S} {C' : LocalLevi π' ρ S}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {E : LeviExtension C.i C'.i} (A : TorusAlignment C C' E)
    (U : LocalLieFamily C e) (U' : LocalLieFamily C' e)

local notation "eG" => rationalPoints.map E.ambient.hom

include A U in
/-- The Arthur weight of any upper coset is invariant under coefficient conjugation
transported to the upper group. -/
theorem weight_conjugate (σ : K ≃ₐ[F] K) (hσ : ∀ x : K, FML.ord K (σ x) = FML.ord K x)
    (hint : ∀ x ∈ E.upperIntegralPoints C'.B,
      rationalConjugate F K C.G σ x ∈ E.upperIntegralPoints C'.B)
    (a' : RegularParameter π' ρ S) (c' : LeviClasses (U'.y a'))
    (g : rationalPoints (baseChanged F K C.G)) :
    arthurWeight (U'.family.data a').μ
        ((U'.family.data a').Y c' (Quotient.mk _ (eG (rationalConjugate F K C.G σ g)))) =
      arthurWeight (U'.family.data a').μ ((U'.family.data a').Y c' (Quotient.mk _ (eG g))) := by
  rw [U'.weight, U'.weight]
  apply congrArg (pairedProjectedWeight (relativeFlat e ρ S Set.univ))
  funext s
  apply congrArg Subtype.val
  let hr := rank_eq U U'
  let p := E.chartEquiv C.parabolics C'.parabolics C.redG C'.redG C.redM hr
  obtain ⟨t, rfl⟩ := p.surjective s
  have h := E.matches_chartEquiv C.parabolics C'.parabolics C.redG C'.redG C.redM hr t
  let y := (-(C'.parabolics.chart (p t)).height (eG g)).comp E.character
  exact (A.lift_eq U U' y _ (fun χ => congrArg Neg.neg
    (h.height_conjugate σ hσ hint g χ))).trans (A.lift_eq U U' y _ (fun _ => rfl)).symm

end TorusAlignment
end Langlands.Endoscopy.Weighted
