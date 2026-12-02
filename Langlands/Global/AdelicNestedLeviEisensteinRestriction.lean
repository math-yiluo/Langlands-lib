import Langlands.Global.AdelicRelativeEisensteinShifts
import Langlands.Global.AdelicStandardFamilyPresentation
import Langlands.Global.AdelicEisensteinRationalCosets

/-! # Restriction of a relative Eisenstein series to the target Levi -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily.NestedLeviParabolic

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {L J : StandardIndex F G fam.i fam.ν}
  (t : NestedLeviParabolic fam L J)

local notation "M" => fam.M J
local notation "ι" => map F M G (fam.l J ≫ fam.p J)
local notation "Γ" => rationalImage F (t.inclusion ≫ fam.p J)
local notation "Fun" => (AdelicGroupPoints F G → ℂ)

attribute [local instance] isClosedImmersion_p

omit [NumberField F] in
/-- The parabolic of the intrinsic Levi factors through the smaller ambient parabolic. -/
theorem exists_innerParabolicFactor : ∃ j : t.P ⟶ fam.P L,
    j ≫ fam.p L = t.p ≫ fam.l J ≫ fam.p J := by
  have hp : SubgroupFunctor.range (t.p ≫ fam.l J) ≤ SubgroupFunctor.range t.inclusion := by
    rw [t.pullback_eq]
    intro X x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    rw [SubgroupFunctor.mem_comap]
    refine SubgroupFunctor.mem_range.mpr ⟨y, ?_⟩
    rw [Grp.comp_hom_hom, Category.assoc, Category.assoc, t.section_projection_hom, Category.comp_id]
  have hΓ : SubgroupFunctor.range (t.p ≫ fam.l J ≫ fam.p J) ≤ SubgroupFunctor.range (fam.p L) := by
    intro X x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.mp (hp X (SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩))
    refine SubgroupFunctor.mem_range.mpr ⟨z, ?_⟩
    rw [← t.inclusion_comp, Grp.comp_hom_hom, ← Category.assoc, hz, Category.assoc,
      ← Grp.comp_hom_hom, Category.assoc]
  let hP := (fam.isCompatible L).parabolic.isClosedSubgroup.isRepresentedBy_range
  exact ⟨hP.factorHom _ hΓ, hP.factorHom_comp _ hΓ⟩

/-- Reindex the relative series by the rational cosets of the actual parabolic in `M_J`. -/
theorem relativeEisensteinSeries_eq_tsum_inner (f : Fun)
    (hf : IsLeftInvariantUnder F G Γ f) (g : AdelicGroupPoints F G) :
    t.relativeEisensteinSeries f g = ∑' c : ParabolicRationalCosets F t.p,
      f (ι (Quotient.out c : rationalSubgroup F M).val * g) := by
  let j := (ι).toMonoidHom.comp (rationalSubgroup F M).subtype
  have hj (x : rationalSubgroup F M) : j x ∈ rationalImage F (fam.p J) := by
    obtain ⟨q, hq⟩ := x.property
    change ι x.val ∈ rationalImage F (fam.p J)
    rw [← hq]
    exact rationalImage_comp_le (fam.l J) (fam.p J) ⟨q, rfl⟩
  have hpre (x : rationalSubgroup F M) : j x ∈ Γ ↔ x ∈ parabolicRationalSubgroup F t.p := by
    obtain ⟨q, hq⟩ := x.property
    change ι x.val ∈ Γ ↔ x.val ∈ (rationalSubgroup F t.P).map (map F t.P M t.p).toMonoidHom
    rw [← hq, ← rationalImage_eq_map]
    exact t.leviRational_mem_iff q
  have hsurj : ∀ x ∈ rationalImage F (fam.p J), ∃ a ∈ Γ, ∃ y, x = a * j y := by
    intro x hx
    obtain ⟨a, ha, q, rfl⟩ := t.exists_mul_leviRational x hx
    exact ⟨a, ha, ⟨rational F M q, ⟨q, rfl⟩⟩, rfl⟩
  exact (CosetTransfer.tsum_cosetEquiv j _ _ _ hj hpre hsurj f hf g).symm

variable [IsAffine t.P.X.left] [IsClosedImmersion t.p.hom.hom.left]

/-- The ambient Iwasawa height twist restricts to the intrinsic one, including a fixed
right translate by an element of the ambient compact. -/
theorem heightPower_levi_mul
    {K : Subgroup (AdelicGroupPoints F G)} {KM : Subgroup (AdelicGroupPoints F (fam.M J))}
    (hKL : IsIwasawaCompact (fam.p L) K) (hKM : IsIwasawaCompact t.p KM)
    (j : t.P ⟶ fam.P L) (hj : j ≫ fam.p L = t.p ≫ fam.l J ≫ fam.p J)
    (hKmap : KM ≤ K.comap (ι).toMonoidHom)
    (lam : ComplexCharacterParameter F (fam.P L))
    (m : AdelicGroupPoints F M) (k : K) :
    hKL.heightPower lam (ι m * k.val) = hKM.heightPower (parameterRestrict j lam) m := by
  obtain ⟨q, y, hy, hm⟩ := hKM.exists_eq m
  have hy' : ι y * k.val ∈ K := K.mul_mem (hKmap hy) k.property
  have hm' : map F (fam.P L) G (fam.p L) (map F t.P (fam.P L) j q) * (ι y * k.val) = ι m * k.val := by
    rw [← hm, map_mul, mul_assoc, ← map_comp_apply_of_hom, hj, map_comp_apply_of_hom]
  rw [IsIwasawaCompact.heightPower, IsIwasawaCompact.heightPower, hKL.height_eq hy' hm',
    hKM.height_eq hy hm]
  exact parameterPower_parameterRestrict j lam q |>.symm

variable {K : Subgroup (AdelicGroupPoints F G)} {KM : Subgroup (AdelicGroupPoints F (fam.M J))}
  (hKL : IsIwasawaCompact (fam.p L) K) (hKM : IsIwasawaCompact t.p KM)
  (j : t.P ⟶ fam.P L)

/-- At a point of the target Levi followed by an ambient compact element, a relative series
of twisted sections is the actual Eisenstein series of the restriction to that Levi. -/
def RelativeEisensteinLeviRestrictionStatement : Prop :=
  have := ‹IsAffine t.P.X.left›;
  have := ‹IsClosedImmersion t.p.hom.hom.left›;
  j ≫ fam.p L = t.p ≫ fam.l J ≫ fam.p J →
  KM ≤ K.comap (ι).toMonoidHom →
  ∀ (f : Fun), IsLeftInvariantUnder F G
      (parabolicQuotientSubgroup F (fam.p L) (fam.iU L) (fam.l L)) f →
    ∀ (lam : ComplexCharacterParameter F (fam.P L)) (k : K) (m : AdelicGroupPoints F M),
      t.relativeEisensteinSeries (hKL.parameterTwist f lam) (ι m * k.val) =
        hKM.eisensteinSeries (fun x => f (ι x * k.val)) (parameterRestrict j lam) m

set_option maxHeartbeats 1200000 in
theorem relativeEisensteinLeviRestriction :
    t.RelativeEisensteinLeviRestrictionStatement hKL hKM j := by
  intro hj hKmap f hf lam k m
  have hr : IsLeftInvariantUnder F G Γ (hKL.parameterTwist f lam) := by
    rw [t.inclusion_comp]
    rintro _ ⟨q, rfl⟩ g
    exact hKL.parameterTwist_rational_mul hf (fam.isCompatible L).levi (fam.isUnipotentRadical L) lam q g
  rw [t.relativeEisensteinSeries_eq_tsum_inner _ hr]
  apply tsum_congr
  intro c
  let m₀ := (Quotient.out c : rationalSubgroup F M).val
  have hm : ι m₀ * (ι m * k.val) = ι (m₀ * m) * k.val := by rw [map_mul, mul_assoc]
  rw [hm]
  change f (ι (m₀ * m) * k.val) * hKL.heightPower lam (ι (m₀ * m) * k.val) =
    f (ι (m₀ * m) * k.val) * hKM.heightPower (parameterRestrict j lam) (m₀ * m)
  rw [t.heightPower_levi_mul hKL hKM j hj hKmap]

end Langlands.Global.StandardParabolicFamily.NestedLeviParabolic
