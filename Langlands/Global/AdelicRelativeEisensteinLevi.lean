import Langlands.Global.AdelicRelativeEisensteinShifts
import Langlands.Global.AdelicParameterTwistAutomorphyReduction
import Langlands.Global.AdelicIntertwiningLeviQuotient
import Langlands.Global.CuspidalTestExpansion.ProperPiece

/-! # Relative Eisenstein series on the target Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily.NestedLeviParabolic

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {J₁ J : StandardIndex F G fam.i fam.ν}
  (t : NestedLeviParabolic fam J₁ J)

local notation "PG" => t.inclusion ≫ fam.p J
local notation "MG" => fam.l J ≫ fam.p J
local notation "mG" => map F (fam.M J) G MG
local notation "mQ" => map F (fam.M J) (fam.P J) (fam.l J)

omit [NumberField F] in
/-- The intrinsic parabolic embeds into the smaller ambient parabolic through the
section of the outer Levi retraction. -/
def ambientParabolicHom : t.P ⟶ fam.P J₁ := by
  have h : SubgroupFunctor.range (t.p ≫ fam.l J) ≤ SubgroupFunctor.range t.inclusion := by
    intro X x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    rw [t.pullback_eq, SubgroupFunctor.mem_comap]
    refine SubgroupFunctor.mem_range.mpr ⟨y, ?_⟩
    rw [Grp.comp_hom_hom, Category.assoc, Category.assoc, t.section_projection_hom, Category.comp_id]
  let hP := (fam.isCompatible J₁).parabolic.isClosedSubgroup
  have hm : Mono t.inclusion.hom.hom := by
    have : Mono (t.inclusion ≫ fam.p J).hom.hom := by
      rw [t.inclusion_comp]
      exact hP.mono_overHom
    rw [Grp.comp_hom_hom] at this
    exact mono_of_mono _ (fam.p J).hom.hom
  exact (show (SubgroupFunctor.range (t.p ≫ fam.l J)).IsRepresentedBy (t.p ≫ fam.l J)
      from ⟨(t.parabolic.isClosedSubgroup.comp (fam.isCompatible J).levi.isClosedSubgroup).mono_overHom,
        rfl⟩).inclusionHom (show (SubgroupFunctor.range t.inclusion).IsRepresentedBy t.inclusion
      from ⟨hm, rfl⟩) h

omit [NumberField F] in
@[simp] theorem ambientParabolicHom_comp :
    t.ambientParabolicHom ≫ t.inclusion = t.p ≫ fam.l J := by
  unfold ambientParabolicHom
  exact SubgroupFunctor.IsRepresentedBy.inclusionHom_comp _ _ _

private theorem exists_leviRationalCosetEquiv :
    ∃ e : ParabolicRationalCosets F t.p ≃ RelativeRationalCosets F PG (fam.p J),
      ∀ c, ∃ a ∈ rationalImage F PG,
        ((e c).out : AdelicGroupPoints F G) =
          a * mG ((c.out : rationalSubgroup F (fam.M J)) : AdelicGroupPoints F (fam.M J)) := by
  let φ := (mG).toMonoidHom.comp (rationalSubgroup F (fam.M J)).subtype
  have hφB (x : rationalSubgroup F (fam.M J)) : φ x ∈ rationalImage F (fam.p J) := by
    obtain ⟨q, hq⟩ := x.property
    change mG x.val ∈ rationalImage F (fam.p J)
    rw [← hq]
    exact rationalImage_comp_le (fam.l J) (fam.p J) ⟨q, rfl⟩
  have hpre (x : rationalSubgroup F (fam.M J)) :
      φ x ∈ rationalImage F PG ↔ x ∈ parabolicRationalSubgroup F t.p := by
    obtain ⟨q, hq⟩ := x.property
    change mG x.val ∈ rationalImage F PG ↔ _
    rw [← hq, t.leviRational_mem_iff, hq, rationalImage_eq_map]
    exact Iff.rfl
  have hsurj (b : AdelicGroupPoints F G) (hb : b ∈ rationalImage F (fam.p J)) :
      ∃ a ∈ rationalImage F PG, ∃ x, b = a * φ x := by
    obtain ⟨a, ha, q, rfl⟩ := t.exists_mul_leviRational b hb
    exact ⟨a, ha, ⟨rational F (fam.M J) q, ⟨q, rfl⟩⟩, rfl⟩
  exact ⟨CosetTransfer.cosetEquiv φ _ _ _ hφB hpre hsurj,
    CosetTransfer.cosetEquiv_out φ _ _ _ hφB hpre hsurj⟩

section Iwasawa

variable [IsAffine t.P.X.left] [IsClosedImmersion t.p.hom.hom.left]
  [IsClosedImmersion (t.inclusion ≫ fam.p J).hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} {KM : Subgroup (AdelicGroupPoints F (fam.M J))}
  (hK : IsIwasawaCompact (t.inclusion ≫ fam.p J) K) (hKM : IsIwasawaCompact t.p KM)

set_option maxHeartbeats 1000000 in
/-- The restricted height at a point of the target Levi, followed by an element
of the ambient compact, is its height for the inner parabolic. -/
theorem heightPower_levi_mul_compact
    (hMK : ∀ m : AdelicGroupPoints F (fam.M J), m ∈ KM → mG m ∈ K)
    (lam : ComplexCharacterParameter F (fam.P J₁))
    (m : AdelicGroupPoints F (fam.M J)) (k : K) :
    hK.heightPower lam (mG m * k.val) =
      hKM.heightPower (parameterRestrict t.ambientParabolicHom lam) m := by
  obtain ⟨q, k', hk', rfl⟩ := hKM.exists_eq m
  have hq : mG (map F t.P (fam.M J) t.p q) = map F (fam.P J₁) G PG
      (map F t.P (fam.P J₁) t.ambientParabolicHom q) := by
    simp only [← map_comp_apply_of_hom, ← Category.assoc, t.ambientParabolicHom_comp]
  have hfactor :
      map F (fam.P J₁) G PG (map F t.P (fam.P J₁) t.ambientParabolicHom q) *
        (mG k' * k.val) = mG (map F t.P (fam.M J) t.p q * k') * k.val := by
    rw [map_mul, hq, mul_assoc]
  rw [IsIwasawaCompact.heightPower, IsIwasawaCompact.heightPower,
    hK.height_eq (K.mul_mem (hMK k' hk') k.property) hfactor, hKM.height_eq hk' rfl,
    complexParameterPairing_parameterRestrict, characterLog_map]

/-- The relative series at `m k` is the ordinary inner Eisenstein series of the
normalized slice at `k`, multiplied by the outer half modulus of `m`. Absolute
summability of the inner terms gives absolute summability of the relative terms. -/
def RelativeEisensteinLeviComparisonStatement : Prop :=
  have := ‹IsAffine t.P.X.left›;
  have := ‹IsClosedImmersion t.p.hom.hom.left›;
  have := ‹IsClosedImmersion (t.inclusion ≫ fam.p J).hom.hom.left›;
  (∀ m : AdelicGroupPoints F (fam.M J), m ∈ KM → mG m ∈ K) →
  ∀ (ψ : AdelicGroupPoints F G → ℂ),
    IsLeftInvariantUnder F G (rationalImage F PG) ψ →
    ∀ (lam : ComplexCharacterParameter F (fam.P J₁)) (m : AdelicGroupPoints F (fam.M J)) (k : K),
      let ψₖ := fun x : AdelicGroupPoints F (fam.M J) =>
        normalizedLeviValue (fam.p J) (fam.l J) ψ x k.val
      let mu := parameterRestrict t.ambientParabolicHom lam
      let twist := hK.parameterTwist ψ lam
      let g := mG m * k.val
      t.relativeEisensteinSeries twist g =
        parameterPower F (fam.P J) (halfModulusParameter F (fam.P J)) (mQ m) *
          hKM.eisensteinSeries ψₖ mu m ∧
      (Summable (hKM.eisensteinTerm ψₖ mu m) →
        Summable (fun c : t.RelativeCosets => twist ((c.out : AdelicGroupPoints F G) * g)))

set_option maxHeartbeats 4000000 in
theorem relativeEisensteinLeviComparison : t.RelativeEisensteinLeviComparisonStatement hK hKM := by
  intro hMK ψ hψ lam m k ψₖ mu twist g
  have htwist : ∀ q ∈ rationalImage F PG, ∀ y, twist (q * y) = twist y := by
    rintro _ ⟨q, rfl⟩ y
    let v := map F (fam.P J₁) G PG (rational F (fam.P J₁) q)
    change ψ (v * y) * hK.heightPower lam (v * y) = ψ y * hK.heightPower lam y
    rw [hψ v ⟨q, rfl⟩ y]
    exact congrArg (ψ y * ·) (hK.heightPower_rational_mul lam q y)
  obtain ⟨e, he⟩ := t.exists_leviRationalCosetEquiv
  let scale := parameterPower F (fam.P J) (halfModulusParameter F (fam.P J)) (mQ m)
  let aterm (c : t.RelativeCosets) := twist ((c.out : AdelicGroupPoints F G) * g)
  have hterm (c : ParabolicRationalCosets F t.p) :
      aterm (e c) = scale * hKM.eisensteinTerm ψₖ mu m c := by
    obtain ⟨r, hr, hrc⟩ := he c
    let d := (c.out : rationalSubgroup F (fam.M J))
    have hheight : hK.heightPower lam (mG d.val * g) = hKM.heightPower mu (d.val * m) := by
      change hK.heightPower lam (mG d.val * (mG m * k.val)) = _
      rw [← mul_assoc, ← map_mul]
      exact t.heightPower_levi_mul_compact hK hKM hMK lam _ k
    have hmod :
        parameterPower F (fam.P J) (-halfModulusParameter F (fam.P J)) (mQ (d.val * m)) =
          parameterPower F (fam.P J) (-halfModulusParameter F (fam.P J)) (mQ m) := by
      obtain ⟨x, hx⟩ := d.property
      rw [← hx, map_mul]
      simp only [parameterPower, characterLog_mul, characterLog_map, characterLog_rational,
        map_zero, zero_add]
    have hcancel : scale *
        parameterPower F (fam.P J) (-halfModulusParameter F (fam.P J)) (mQ m) = 1 := by
      dsimp only [scale]
      rw [← parameterPower_add, add_neg_cancel]
      simp [parameterPower]
    change twist (((e c).out : AdelicGroupPoints F G) * g) = _
    rw [hrc, mul_assoc, htwist r hr]
    change ψ (mG d.val * g) * hK.heightPower lam (mG d.val * g) =
      scale * ((parameterPower F (fam.P J) (-halfModulusParameter F (fam.P J)) (mQ (d.val * m)) *
        ψ (map F (fam.P J) G (fam.p J) (mQ (d.val * m)) * k.val)) * hKM.heightPower mu (d.val * m))
    change ψ (mG d.val * (mG m * k.val)) * _ = _
    rw [hheight, hmod, ← map_comp_apply_of_hom, map_mul (mG), mul_assoc (mG d.val) (mG m) k.val]
    simp only [← mul_assoc, hcancel, one_mul]
  change (∑' c : t.RelativeCosets, aterm c) = scale * (∑' c, hKM.eisensteinTerm ψₖ mu m c) ∧ _
  refine ⟨?_, fun hs => ?_⟩
  · rw [← e.tsum_eq aterm, ← tsum_mul_left]
    exact tsum_congr hterm
  · change Summable aterm
    exact e.summable_iff.mp ((hs.mul_left scale).congr (fun c => (hterm c).symm))

end Iwasawa

end Langlands.Global.StandardParabolicFamily.NestedLeviParabolic
