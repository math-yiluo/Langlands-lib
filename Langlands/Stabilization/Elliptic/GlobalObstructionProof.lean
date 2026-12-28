import Langlands.Stabilization.Elliptic.GlobalObstruction
import Langlands.Stabilization.Elliptic.OrbitVariation
import Langlands.Stabilization.Elliptic.FirstObstructionProof
import Langlands.Stabilization.Elliptic.TorusVariationProof
import Langlands.Stabilization.Elliptic.OrbitVariationProof
import Langlands.Stabilization.Elliptic.RationalImageProof
import Langlands.Stabilization.Elliptic.KottwitzGroupProof

/-! # Proof of the regular elliptic obstruction and κ-inversion -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup Global
open Endoscopy.LocalDuality

open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The average of a character of a finite group is `1` for the trivial character
and `0` otherwise. -/
theorem character_average {K : Type*} [Group K] [Fintype K] (χ : K →* ℂˣ) :
    (Fintype.card K : ℂ)⁻¹ * ∑ k, (χ k : ℂ) = if χ = 1 then 1 else 0 := by
  split_ifs with hχ
  · have hn : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [hχ, hn]
  · obtain ⟨b, hb⟩ : ∃ b, (χ b : ℂ) ≠ 1 := by
      by_contra! h
      exact hχ (MonoidHom.ext fun b => Units.ext (h b))
    have hsum : ∑ k, (χ k : ℂ) = 0 := by
      refine eq_zero_of_mul_eq_self_left hb ?_
      simpa only [map_mul, Units.val_mul, Finset.mul_sum] using
        (Group.mulLeft_bijective b).sum_comp (fun k => (χ k : ℂ))
    rw [hsum, mul_zero]

section Character

variable {F : Type} [Field F] [NumberField F] {G₀ : GroupScheme (Spec (CommRingCat.of F))}
    (a : Choice F G₀)
    (e : TorusAdeleH1 F a.scTorus ≃* (Components (geometricAction F a.scTorus) →* ℂˣ))

/-- Restrict the duality character of each class of the preimage torus to the Kottwitz
group via the component map on the fixed dual. -/
def kottwitzCharacter : TorusAdeleH1 F a.scTorus →* (kottwitzGroup a →* ℂˣ) :=
  (MonoidHom.compHom' ((component (geometricAction F a.scTorus)).comp
    (kottwitzGroup a).subtype)).comp e.toMonoidHom

variable {a e}

theorem hasAdelicTorusValue_kottwitzCharacter
    (he : ∀ y κ v, e y (component (geometricAction F a.scTorus) κ) = v ↔
      HasAdelicTorusValue F a.scTorus y κ v)
    (y : TorusAdeleH1 F a.scTorus) (κ : kottwitzGroup a) :
    HasAdelicTorusValue F a.scTorus y κ.val (kottwitzCharacter a e y κ) :=
  (he y κ.val _).mp rfl

theorem kottwitzCharacter_eq_of_hasAdelicTorusValue
    (he : ∀ y κ v, e y (component (geometricAction F a.scTorus) κ) = v ↔
      HasAdelicTorusValue F a.scTorus y κ v)
    {y : TorusAdeleH1 F a.scTorus} {κ : kottwitzGroup a} {v : ℂˣ}
    (h : HasAdelicTorusValue F a.scTorus y κ.val v) : kottwitzCharacter a e y κ = v :=
  (he y κ.val v).mpr h

/-- The classes with trivial value on all of the Kottwitz group are the kernel of the
restricted character map. -/
theorem forall_hasAdelicTorusValue_one_iff
    (he : ∀ y κ v, e y (component (geometricAction F a.scTorus) κ) = v ↔
      HasAdelicTorusValue F a.scTorus y κ v) (y : TorusAdeleH1 F a.scTorus) :
    (∀ κ : kottwitzGroup a, HasAdelicTorusValue F a.scTorus y κ.val 1) ↔
      kottwitzCharacter a e y = 1 := by
  constructor
  · intro h
    exact MonoidHom.ext fun κ => kottwitzCharacter_eq_of_hasAdelicTorusValue he (h κ)
  · intro h κ
    have := hasAdelicTorusValue_kottwitzCharacter he y κ
    rwa [h, MonoidHom.one_apply] at this

end Character

namespace RegularDatum

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (r : RegularDatum F G)

/-- A representative of an adelic class in the fibre lies in the geometric class. -/
theorem fromAdeles_mk_eq {a : AdelicClasses F G r.geometricClass} {γA : AdelicGroupPoints F G}
    (hγ : ConjClasses.mk γA = a.val) :
    fromAdeles F G (ConjClasses.mk γA) = fromClosure F G r.geometricClass := by
  rw [hγ]
  exact a.property

/-- A rational section meets itself under the trivial derived conjugator. -/
theorem meetsByDerived_extendSection (x : SectionPoints F G) :
    r.MeetsByDerived (extendSection F G (Adeles F) x) := by
  refine ⟨1, x, ?_⟩
  dsimp only
  rw [map_one, one_mul, inv_one, mul_one]

/-- A derived conjugate of an adelic conjugate meeting the rational points gives a rational
section in the original adelic conjugacy class. -/
theorem meetsRational_of_meetsByDerived (a : AdelicClasses F G r.geometricClass)
    (γA k : AdelicGroupPoints F G) (hγ : ConjClasses.mk γA = a.val)
    (h : r.MeetsByDerived (k * γA * k⁻¹)) : r.MeetsRational a := by
  obtain ⟨g, x, hx⟩ := h
  dsimp only at hx
  refine ⟨x, ?_⟩
  rw [← hγ, ← hx]
  refine (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr
    ⟨r.D.affinePointsTarget r.d (CommAlgCat.of F (Adeles F)) g * k, ?_⟩)).symm
  group

variable {r}

/-- Torus variations are the kernel of the restricted character map. -/
theorem isTorusVariation_iff (d : GlobalTorusTateNakayamaStatement)
    (h2 : TorusVariationStatement) (hr : r.IsRegularElliptic)
    {e : TorusAdeleH1 F r.a.scTorus ≃* (Components (geometricAction F r.a.scTorus) →* ℂˣ)}
    (he : ∀ y κ v, e y (component (geometricAction F r.a.scTorus) κ) = v ↔
      HasAdelicTorusValue F r.a.scTorus y κ v) (y : TorusAdeleH1 F r.a.scTorus) :
    IsTorusVariation r.a y ↔ kottwitzCharacter r.a e y = 1 := by
  rw [h2 d r.a hr.1.isConnectedReductive hr.2.2.1 hr.2.2.2.2.2.2.1 y]
  exact forall_hasAdelicTorusValue_one_iff he y

/-- Two representatives of one adelic class have first classes with the same character. -/
theorem kottwitzCharacter_firstClass_eq (d : GlobalTorusTateNakayamaStatement)
    (h2 : TorusVariationStatement) (h3 : OrbitVariationStatement) (hr : r.IsRegularElliptic)
    {e : TorusAdeleH1 F r.a.scTorus ≃* (Components (geometricAction F r.a.scTorus) →* ℂˣ)}
    (he : ∀ y κ v, e y (component (geometricAction F r.a.scTorus) κ) = v ↔
      HasAdelicTorusValue F r.a.scTorus y κ v)
    {a : AdelicClasses F G r.geometricClass} {γA γA' : AdelicGroupPoints F G}
    (hγ : ConjClasses.mk γA = a.val) (hγ' : ConjClasses.mk γA' = a.val)
    {y y' : TorusAdeleH1 F r.a.scTorus} (hy : r.HasFirstClass γA y)
    (hy' : r.HasFirstClass γA' y') : kottwitzCharacter r.a e y' = kottwitzCharacter r.a e y := by
  obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (hγ.trans hγ'.symm))
  have hvar : IsTorusVariation r.a (y' / y) :=
    (h3 r hr γA (r.fromAdeles_mk_eq hγ) y hy y').mp ⟨c, by rw [hc]; exact hy'⟩
  have h1' := (isTorusVariation_iff d h2 hr he _).mp hvar
  rw [map_div] at h1'
  exact div_eq_one.mp h1'

/-- A character with the obstruction property is the character of the first class of any
representative. -/
theorem eq_kottwitzCharacter_of_hasObstruction (h1 : FirstObstructionStatement)
    (hr : r.IsRegularElliptic)
    {e : TorusAdeleH1 F r.a.scTorus ≃* (Components (geometricAction F r.a.scTorus) →* ℂˣ)}
    (he : ∀ y κ v, e y (component (geometricAction F r.a.scTorus) κ) = v ↔
      HasAdelicTorusValue F r.a.scTorus y κ v)
    {a : AdelicClasses F G r.geometricClass} {γA : AdelicGroupPoints F G}
    (hγ : ConjClasses.mk γA = a.val) {y : TorusAdeleH1 F r.a.scTorus}
    (hy : r.HasFirstClass γA y) {χ : kottwitzGroup r.a →* ℂˣ} (h : r.HasObstruction a χ) :
    χ = kottwitzCharacter r.a e y := by
  obtain ⟨y', hy', hv⟩ := h γA hγ
  obtain rfl : y' = y := (h1 r hr γA (r.fromAdeles_mk_eq hγ)).1.unique hy' hy
  exact MonoidHom.ext fun κ => (kottwitzCharacter_eq_of_hasAdelicTorusValue he (hv κ)).symm

/-- The character of the first class of one representative has the obstruction property. -/
theorem hasObstruction_kottwitzCharacter (h1 : FirstObstructionStatement)
    (d : GlobalTorusTateNakayamaStatement) (h2 : TorusVariationStatement)
    (h3 : OrbitVariationStatement) (hr : r.IsRegularElliptic)
    {e : TorusAdeleH1 F r.a.scTorus ≃* (Components (geometricAction F r.a.scTorus) →* ℂˣ)}
    (he : ∀ y κ v, e y (component (geometricAction F r.a.scTorus) κ) = v ↔
      HasAdelicTorusValue F r.a.scTorus y κ v)
    {a : AdelicClasses F G r.geometricClass} {γA : AdelicGroupPoints F G}
    (hγ : ConjClasses.mk γA = a.val) {y : TorusAdeleH1 F r.a.scTorus}
    (hy : r.HasFirstClass γA y) : r.HasObstruction a (kottwitzCharacter r.a e y) := by
  intro γA' hγ'
  obtain ⟨y', hy', -⟩ := (h1 r hr γA' (r.fromAdeles_mk_eq hγ')).1
  refine ⟨y', hy', fun κ => ?_⟩
  rw [← kottwitzCharacter_firstClass_eq d h2 h3 hr he hγ hγ' hy hy']
  exact hasAdelicTorusValue_kottwitzCharacter he y' κ

/-- The character is trivial exactly when the adelic class contains a rational section. -/
theorem kottwitzCharacter_eq_one_iff (h1 : FirstObstructionStatement)
    (d : GlobalTorusTateNakayamaStatement) (h2 : TorusVariationStatement)
    (h3 : OrbitVariationStatement) (hr : r.IsRegularElliptic)
    {e : TorusAdeleH1 F r.a.scTorus ≃* (Components (geometricAction F r.a.scTorus) →* ℂˣ)}
    (he : ∀ y κ v, e y (component (geometricAction F r.a.scTorus) κ) = v ↔
      HasAdelicTorusValue F r.a.scTorus y κ v)
    {a : AdelicClasses F G r.geometricClass} {γA : AdelicGroupPoints F G}
    (hγ : ConjClasses.mk γA = a.val) {y : TorusAdeleH1 F r.a.scTorus}
    (hy : r.HasFirstClass γA y) : kottwitzCharacter r.a e y = 1 ↔ r.MeetsRational a := by
  constructor
  · intro h
    have hvar : IsTorusVariation r.a (1 / y) := by
      rw [isTorusVariation_iff d h2 hr he, map_div, h, map_one]
      exact div_one (1 : kottwitzGroup r.a →* ℂˣ)
    obtain ⟨k, hk⟩ := (h3 r hr γA (r.fromAdeles_mk_eq hγ) y hy 1).mpr hvar
    have hkγ : ConjClasses.mk (k * γA * k⁻¹) = a.val :=
      (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨k, rfl⟩)).symm.trans hγ
    exact r.meetsRational_of_meetsByDerived a γA k hγ
      ((h1 r hr _ (r.fromAdeles_mk_eq hkγ)).2.mp hk)
  · rintro ⟨x, hx⟩
    have hx1 : r.HasFirstClass (extendSection F G (Adeles F) x) 1 :=
      (h1 r hr _ (r.fromAdeles_mk_eq hx)).2.mpr (r.meetsByDerived_extendSection x)
    rw [← kottwitzCharacter_firstClass_eq d h2 h3 hr he hγ hx hy hx1, map_one]

variable (r)

/-- For a connected reductive group, the image of localization is the set of adelic classes
containing a rational section. -/
theorem mem_range_localize_iff (hG : IsConnectedReductive G)
    (a : AdelicClasses F G r.geometricClass) :
    a ∈ Set.range (localize F G r.geometricClass) ↔ r.MeetsRational a := by
  have := hG.isAffineHom
  have := hG.smooth
  exact (rationalImage F G).2 r.geometricClass a

end RegularDatum

/-- The obstruction statement follows from the first obstruction, the dual description of
torus variations and the variation of the first class along an adelic conjugacy class. -/
theorem globalObstruction_of_variations (h1 : FirstObstructionStatement)
    (h2 : TorusVariationStatement) (h3 : OrbitVariationStatement) :
    GlobalObstructionStatement := by
  intro d F _ _ G r hr
  obtain ⟨-, e, he, -⟩ := d F r.a.scTorus r.a.scPreimage_isTorus
  obtain ⟨-, -, hK, -⟩ := kottwitzGroup_exact r.a hr.2.2.2.2.2.2.1
  refine ⟨hK, fun a => ?_⟩
  obtain ⟨γA, hγ⟩ := a.val.exists_rep
  obtain ⟨y, hy, -⟩ := (h1 r hr γA (r.fromAdeles_mk_eq hγ)).1
  refine ⟨⟨kottwitzCharacter r.a e y,
    RegularDatum.hasObstruction_kottwitzCharacter h1 d h2 h3 hr he hγ hy,
    fun χ h => RegularDatum.eq_kottwitzCharacter_of_hasObstruction h1 hr he hγ hy h⟩,
    fun χ h => ?_⟩
  obtain rfl := RegularDatum.eq_kottwitzCharacter_of_hasObstruction h1 hr he hγ hy h
  have hrat := RegularDatum.kottwitzCharacter_eq_one_iff h1 d h2 h3 hr he hγ hy
  have hloc : kottwitzCharacter r.a e y = 1 ↔ a ∈ Set.range (localize F G r.geometricClass) :=
    hrat.trans (r.mem_range_localize_iff hr.2.1 a).symm
  refine ⟨hrat, hloc, fun {_} => ?_⟩
  rw [character_average]
  split_ifs with h
  · rw [Set.indicator_of_mem (hloc.mp h)]
  · rw [Set.indicator_of_notMem (mt hloc.mpr h)]

/-- Kottwitz's obstruction and κ-inversion for strongly regular elliptic classes
under the global Tate–Nakayama hypothesis. -/
theorem globalObstruction : GlobalObstructionStatement :=
  globalObstruction_of_variations firstObstruction torusVariation orbitVariation

end Langlands.Stabilization.Elliptic
