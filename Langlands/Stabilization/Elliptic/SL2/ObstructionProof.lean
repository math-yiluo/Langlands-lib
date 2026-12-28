import Langlands.Stabilization.Elliptic.SL2.Obstruction
import Langlands.Stabilization.Elliptic.GlobalObstructionProof
import Langlands.Stabilization.Elliptic.SL2.RealizationProof
import Langlands.Stabilization.Elliptic.SL2.DualProof
import Langlands.Stabilization.Elliptic.SL2.DeterminantProof

/-! # The SL₂ obstruction from the general obstruction and the determinant test -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Endoscopy.EllipticSL2
open scoped CategoryTheory.MonObj

set_option autoImplicit false

section Characters

variable {K : Type*} [Group K]

/-- In a group of order two every point other than the identity is `κ`. -/
theorem eq_one_or_eq_of_card_eq_two (hK : Nat.card K = 2) {κ : K} (hκ : κ ≠ 1) (x : K) :
    x = 1 ∨ x = κ := by
  obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (1 : K)).mp hK
  by_cases hx : x = 1
  · exact Or.inl hx
  · exact Or.inr ((hy x hx).trans (hy κ hκ).symm)

/-- A character of a group of order two is trivial exactly when it is trivial at `κ ≠ 1`. -/
theorem character_eq_one_iff_of_card_eq_two (hK : Nat.card K = 2) {κ : K} (hκ : κ ≠ 1)
    (χ : K →* ℂˣ) : χ = 1 ↔ (χ κ : ℂ) = 1 := by
  constructor
  · rintro rfl
    simp
  · intro h
    ext x
    rcases eq_one_or_eq_of_card_eq_two hK hκ x with rfl | rfl
    · simp
    · simpa using h

/-- The value of a character of a group of order two at `κ ≠ 1` is a sign. -/
theorem character_sign_of_card_eq_two (hK : Nat.card K = 2) {κ : K} (hκ : κ ≠ 1)
    (χ : K →* ℂˣ) : (χ κ : ℂ) = 1 ∨ (χ κ : ℂ) = -1 := by
  have h2 : κ * κ = 1 := by
    rcases eq_one_or_eq_of_card_eq_two hK hκ (κ * κ) with h | h
    · exact h
    · exact absurd (mul_eq_left.mp h) hκ
  have : (χ κ : ℂ) * (χ κ : ℂ) = 1 := by
    rw [← Units.val_mul, ← map_mul, h2, map_one, Units.val_one]
  exact mul_self_eq_one_iff.mp this

/-- Any two nontrivial complex characters of a group of order two agree. -/
theorem character_eq_of_card_eq_two (hK : Nat.card K = 2) {χ χ' : K →* ℂˣ} (h : χ ≠ 1)
    (h' : χ' ≠ 1) : χ = χ' := by
  obtain ⟨κ, hκ, -⟩ := (Nat.card_eq_two_iff' (1 : K)).mp hK
  have e : (χ κ : ℂ) = -1 := (character_sign_of_card_eq_two hK hκ χ).resolve_left
    (mt (character_eq_one_iff_of_card_eq_two hK hκ χ).mpr h)
  have e' : (χ' κ : ℂ) = -1 := (character_sign_of_card_eq_two hK hκ χ').resolve_left
    (mt (character_eq_one_iff_of_card_eq_two hK hκ χ').mpr h')
  ext x
  rcases eq_one_or_eq_of_card_eq_two hK hκ x with rfl | rfl
  · simp
  · rw [e, e']

end Characters

/-- The two-term average determines the sign on and off the set. -/
theorem sign_of_average {α : Type*} {S : Set α} {x : α} {s : ℂ}
    (h : (1 + s) / 2 = S.indicator (fun _ => (1 : ℂ)) x) :
    (x ∈ S → s = 1) ∧ (x ∉ S → s = -1) := by
  constructor
  · intro hx
    rw [Set.indicator_of_mem hx] at h
    linear_combination 2 * h
  · intro hx
    rw [Set.indicator_of_notMem hx] at h
    linear_combination 2 * h

/-- If triviality of a character of a group of order two is membership in `S`, then its
value at `κ ≠ 1` is the sign given by the two-term average for `S`. -/
theorem character_value_eq_of_average {K : Type*} [Group K] (hK : Nat.card K = 2) {κ : K}
    (hκ : κ ≠ 1) (χ : K →* ℂˣ) {α : Type*} {S : Set α} {x : α} {s : ℂ}
    (havg : (1 + s) / 2 = S.indicator (fun _ => (1 : ℂ)) x) (hχ : χ = 1 ↔ x ∈ S) :
    (χ κ : ℂ) = s := by
  obtain ⟨hin, hout⟩ := sign_of_average havg
  by_cases hx : x ∈ S
  · rw [hin hx]
    exact (character_eq_one_iff_of_card_eq_two hK hκ χ).mp (hχ.mpr hx)
  · rw [hout hx]
    exact (character_sign_of_card_eq_two hK hκ χ).resolve_left fun h1 =>
      hx (hχ.mp ((character_eq_one_iff_of_card_eq_two hK hκ χ).mpr h1))

/-- For an injective map, membership in the range is existence of a unique preimage. -/
theorem mem_range_iff_existsUnique {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (b : β) : b ∈ Set.range f ↔ ∃! a, f a = b :=
  ⟨fun ⟨a, ha⟩ => ⟨a, ha, fun _ ha' => hf (ha'.trans ha.symm)⟩, fun h => h.exists⟩

variable {F : Type} [Field F] [NumberField F]

/-- Transport of the image of localization along `relabel`. -/
theorem relabel_mem_range_iff {b b' : GeometricClass F (group F)} (h : b = b')
    (a : AdelicClasses F (group F) b) :
    relabel h a ∈ Set.range (localize F (group F) b') ↔
      a ∈ Set.range (localize F (group F) b) := by
  subst h
  rfl

/-- Transport of injectivity of localization along an equality of geometric classes. -/
theorem localize_injective_of_eq {b b' : GeometricClass F (group F)} (h : b = b')
    (hinj : Function.Injective (localize F (group F) b')) :
    Function.Injective (localize F (group F) b) := by
  subst h
  exact hinj

variable {d : F} [Fact (¬ IsSquare d)]

omit [NumberField F] in
/-- The identity twisting has the trivial discrepancy. -/
theorem TorusModel.datum_isDiscrepancy_one (m : TorusModel d) (z : Torus d)
    (σ : Gal(AlgebraicClosure F/F)) : (m.datum z).IsDiscrepancy σ 1 := by
  unfold RegularDatum.IsDiscrepancy
  intro u x
  have hu : u = 1 := map_one _
  rw [hu, one_mul, inv_one, mul_one]
  rfl

omit [NumberField F] in
/-- The reference element of the datum lies in the geometric class of the matrix. -/
theorem TorusModel.datum_geometricClass (m : TorusModel d) (z : Torus d) :
    (m.datum z).geometricClass = geometric z := by
  unfold RegularDatum.geometricClass RegularDatum.geometricPoint geometric
  congr 1
  change extendSection F (group F) (AlgebraicClosure F) (m.point z) = _
  rw [← m.matrix z (AlgebraicClosure F)]
  exact ((coordinates F (AlgebraicClosure F)).symm_apply_apply _).symm

/-- The datum of a torus model is regular elliptic. -/
theorem TorusModel.datum_isRegularElliptic (hreal : RealizationStatement)
    (hdual : DualStatement) (m : TorusModel d) (z : Torus d) (hz : z.val.val.im ≠ 0) :
    (m.datum z).IsRegularElliptic :=
  ⟨(hreal F).1, m.cover.isConnectedReductive, (hreal F).2.1, m.cover.isDerivedSubgroup,
    (hreal F).2.1, m.centralizer z hz,
    (hdual F d m.choice (Iso.refl _) (((hreal F).2.2 d).2 m)).1,
    fun σ => ⟨1, m.datum_isDiscrepancy_one z σ⟩⟩

/-- The Kottwitz group of the datum of a torus model has two elements. -/
theorem TorusModel.card_kottwitzGroup (hreal : RealizationStatement) (hdual : DualStatement)
    (m : TorusModel d) (z : Torus d) : Nat.card (kottwitzGroup (m.datum z).a) = 2 :=
  (hdual F d m.choice (Iso.refl _) (((hreal F).2.2 d).2 m)).2.2.2.2.1

/-- The SL₂ obstruction follows from the general obstruction and the calculations
of the torus model, the Kottwitz group and the determinant labels. -/
theorem obstructionStatement_of_inputs (hglobal : GlobalObstructionStatement)
    (hreal : RealizationStatement) (hdual : DualStatement)
    (hdet : DeterminantStatement.{0}) : ObstructionStatement := by
  intro hT F _ _ d _ z hz
  obtain ⟨hL, -, hinj, hlab⟩ := (hdet F d).2.2.2 z hz
  refine ⟨((hreal F).2.2 d).1, hL, fun m L => ?_⟩
  dsimp only
  have hreg := m.datum_isRegularElliptic hreal hdual z hz
  have hgeom := m.datum_geometricClass z
  have hcard := m.card_kottwitzGroup hreal hdual z
  have hobs := (hglobal hT (m.datum z) hreg).2
  -- Triviality of an obstruction character is membership in the image of localization.
  have hrange : ∀ (h : (m.datum z).geometricClass = geometric z)
      (a : AdelicClasses F (group F) (m.datum z).geometricClass)
      (χ : kottwitzGroup (m.datum z).a →* ℂˣ), (m.datum z).HasObstruction a χ →
      (χ = 1 ↔ relabel h a ∈ Set.range (localize F (group F) (geometric z))) := by
    intro h a χ hχ
    rw [relabel_mem_range_iff]
    exact ((hobs a).2 χ hχ).2.1
  refine ⟨hreg, hgeom, hcard, (Nat.card_eq_two_iff' 1).mp hcard, fun χ => ?_, fun h a => ?_⟩
  · -- Both characters occur.
    by_cases hχ : χ = 1
    · -- The class of the reference element has trivial obstruction.
      let c : RationalClasses F (group F) (m.datum z).geometricClass :=
        rationalClass F (group F) (m.datum z).geometricClass (m.point z) rfl
      obtain ⟨χa, hχa, -⟩ := (hobs (localize F (group F) _ c)).1
      have h1 : χa = 1 := (((hobs _).2 χa hχa).2.1).mpr ⟨c, rfl⟩
      subst hχ h1
      exact ⟨_, hχa⟩
    · -- A class of negative sign has nontrivial obstruction.
      obtain ⟨a', ha'⟩ := (hlab L).2.2.1
      obtain ⟨χa, hχa, -⟩ := (hobs ((relabel hgeom).symm a')).1
      have hne : χa ≠ 1 := by
        intro h1
        have hmem := (hrange hgeom _ χa hχa).mp h1
        rw [Equiv.apply_symm_apply] at hmem
        have := (sign_of_average ((hlab L).2.2.2 a')).1 hmem
        rw [ha'] at this
        norm_num at this
      obtain rfl := character_eq_of_card_eq_two hcard hne hχ
      exact ⟨_, hχa⟩
  · refine ⟨(hobs a).1, fun χ hχ => ⟨?_, fun κ hκ => ?_⟩⟩
    · rw [((hobs a).2 χ hχ).2.1]
      exact mem_range_iff_existsUnique (localize_injective_of_eq h hinj) a
    · exact character_value_eq_of_average hcard hκ χ ((hlab L).2.2.2 (relabel h a))
        (hrange h a χ hχ)

/-- Under global torus Tate–Nakayama duality, the obstruction at the nonidentity
element of the Kottwitz group is the quadratic Artin sign of the determinant.
Every character occurs, and triviality is equivalent to a unique rational lift. -/
theorem obstructionStatement : ObstructionStatement :=
  obstructionStatement_of_inputs globalObstruction realization normOne_kottwitzGroup determinant.{0}

end Langlands.Stabilization.Elliptic.SL2
