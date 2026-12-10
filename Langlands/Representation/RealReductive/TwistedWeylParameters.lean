import Langlands.Representation.RealReductive.TwistedWeylTorus
import Langlands.Representation.RealReductive.TwistedWeylFibres

/-! # Regular parameters and their conjugation fibres in the extension -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.TwistedWeyl

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula
open Langlands.LinearLieGroup Langlands.QuotientIntegration Set _root_.Topology
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}
variable {P : Subgroup (ComplexGroup n)}
  {hP : ∀ (g : ComplexGroup n), g ∈ P → (compactInvolution n).inverseUnits g ∈ P}
variable {a : ComplexGroup n} (hTP : squareTorus a ≤ P)

local notation "E" => liftToExtension P hP
local notation "H" => torusInExtension P hP a
local notation "T" => squareTorus a
local notation "G" => ComplexGroup n
local notation "K" => AlgebraInvolution.unitary (compactInvolution n)
local notation "κ" => compactInvolution n
local notation "Reg" => ClozelRealPlace.IsRegular
local notation "ee" => evenIn P hP
local notation "oo" => oddIn P hP
local notation "et" => evenT P hP hTP
local notation "ot" => oddT P hP hTP

private theorem isEmbedding_torusInclusion : IsEmbedding (Subgroup.inclusion hTP : T → P) :=
  IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal

theorem isEmbedding_evenT : IsEmbedding et :=
  IsEmbedding.subtypeVal.of_comp_iff.mp ((isOpenEmbedding_evenIn P hP).isEmbedding.comp
    (isEmbedding_torusInclusion hTP))

theorem isEmbedding_oddT : IsEmbedding ot :=
  IsEmbedding.subtypeVal.of_comp_iff.mp ((isOpenEmbedding_oddIn P hP).isEmbedding.comp
    (isEmbedding_torusInclusion hTP))

theorem isOpenEmbedding_evenT : IsOpenEmbedding et := by
  refine ⟨isEmbedding_evenT hTP, ?_⟩
  have he : Set.range et = {u : H | 0 < u.val.val.val.2} := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact (zero_lt_one : (0 : ℝ) < 1)
    · intro hx
      rcases evenT_or_oddT P hP hTP x with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t, rfl⟩
      · change 0 < (oddUnit n t.val).val.2 at hx
        rw [oddUnit_sign] at hx
        norm_num at hx
  rw [he]
  exact isOpen_lt continuous_const
    (continuous_snd.comp (Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)))

theorem isOpenEmbedding_oddT : IsOpenEmbedding ot := by
  refine ⟨isEmbedding_oddT hTP, ?_⟩
  have he : Set.range ot = {u : H | u.val.val.val.2 < 0} := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      change (oddUnit n t.val).val.2 < 0
      rw [oddUnit_sign]
      norm_num
    · intro hx
      rcases evenT_or_oddT P hP hTP x with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · change (1 : ℝ) < 0 at hx
        norm_num at hx
      · exact ⟨t, rfl⟩
  rw [he]
  exact isOpen_lt
    (continuous_snd.comp (Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)))
    continuous_const

/-- The odd parameters with regular norm in the lifted compact torus. -/
def regularOdd : Set H := ot '' {t : T | Reg (t.val * t.val)}

theorem isOpen_regularOdd : IsOpen (regularOdd (hP := hP) hTP) :=
  (isOpenEmbedding_oddT hTP).isOpenMap _ ((isOpen_regular n).preimage
    (continuous_subtype_val.mul continuous_subtype_val))

theorem swapIn_mem_torus : oo 1 ∈ H := by
  change oddUnit n (1 : G) ∈ liftToExtension T (squareTorus_twist_stable a)
  exact oddUnit_mem (hP := squareTorus_twist_stable a) (T).one_mem

theorem oddIn_eq_swap_even (x : P) : oo x = oo 1 * ee ⟨(κ).inverseUnits x.val, hP x.val x.2⟩ := by
  apply Subtype.ext
  change oddUnit n x.val = (oo 1).val * evenUnit n ((κ).inverseUnits x.val)
  rw [oddIn_one_val, swapUnit_mul_evenUnit]
  have he : (κ).inverseUnits ((κ).inverseUnits x.val) = x.val := by
    simp only [compactInverseUnits_apply, star_inv, inv_inv, star_star]
  rw [he, oddUnit]

/-- Each coset has a representative in the original group, since the swap belongs to the
extended torus. -/
theorem exists_even_coset_rep (q : LeftQuotient H) : ∃ x : P, leftQuotientMap H (ee x) = q := by
  obtain ⟨z, rfl⟩ := (leftQuotient_isOpenQuotientMap H).surjective q
  rcases even_or_odd P hP z with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact ⟨x, rfl⟩
  · let h : H := ⟨oo 1, swapIn_mem_torus (a := a)⟩
    refine ⟨⟨(κ).inverseUnits x.val, hP x.val x.2⟩, ?_⟩
    rw [oddIn_eq_swap_even]
    exact (leftQuotientMap_subgroup_mul H h _).symm

theorem regularOdd_centralizer (ha : a ∈ K) (hr : Reg (a * a)) :
    ∀ u ∈ regularOdd hTP, Subgroup.centralizer {(u : E)} = H := by
  rintro _ ⟨t, ht, rfl⟩
  exact centralizer_oddT_eq P hP ha hr hTP t ht

set_option maxHeartbeats 800000 in
theorem regularOdd_mem_of_normalizer (hr : Reg (a * a))
    (x : Subgroup.normalizer (H : Set E)) (u : H) (hu : u ∈ regularOdd hTP) :
    (⟨x.val * u.val * x.val⁻¹, (Subgroup.mem_normalizer_iff.mp x.2 u.val).mp u.2⟩ : H) ∈ regularOdd hTP := by
  let r : H := ⟨x.val * u.val * x.val⁻¹, (Subgroup.mem_normalizer_iff.mp x.2 u.val).mp u.2⟩
  obtain ⟨y, hy⟩ := exists_even_coset_rep (P := P) (hP := hP) (a := a) (leftQuotientMap H x.val⁻¹)
  have he : (ee y)⁻¹ * u.val * ee y = r.val := by
    let Φ := conjOrbitMap H (fun _ hz _ hw => torusInExtension_mul_comm P hP hr hz hw)
    have he' := congrArg (fun q => Φ (q, u)) hy
    dsimp only [Φ] at he'
    rw [conjOrbitMap_mk, conjOrbitMap_mk, inv_inv] at he'
    exact he'
  obtain ⟨t, ht, rfl⟩ := hu
  have hr' := he
  rw [oddT_val, evenIn_conj_oddIn] at hr'
  rcases evenT_or_oddT P hP hTP r with ⟨s, hs⟩ | ⟨s, hs⟩
  · have hs' := congrArg (fun z : H => z.val.val.val.2) hs
    rw [← hr'] at hs'
    change (1 : ℝ) = (oddUnit n _).val.2 at hs'
    rw [oddUnit_sign] at hs'
    norm_num at hs'
  · refine ⟨s, ?_, hs⟩
    have hs' := (congrArg Subtype.val hs).trans hr'.symm
    have hsy := congrArg Subtype.val (oddIn_injective P hP hs')
    have hγ : IsTwistedConjugate P (κ).inverseUnits t.val s.val := ⟨y.val, y.2, hsy.symm⟩
    have hn := isRegular_twistedNorm_of_isTwistedConjugate hγ
    rw [compactTwistedNorm_eq_sq (mem_squareTorus.mp t.2).1,
      compactTwistedNorm_eq_sq (mem_squareTorus.mp s.2).1] at hn
    exact hn.mpr ht

/-- The parameter of a conjugate of one regular torus point is regular. -/
theorem regular_square_of_twistedConjugate {t v : T} (h : IsTwistedConjugate P (κ).inverseUnits t.val v.val) :
    Reg (v.val * v.val) ↔ Reg (t.val * t.val) := by
  have hn := isRegular_twistedNorm_of_isTwistedConjugate h
  rw [compactTwistedNorm_eq_sq (mem_squareTorus.mp t.2).1,
    compactTwistedNorm_eq_sq (mem_squareTorus.mp v.2).1] at hn
  exact hn

set_option maxHeartbeats 900000 in
theorem isCompact_seedFibre (hKP : K ≤ P) (ha : a ∈ K) (hr : Reg (a * a)) :
    IsCompact {z : LeftQuotient H × H | z.2 ∈ regularOdd hTP ∧
      conjOrbitMap H (fun _ hx _ hy => torusInExtension_mul_comm P hP hr hx hy) z =
        (ot ⟨a, self_mem_squareTorus ha⟩).val} := by
  let t₀ : T := ⟨a, self_mem_squareTorus ha⟩
  let Φ := conjOrbitMap H (fun _ hx _ hy => torusInExtension_mul_comm P hP hr hx hy)
  let b := (ot t₀).val
  let : CompactSpace K := isCompact_iff_compactSpace.mp compactUnitary_isCompact
  let : CompactSpace T := isCompact_iff_compactSpace.mp (squareTorus_isCompact ha hr)
  let F : K × T → LeftQuotient H × H := fun z =>
    (leftQuotientMap H (ee ⟨z.1.val, hKP z.1.2⟩), ot z.2)
  have hF : Continuous F := by
    have he : Continuous (fun x : K => (⟨x.val, hKP x.2⟩ : P)) := continuous_subtype_val.subtype_mk _
    exact ((leftQuotient_isOpenQuotientMap H).continuous.comp
      ((isOpenEmbedding_evenIn P hP).continuous.comp (he.comp continuous_fst))).prodMk
      ((isEmbedding_oddT hTP).continuous.comp continuous_snd)
  have hΦc : Continuous Φ := continuous_conjOrbitMap H _
  have hCompact : IsCompact {z : K × T | Φ (F z) = b} :=
    (isClosed_eq (hΦc.comp hF) continuous_const).isCompact
  convert hCompact.image hF using 1
  have hFromTwist (t : T) (x : P) :
      Φ (leftQuotientMap H (ee x), ot t) = b ↔ x.val⁻¹ * t.val * (κ).inverseUnits x.val = a := by
    change conjOrbitMap H _ (leftQuotientMap H (ee x), ot t) = (ot t₀).val ↔ _
    rw [conjOrbitMap_mk, oddT_val, evenIn_conj_oddIn, oddT_val]
    exact ⟨fun h => congrArg Subtype.val (oddIn_injective P hP h),
      fun h => congrArg (oo) (Subtype.ext h)⟩
  ext z
  constructor
  · rintro ⟨hzreg, hz⟩
    obtain ⟨t, ht, ht'⟩ := hzreg
    obtain ⟨x, hx⟩ := exists_even_coset_rep (P := P) (hP := hP) (a := a) z.1
    have hz' : Φ (leftQuotientMap H (ee x), ot t) = b := by
      rw [hx, ht', Prod.mk.eta]
      exact hz
    have hconj : IsTwistedConjugate (⊤ : Subgroup G) (κ).inverseUnits t.val a :=
      ⟨x.val, Subgroup.mem_top _, (hFromTwist t x).mp hz'⟩
    have hσ (X : MatrixAlgebra n) : (κ) X () = (1 : Matrix (Fin n) (Fin n) ℂ) * star (X ()) * 1 := by
      rw [compactInvolution_apply_eq_star, one_mul, mul_one]
      rfl
    obtain ⟨y, hy, he⟩ := twistedConjugacyInK n (κ) 1 (star_one _) hσ t.val a
      (mem_squareTorus.mp t.2).1 ha hconj
    have hFz : Φ (F (⟨y, hy⟩, t)) = b := (hFromTwist t ⟨y, hKP hy⟩).mpr he
    refine ⟨(⟨y, hy⟩, t), hFz, ?_⟩
    let e := orbitFibreEquiv_parameters (fun _ hx _ hy => torusInExtension_mul_comm P hP hr hx hy)
      (regularOdd hTP) (regularOdd_centralizer hTP ha hr) b
    have hft : (F (⟨y, hy⟩, t)).2 ∈ regularOdd hTP := ⟨t, ht, rfl⟩
    have hq := e.injective (a₁ := ⟨F (⟨y, hy⟩, t), hft, hFz⟩)
      (a₂ := ⟨z, ⟨t, ht, ht'⟩, hz⟩) (Subtype.ext ht')
    exact congrArg Subtype.val hq
  · rintro ⟨⟨x, t⟩, hx, rfl⟩
    have he := (hFromTwist t ⟨x.val, hKP x.2⟩).mp hx
    have hconj : IsTwistedConjugate P (κ).inverseUnits t.val t₀.val := ⟨x.val, hKP x.2, he⟩
    exact ⟨⟨t, (regular_square_of_twistedConjugate hconj).mp hr, rfl⟩, hx⟩


set_option maxHeartbeats 800000 in
private theorem oddT_conjugacy_iff (hr : Reg (a * a)) (s t : T) :
    (∃ x : E, x⁻¹ * (ot s).val * x = (ot t).val) ↔
      IsTwistedConjugate P (κ).inverseUnits s.val t.val := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := exists_even_coset_rep (P := P) (hP := hP) (a := a) (leftQuotientMap H x)
    let Φ := conjOrbitMap H (fun _ hz _ hw => torusInExtension_mul_comm P hP hr hz hw)
    have he := congrArg (fun q => Φ (q, ot s)) hy
    dsimp only [Φ] at he
    rw [conjOrbitMap_mk, conjOrbitMap_mk, hx] at he
    simp only [oddT_val, evenIn_conj_oddIn] at he
    exact ⟨y.val, y.2, congrArg Subtype.val (oddIn_injective P hP he)⟩
  · rintro ⟨x, hx, he⟩
    refine ⟨ee ⟨x, hx⟩, ?_⟩
    simp only [oddT_val, evenIn_conj_oddIn]
    exact congrArg (oo) (Subtype.ext he)

set_option maxHeartbeats 1000000 in
/-- Regular odd parameters in the extension and twisted-conjugate torus parameters
in the original group give equivalent fibres. -/
def regularOddParameterEquiv (t : T) (ht : Reg (t.val * t.val)) (hr : Reg (a * a)) :
    {s : T // IsTwistedConjugate P (κ).inverseUnits s.val t.val} ≃
      {u : H // u ∈ regularOdd hTP ∧ ∃ x : E, x⁻¹ * u.val * x = (ot t).val} := by
  let C := {s : T // IsTwistedConjugate P (κ).inverseUnits s.val t.val}
  let D := {u : H // u ∈ regularOdd hTP ∧ ∃ x : E, x⁻¹ * u.val * x = (ot t).val}
  let p : C → D := fun s => by
    have hsreg : Reg (s.val.val * s.val.val) :=
      (regular_square_of_twistedConjugate (P := P) (t := s.val) (v := t) s.2).mp ht
    have hmem : ot s.val ∈ regularOdd hTP := ⟨s.val, hsreg, rfl⟩
    have hconj := (oddT_conjugacy_iff (hP := hP) hTP hr s.val t).mpr s.2
    exact ⟨ot s.val, And.intro hmem hconj⟩
  change C ≃ D
  apply Equiv.ofBijective p
  constructor
  · intro s s' he
    have h : ot s.val = ot s'.val := congrArg Subtype.val he
    exact Subtype.ext ((isEmbedding_oddT hTP).injective h)
  · rintro ⟨u, ⟨s, _, rfl⟩, hx⟩
    exact ⟨⟨s, (oddT_conjugacy_iff hTP hr s t).mp hx⟩, rfl⟩

end Langlands.RealReductive.TwistedWeyl
