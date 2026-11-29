import Langlands.Global.AdelicNestedExponentRestriction
import Langlands.Global.AdelicSplitComponentShifts
import Langlands.Global.AdelicStandardPositiveLog
import Langlands.Global.CuspidalTestExpansion.ProperPiece
import Langlands.Global.CuspidalTestExpansion.TranslateSpan

/-! # Exponent expansion of a rational coset sum along nested standard parabolics -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Points" => AdelicGroupPoints F G
local notation "Fun" => (Points → ℂ)

/-- Pointwise summation preserves polynomial orbits of a common label and degree
bound when the family is summable at every base point. -/
theorem HasPolynomialOrbit.tsum {Ω : Type*} {J : Idx}
    {ν : ComplexCharacterParameter F (fam.P J)} {k : ℕ} {f : Ω → Fun}
    (hf : ∀ t, fam.HasPolynomialOrbit J ν k (f t)) (hsum : ∀ g, Summable (fun t => f t g)) :
    fam.HasPolynomialOrbit J ν k (fun g => ∑' t, f t g) := by
  classical
  intro g
  choose poly hpoly heval using fun t => hf t g
  obtain ⟨hV, e, helog⟩ := fam.standardPositiveLog J
  let V := RealCharacterDual F (fam.P J)
  let : FiniteDimensional ℝ V := hV
  let : FiniteDimensional ℂ (polynomialFunctions V k) := finiteDimensional_polynomialFunctions k
  have hpoint (x : V) : Summable (fun t => poly t x) := by
    let a := e.symm (Multiplicative.ofAdd x)
    have ha : characterLog F (fam.P J) a.val = x :=
      (helog a).symm.trans (congrArg Multiplicative.toAdd (e.apply_symm_apply _))
    simp only [← ha, ← heval _ _ a.property]
    exact (hsum _).mul_right _
  have hpolySum : HasSum poly (fun x : V => ∑' t, poly t x) :=
    Pi.hasSum.mpr fun x => (hpoint x).hasSum
  refine ⟨fun x : V => ∑' t, poly t x,
    (polynomialFunctions V k).closed_of_finiteDimensional.mem_of_tendsto
    hpolySum (Filter.Eventually.of_forall fun _ => Submodule.sum_mem _ fun t _ => hpoly t),
    fun a ha => ?_⟩
  change (∑' t, f t (map F (fam.P J) G (fam.p J) a * g)) *
    parameterPower F (fam.P J) (-ν) a = ∑' t, poly t (characterLog F (fam.P J) a)
  rw [← tsum_mul_right]
  exact tsum_congr fun t => heval t a ha

local notation "leviPoint[" j ", " m "]" => (map F (fam.M j) G (fam.l j ≫ fam.p j) m)

/-- Left translation by an adelic Levi point preserves the polynomial orbit along
its central split component. -/
theorem HasPolynomialOrbit.leviTranslate {J : Idx}
    {ν : ComplexCharacterParameter F (fam.P J)} {k : ℕ} {f : Fun}
    (hf : fam.HasPolynomialOrbit J ν k f) (m : AdelicGroupPoints F (fam.M J)) :
    fam.HasPolynomialOrbit J ν k (fun g => f (leviPoint[J, m] * g)) := by
  intro g
  obtain ⟨poly, hpoly, heval⟩ := hf (leviPoint[J, m] * g)
  refine ⟨poly, hpoly, fun a ha => ?_⟩
  have h := heval a ha
  let aG := map F (fam.P J) G (fam.p J) a
  change f (leviPoint[J, m] * (aG * g)) * parameterPower F (fam.P J) (-ν) a =
    poly (characterLog F (fam.P J) a)
  change f (aG * (leviPoint[J, m] * g)) * parameterPower F (fam.P J) (-ν) a =
    poly (characterLog F (fam.P J) a) at h
  have hcomm : Commute aG leviPoint[J, m] := fam.commute_positiveSplitComponent_levi J ⟨a, ha⟩ m
  simpa only [← mul_assoc, hcomm.eq] using h

private theorem summable_norm_levi_of_mem_translateSpan {Ω : Type*} {J : Idx}
    (m : Ω → AdelicGroupPoints F (fam.M J)) {U f : Fun}
    (hU : ∀ g, Summable (fun t => ‖U (leviPoint[J, m t] * g)‖))
    (hf : f ∈ fam.translateSpan J U) :
    ∀ g, Summable (fun t => ‖f (leviPoint[J, m t] * g)‖) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, rfl⟩ := hf
    intro g
    refine (hU (map F (fam.P J) G (fam.p J) a.val * g)).congr fun t => ?_
    change ‖U (leviPoint[J, m t] * (map F (fam.P J) G (fam.p J) a.val * g))‖ =
      ‖U (map F (fam.P J) G (fam.p J) a.val * (leviPoint[J, m t] * g))‖
    simp only [← mul_assoc, (fam.commute_positiveSplitComponent_levi J a (m t)).eq]
  | zero =>
    intro g
    simp
  | add f f' _ _ hf hf' =>
    intro g
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun _ => norm_add_le _ _) ((hf g).add (hf' g))
  | smul z f _ hf =>
    intro g
    simpa only [Pi.smul_apply, smul_eq_mul, norm_mul] using (hf g).mul_left ‖z‖

/-- For nested standard parabolics, the absolutely convergent rational coset sum of a
finite exponent expansion has the restricted labels with the original degree bound. -/
def RationalCosetSumExponentExpansionStatement : Prop :=
  ∀ {J₁ J : Idx} (t : NestedLeviParabolic fam J₁ J) (h : J₁ ≤ J)
    {α : Type v} (s : Finset α) (ν : α → ComplexCharacterParameter F (fam.P J₁))
    (k : ℕ) (f : α → Fun) (U : Fun),
    (∑ i ∈ s, f i) = U →
    (∀ i ∈ s, fam.HasPolynomialOrbit J₁ (ν i) k (f i)) →
    IsLeftInvariantUnder F G (rationalImage F (t.inclusion ≫ fam.p J)) U →
    (∀ g, Summable fun c : RelativeRationalCosets F (t.inclusion ≫ fam.p J) (fam.p J) =>
      ‖U ((c.out : Points) * g)‖) →
    ∃ terms : α → Fun,
      (∀ i ∈ s, fam.HasPolynomialOrbit J (fam.nestedExponentRestrict h (ν i)) k (terms i)) ∧
      ∀ g, (∑' c : RelativeRationalCosets F (t.inclusion ≫ fam.p J) (fam.p J),
        U ((c.out : Points) * g)) = ∑ i ∈ s, terms i g

set_option maxHeartbeats 2000000 in
theorem rationalCosetSumExponentExpansion : fam.RationalCosetSumExponentExpansionStatement := by
  classical
  intro J₁ J t h α s ν k f U hdecomp horbit hinv habs
  let Cosets := RelativeRationalCosets F (t.inclusion ≫ fam.p J) (fam.p J)
  choose b hb m hm using fun c : Cosets =>
    t.exists_mul_leviRational (c.out : Points) c.out.property
  let lift (c : Cosets) := rational F (fam.M J) (m c)
  have hchange (c : Cosets) (g : Points) : U ((c.out : Points) * g) =
      U (leviPoint[J, lift c] * g) := by
    rw [hm c, mul_assoc, hinv _ (hb c)]
  have hsum (g : Points) : Summable (fun c : Cosets => ‖U (leviPoint[J, lift c] * g)‖) :=
    (habs g).congr fun c => congrArg norm (hchange c g)
  let label (i : α) := fam.nestedExponentRestrict h (ν i)
  let labels := s.image label
  let fiber (z : ComplexCharacterParameter F (fam.P J)) := s.filter fun i => label i = z
  let grouped (z : ComplexCharacterParameter F (fam.P J)) : Fun := ∑ i ∈ fiber z, f i
  have hmaps (i : α) (hi : i ∈ s) : label i ∈ labels := Finset.mem_image_of_mem label hi
  have htotal : (∑ z ∈ labels, grouped z) = U :=
    (Finset.sum_fiberwise_of_maps_to hmaps f).trans hdecomp
  have hgroup (z : ComplexCharacterParameter F (fam.P J)) :
      fam.HasPolynomialOrbit J z k (grouped z) := by
    change grouped z ∈ fam.polynomialOrbitSubmodule J z k
    refine Submodule.sum_mem _ fun i hi => ?_
    obtain ⟨his, hiz⟩ := Finset.mem_filter.mp hi
    rw [← hiz]
    exact fam.nestedPolynomialOrbitRestriction J₁ J h (ν i) k (f i) (horbit i his)
  have hgroupSum z (hz : z ∈ labels) (g : Points) :
      Summable (fun c : Cosets => grouped z (leviPoint[J, lift c] * g)) := by
    have hspan := fam.mem_translateSpan_of_sum J labels grouped (fun z _ => ⟨k, hgroup z⟩) z hz
    rw [htotal] at hspan
    exact (fam.summable_norm_levi_of_mem_translateSpan lift hsum hspan g).of_norm
  let series (z : ComplexCharacterParameter F (fam.P J)) : Fun :=
    fun g => ∑' c : Cosets, grouped z (leviPoint[J, lift c] * g)
  have hseries z (hz : z ∈ labels) : fam.HasPolynomialOrbit J z k (series z) :=
    HasPolynomialOrbit.tsum fam (fun c => HasPolynomialOrbit.leviTranslate fam (hgroup z) (lift c))
      (hgroupSum z hz)
  let terms (i : α) : Fun := ((fiber (label i)).card : ℂ)⁻¹ • series (label i)
  refine ⟨terms, fun i hi => Submodule.smul_mem
    (fam.polynomialOrbitSubmodule J (label i) k) _ (hseries _ (hmaps i hi)), fun g => ?_⟩
  calc
    (∑' c : Cosets, U ((c.out : Points) * g)) =
        ∑' c : Cosets, U (leviPoint[J, lift c] * g) := tsum_congr fun c => hchange c g
    _ = ∑ z ∈ labels, series z g := by
      simp only [series, ← Summable.tsum_finsetSum (fun z hz => hgroupSum z hz g)]
      exact tsum_congr fun c => by rw [← Finset.sum_apply, htotal]
    _ = ∑ z ∈ labels, ∑ i ∈ fiber z, terms i g := by
      refine Finset.sum_congr rfl fun z hz => ?_
      obtain ⟨i, his, hiz⟩ := Finset.mem_image.mp hz
      have hpos : 0 < (fiber z).card := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨his, hiz⟩⟩
      have hcard : ((fiber z).card : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      symm
      calc
        (∑ i ∈ fiber z, terms i g) = ∑ _ ∈ fiber z, ((fiber z).card : ℂ)⁻¹ * series z g := by
          refine Finset.sum_congr rfl fun j hj => ?_
          simp only [terms, Pi.smul_apply, smul_eq_mul, (Finset.mem_filter.mp hj).2]
        _ = series z g := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
    _ = ∑ i ∈ s, terms i g := Finset.sum_fiberwise_of_maps_to hmaps (fun i => terms i g)

end Langlands.Global.StandardParabolicFamily
