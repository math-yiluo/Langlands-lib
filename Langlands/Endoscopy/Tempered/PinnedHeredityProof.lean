import Langlands.Endoscopy.Tempered.PinnedHeredityStatement
import Langlands.Endoscopy.Tempered.StandardHeredityProof
import Langlands.GroupScheme.Rational.StandardCocharacterProof
import Langlands.GroupScheme.Rational.ArthurRelativeCombinatorics
import Langlands.HarmonicAnalysis.AdditiveCharacterExists

/-! # Separating root coordinates and restricting the Whittaker phase -/
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.Tempered

open GenericIntertwining.RationalWeyl Plancherel.DynamicOppositeStandardIntertwining
open HarmonicAnalysis
open Aubert.General.RationalPointFamily (SimpleRoot)

universe u

namespace RationalHeredity

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    {T : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G) {i : T.toGrp ⟶ G} (hi : IsMaximalSplitTorus i)
    {ν ζ : cocharacterLattice T} (hν : IsGenericCocharacter i ν)
    (C : SimpleCoordinates i ν)

local notation:max "Y" ρ:max => (CommGroupScheme.groupHom ρ ≫ i)
local notation "pt" => (Over.mk (𝟙 (Spec (CommRingCat.of k))))

include hG hi hν in
private theorem separate {a b : characterLattice T}
    (ha : a ∈ simpleRelativeRoots i ν) (hb : b ∈ RelativeRoot.indivisiblePositiveRoots i ν)
    (hne : a ≠ b) :
    ∃ τ, 0 < latticePairing T a τ ∧ latticePairing T b τ = 0 := by
  let _ := hi.isSplitSubtorus.mono
  obtain ⟨δ, hδ⟩ := (standardCocharacter k G hG T i hi ν hν {a} (Set.singleton_subset_iff.mpr ha)).1
  have hzero := hδ.2.1 a (Set.mem_singleton a)
  have hpos : 0 < latticePairing T b δ := by
    apply (hδ.pairing_pos_iff_not_mem_closure i ν ⟨hb.1.1, hb.2⟩).2
    intro h
    obtain ⟨n, hn⟩ := AddSubmonoid.mem_closure_singleton.mp h
    rcases Nat.lt_trichotomy n 1 with hlt | heq | hgt
    · have : n = 0 := by omega
      rw [this, zero_smul] at hn
      have hp := hb.2
      rw [← hn, map_zero, LinearMap.zero_apply] at hp
      exact lt_irrefl _ hp
    · rw [heq, one_smul] at hn
      exact hne hn
    · exact hb.1.2 a ha.1.1 n hgt hn
  refine ⟨latticePairing T b δ • ν - latticePairing T b ν • δ, ?_, ?_⟩
  · simpa only [map_sub, map_smul, smul_eq_mul, hzero, mul_zero, sub_zero] using
      mul_pos hpos ha.1.2
  · simp only [map_sub, map_smul, smul_eq_mul, mul_comm, sub_self]

variable [CharZero k]

private theorem vanish (a : SimpleRoot i ν) (b : characterLattice T)
    (x : radical (Y ν)) (hx : x.val ∈ (RelativeRoot.subgroup i b).carrier pt)
    (τ : cocharacterLattice T) (hp : 0 < latticePairing T a.val τ)
    (hz : latticePairing T b τ = 0) : C.entry a x = 0 := by
  let t : kˣ := Units.mk0 2 (by norm_num)
  let z := gmBasePoint t ≫ (Y τ).hom.hom
  have hc := RelativeRoot.subgroup_le_dynamicCentralizer_of_pairing_eq_zero i b τ hz pt hx
  rw [← torusCentralizer_gm_eq_dynamicCentralizer, mem_torusCentralizer] at hc
  have hcomm : Commute x.val z := by
    simpa only [Category.id_comp] using hc pt (𝟙 _) (gmBasePoint t)
  have he : x.val = z * x.val * z⁻¹ := by rw [← hcomm.eq, mul_inv_cancel_right]
  have h := C.scale a τ t x x he
  have two : (t : k) ^ (latticePairing T a.val τ) ≠ 1 := by
    let n := (latticePairing T a.val τ).toNat
    have hn : n ≠ 0 := by
      unfold n
      omega
    have hh : (2 : ℕ) ^ n ≠ 1 := (one_lt_pow₀ (by decide : (1 : ℕ) < 2) hn).ne'
    change (2 : k) ^ (latticePairing T a.val τ) ≠ 1
    rw [← Int.toNat_of_nonneg hp.le, zpow_natCast]
    exact_mod_cast hh
  by_contra hne
  exact two (mul_right_cancel₀ hne (h.symm.trans (one_mul _).symm))

variable [Mono i.hom.hom.left] [Fintype (SimpleRoot i ν)]

include hG hi hν

private theorem single (b : SimpleRoot i ν) (x : radical (Y ν))
    (hx : x.val ∈ (RelativeRoot.subgroup i b.val).carrier pt) :
    ∑ a, C.entry a x = C.entry b x := by
  apply Fintype.sum_eq_single b
  intro a hne
  have hb : b.val ∈ RelativeRoot.indivisiblePositiveRoots i ν :=
    ⟨ArthurRelative.simpleRelativeRoots_subset_indivisibleRoots hG hi ν b.property, b.property.1.2⟩
  obtain ⟨τ, hp, hz⟩ := separate hG hi hν a.property hb (fun e => hne (Subtype.ext e))
  exact vanish C a b.val x hx τ hp hz

omit [Fintype (SimpleRoot i ν)] in
private theorem transported_vanish (w : normalizerPoints i) (hw : Aligned i ν ζ w)
    (a : SimpleRoot i ν) {b : characterLattice T}
    (hb : b ∈ RelativeRoot.indivisiblePositiveRoots i ν) (hbζ : latticePairing T b ζ = 0)
    (hne : weylAction i w a.val ≠ b) (y : radical (Y ν))
    (hy : y.val ∈ (RelativeRoot.subgroup i (weylAction i w⁻¹ b)).carrier pt) :
    C.entry a y = 0 := by
  obtain ⟨J₀, J₁, h₀, h₁, he⟩ := hw
  have hz (τ : cocharacterLattice T) :
      latticePairing T (weylAction i w⁻¹ b) (associatedOppositeCocharacter i w τ) =
        -latticePairing T b τ := by
    rw [latticePairing_associatedOppositeCocharacter, ← LinearEquiv.mul_apply,
      ← map_mul, mul_inv_cancel, map_one]
    rfl
  by_cases ha : a.val ∈ J₀
  · have ha' : weylAction i w a.val ∈ simpleRelativeRoots i ν :=
      h₁.1 (he ▸ Set.mem_image_of_mem _ ha)
    obtain ⟨τ, hp, hzero⟩ := separate hG hi hν ha' hb hne
    apply vanish C a _ y hy (-(associatedOppositeCocharacter i w τ))
    · rwa [map_neg, latticePairing_associatedOppositeCocharacter, neg_neg]
    · rw [map_neg, hz τ, hzero, neg_zero, neg_zero]
  · apply vanish C a _ y hy (associatedOppositeCocharacter i w ζ) (h₀.2.2 _ a.property ha)
    rw [hz ζ, hbζ, neg_zero]

private theorem restrict_sum (w : normalizerPoints i) (hw : Aligned i ν ζ w)
    (hC : C.Compatible ζ w) {b : characterLattice T}
    (hb : b ∈ RelativeRoot.indivisiblePositiveRoots i ν) (hbζ : latticePairing T b ζ = 0)
    (x y : radical (Y ν)) (hx : x.val ∈ (RelativeRoot.subgroup i b).carrier pt)
    (he : y.val = w.val⁻¹ * x.val * w.val) :
    ∑ a, C.entry a y = ∑ a, C.entry a x := by
  have hy : y.val ∈ (RelativeRoot.subgroup i (weylAction i w⁻¹ b)).carrier pt := by
    rw [he]
    simpa only [constantPoint_self, Subgroup.coe_inv, inv_inv] using
      RelativeRoot.normalizer_conj_mem i b w⁻¹ hx
  have hv := fun a hne => transported_vanish hG hi hν C w hw a hb hbζ hne y hy
  obtain ⟨J₀, J₁, h₀, h₁, hJ⟩ := hw
  by_cases hsimple : b ∈ simpleRelativeRoots i ν
  · have hb' : b ∈ J₁ := by
      by_contra hn
      exact (h₁.2.2 _ hsimple hn).ne' hbζ
    rw [← hJ] at hb'
    obtain ⟨a, ha, hab⟩ := hb'
    let a' : SimpleRoot i ν := ⟨a, h₀.1 ha⟩
    let b' : SimpleRoot i ν := ⟨b, hsimple⟩
    rw [single hG hi hν C b' x hx, Fintype.sum_eq_single a']
    · exact hC a' b' hab hbζ x y hx he
    · intro c hne
      exact hv c (fun h => hne (Subtype.ext ((weylAction i w).injective (h.trans hab.symm))))
  · have hleft : ∀ a, C.entry a y = 0 := by
      intro a
      apply hv
      intro heq
      have ha : a.val ∈ J₀ := by
        by_contra hn
        have hp := h₀.2.2 _ a.property hn
        rw [latticePairing_associatedOppositeCocharacter, heq, hbζ, neg_zero] at hp
        exact lt_irrefl _ hp
      apply hsimple
      apply h₁.1
      rw [← hJ]
      exact ⟨a.val, ha, heq⟩
    have hright : ∀ a, C.entry a x = 0 := by
      intro a
      obtain ⟨τ, hp, hz⟩ := separate hG hi hν a.property hb (fun e => hsimple (e ▸ a.property))
      exact vanish C a b x hx τ hp hz
    simp only [hleft, hright, Finset.sum_const_zero]

end RationalHeredity

open RationalHeredity

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem pinnedHeredity : PinnedHeredityStatement.{u} := by
  intro k _ _ _ _ _ G hG T i hi ν ζ
  let _ := hG.isAffineHom
  let _ := hG.smooth
  let _ := hi.isSplitSubtorus.mono
  let _ := (hi.isSplitSubtorus.1.finite_simpleRelativeRoots i ν).fintype
  let U := radical (CommGroupScheme.groupHom ν ≫ i)
  dsimp only
  intro hν hζ C ψ hcont
  have hc : Nondegenerate i ν (C.phase ψ) := by
    intro a ha
    obtain ⟨s, hs⟩ := AddChar.ne_one_iff.mp ψ.complex_ne_one
    let a' : SimpleRoot i ν := ⟨a, ha⟩
    obtain ⟨x, hx, he⟩ := C.onto a' s
    refine ⟨x, hx, fun h => hs ?_⟩
    have h' : ψ.complex (∑ b, C.entry b x) = 1 := congrArg Units.val h
    rwa [single hG hi hν C a' x hx, he] at h'
  have ho : IsOpen ((C.phase ψ).ker : Set U) := by
    have ht : Continuous (fun x : U => ∑ a, C.entry a x) := continuous_finsetSum _ (fun a _ => hcont a)
    have hl := ((isLocallyConstant_of_continuous_addChar _ ψ.continuous_complex).comp_continuous ht).isOpen_fiber 1
    have he : ((C.phase ψ).ker : Set U) = {x : U | ψ.complex (∑ a, C.entry a x) = 1} := by
      ext x
      exact ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩
    rw [he]
    exact hl
  refine ⟨hc, ho, ?_⟩
  intro w hw hC
  obtain ⟨-, htest, hcells⟩ := standardHeredity k G hG T i hi ν ζ hν hζ
  obtain ⟨r, hr, h⟩ := hcells w hw
  have eq : (C.phase ψ).comp r = (C.phase ψ).comp (standardInclusion i ν ζ) := by
    apply htest
    intro b hb hz x hx
    have he := restrict_sum hG hi hν C w hw hC hb hz (standardInclusion i ν ζ x) (r x) hx (hr x)
    exact congrArg (fun t => Circle.toUnits (ψ t)) he
  rw [← eq]
  exact h (C.phase ψ) ho hc

end Langlands.Endoscopy.Tempered
