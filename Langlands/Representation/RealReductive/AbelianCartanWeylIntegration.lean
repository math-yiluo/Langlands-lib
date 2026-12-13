import Langlands.Representation.RealReductive.CartanWeylCharacterPairing
import Langlands.Representation.RealReductive.CompactCartanSliceRoots
import Langlands.Representation.RealReductive.WeylDiscriminantRank

/-! # Weyl integration for a single abelian Cartan in a group of inner type

This adapts the CartanWeylSubgroup through CartanWeylIntegral argument to use
commutativity on the given subgroup and the general discriminant rank formula.
-/

noncomputable section

open Langlands.LinearLieGroup Langlands.QuotientIntegration MeasureTheory MeasureTheory.Measure
  Set Topology
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open private isExpLieAlgebra_cartanUnits from Langlands.Representation.RealReductive.CartanWeylSubgroup
open private adjoint_zeroGroup_commutes_inclusion transverseDet_full_eq_coeff
  charpoly_adjointDifference_inv from Langlands.Representation.RealReductive.CartanWeylDenominator
open private conjSubalgebra_fixedSubalgebra leftCoset_mul_eq_iff conj_eq_of_orbit_eq from
  Langlands.Representation.RealReductive.CartanWeylFibres
open private isMulRightInvariant_of_compatible from Langlands.Representation.RealReductive.CartanWeylPushforward

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

variable {h k : LieSubalgebra ℝ R.lieAlgebra}

section Geometry
open LieAlgebra LinearMap Module

/-- The Weyl discriminant is invariant under conjugation. -/
theorem weylDiscriminant_mul_conj (g x : G) :
    R.weylDiscriminant (g * x * g⁻¹) = R.weylDiscriminant x := by
  rw [R.weylDiscriminant_eq_coeff_adjointDifference_at_rank,
    R.weylDiscriminant_eq_coeff_adjointDifference_at_rank]
  have he : (R.adjoint g).conj (R.adjointDifference x) = R.adjointDifference (g * x * g⁻¹) := by
    apply LinearMap.ext
    intro X
    simp only [LinearEquiv.conj_apply_apply, R.adjointDifference_apply, map_sub, map_mul, map_inv,
      LinearEquiv.mul_apply, LinearEquiv.apply_symm_apply]
    rfl
  rw [← he, LinearEquiv.charpoly_conj]

theorem isRegular_mul_conj_iff (a g : G) :
    R.IsRegular (a * g * a⁻¹) ↔ R.IsRegular g := by
  unfold IsRegular
  rw [R.weylDiscriminant_mul_conj]

/-- Conjugation of a regular element determines the conjugation of its Cartan subgroup. -/
theorem map_cartanSubgroup_of_regular_conjugate
    (hh : R.IsCartanSubalgebra h) (hk : R.IsCartanSubalgebra k) {s t : R.zeroGroup}
    (hs : R.IsRegular (s : G)) (hsH : s ∈ R.cartanSubgroup h) (htK : t ∈ R.cartanSubgroup k)
    (a : R.zeroGroup) (ha : a * s * a⁻¹ = t) :
    (R.cartanSubgroup h).map (MulAut.conj a).toMonoidHom = R.cartanSubgroup k := by
  have haG : (a : G) * (s : G) * (a : G)⁻¹ = (t : G) := congrArg Subtype.val ha
  have ht : R.IsRegular (t : G) := haG ▸ (R.isRegular_mul_conj_iff _ _).mpr hs
  rw [← R.cartanSubgroup_conjSubalgebra,
    eq_fixedSubalgebra_of_isRegular_of_le hs hh (fun X hX =>
      R.mem_fixedSubalgebra.mpr (R.mem_cartanSubgroup.mp hsH X hX)),
    eq_fixedSubalgebra_of_isRegular_of_le ht hk (fun X hX =>
      R.mem_fixedSubalgebra.mpr (R.mem_cartanSubgroup.mp htK X hX)),
    conjSubalgebra_fixedSubalgebra R, haG]

variable (hC : ∀ {x y : R.zeroGroup}, x ∈ R.cartanSubgroup h → y ∈ R.cartanSubgroup h → Commute x y)

include hC in
private theorem abelian_cartanRange (hh : R.IsCartanSubalgebra h) :
    R.isExpLieAlgebra_zeroGroupUnits.IsAbelianLieSubgroup
      (R.cartanRangeSubgroup h) (R.cartanLieSubmoduleInZeroGroup h) := by
  let e := R.zeroGroupUnitsEquiv
  let hc := isExpLieAlgebra_cartanUnits R hh
  have mem_symm (a : R.zeroGroupToUnits.range) (ha : a ∈ R.cartanRangeSubgroup h) :
      e.symm a ∈ R.cartanSubgroup h := by
    apply (R.zeroGroupUnitsEquiv_mem_cartanRangeSubgroup h _).mp
    change e (e.symm a) ∈ R.cartanRangeSubgroup h
    rwa [e.apply_symm_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Y hY
    exact hc.expUnit_mem _ ⟨Y, hY, rfl⟩
  · intro ε hε
    let U := hc.nhd ∩ Metric.ball (0 : A) ε
    let V := expPartialHomeomorph A '' U
    have hV : IsOpen V :=
      (expPartialHomeomorph A).isOpen_image_of_subset_source
        (hc.isOpen_nhd.inter Metric.isOpen_ball) (fun _ hx => hc.nhd_subset hx.1)
    have h1 : (1 : A) ∈ V :=
      ⟨0, ⟨hc.zero_mem_nhd, Metric.mem_ball_self hε⟩, NormedSpace.exp_zero⟩
    refine ⟨_, (hV.preimage (continuous_val_val R.zeroGroupToUnits.range)).mem_nhds h1, ?_⟩
    intro a ha haN
    obtain ⟨Y, hY, he⟩ := haN
    have hYu : expUnit A Y = (a : Aˣ) := Units.ext he
    have hYW := hc.mem_of_mem_nhd hY.1 (hYu ▸ ha)
    obtain ⟨Z, hZ, rfl⟩ := hYW
    exact ⟨Z, hZ, by simpa [Metric.mem_ball, dist_zero_right] using hY.2, Subtype.ext hYu.symm⟩
  · intro a ha b hb
    apply e.symm.injective
    simpa only [map_mul] using (hC (mem_symm a ha) (mem_symm b hb)).eq
  · intro Y hY Z hZ
    exact R.commute_of_mem_cartan hh hY hZ
  · intro a ha Y hY
    have he := R.mem_cartanSubgroup.mp (mem_symm a ha) (R.zeroLieAlgebraInclusion Y) hY
    apply Subtype.ext
    rw [IsExpLieAlgebra.adjoint_val]
    have hva : (a : Aˣ) = R.toUnits (e.symm a : G) :=
      congrArg Subtype.val (e.apply_symm_apply a).symm
    rw [hva]
    exact congrArg Subtype.val he

include hC in
private theorem denominator_abelian_cartanRange (hI : R.IsInnerType) (hh : R.IsCartanSubalgebra h)
    (g : R.cartanSubgroup h) :
    R.isExpLieAlgebra_zeroGroupUnits.weylDenominator (R.cartanLieSubmoduleInZeroGroup h)
      (R.cartanRangeEquiv h g) = R.weylDiscriminant (g : G) := by
  let W := R.cartanLieSubmoduleInZeroGroup h
  let P := h.toSubmodule
  let k := R.isExpLieAlgebra_zeroGroupUnits
  let e := R.cartanLieQuotientEquiv hI hh
  let z := R.zeroGroupUnitsEquiv (g : R.zeroGroup)
  let T₀ : Module.End ℝ R.zeroGroupLieAlgebra := LinearMap.id - (k.adjoint z⁻¹).toLinearMap
  let T : Module.End ℝ R.lieAlgebra := -R.adjointDifference ((g⁻¹ : R.cartanSubgroup h) : G)
  have hT₀ : W ≤ W.comap T₀ := k.le_comap_of_mem (R.abelian_cartanRange hC hh)
    (R.cartanRangeEquiv h g).property
  have hTp : P ≤ P.comap T := by
    intro Y hY
    change -(R.adjointDifference ((g⁻¹ : R.cartanSubgroup h) : G) Y) ∈ P
    rw [R.adjointDifference_apply, R.mem_cartanSubgroup.mp g⁻¹.property Y hY, sub_self, neg_zero]
    exact P.zero_mem
  have hcomm (X : R.zeroGroupLieAlgebra) :
      R.zeroLieAlgebraInclusion (T₀ X) = T (R.zeroLieAlgebraInclusion X) := by
    change R.zeroLieAlgebraInclusion (X - k.adjoint z⁻¹ X) =
      -(R.adjoint ((g⁻¹ : R.cartanSubgroup h) : G) (R.zeroLieAlgebraInclusion X) -
        R.zeroLieAlgebraInclusion X)
    rw [map_sub, ← map_inv R.zeroGroupUnitsEquiv, adjoint_zeroGroup_commutes_inclusion R, neg_sub]
    rfl
  have hQ : e.conj (W.mapQ W T₀ hT₀) = P.mapQ P T hTp := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    induction y using Submodule.Quotient.induction_on with
    | H Y =>
      simp only [e, Submodule.mapQ_apply, R.cartanLieQuotientEquiv_mk, hcomm]
  calc
    _ = (W.mapQ W T₀ hT₀).det := transverseDet_eq W T₀ hT₀
    _ = transverseDet P T := by
      rw [transverseDet_eq P T hTp, ← hQ]
      exact (LinearMap.det_conj (W.mapQ W T₀ hT₀) e).symm
    _ = (R.adjointDifference ((g⁻¹ : R.cartanSubgroup h) : G)).charpoly.coeff (finrank ℝ h) :=
      transverseDet_full_eq_coeff R hh g⁻¹
    _ = _ := by
      change (R.adjointDifference (g : G)⁻¹).charpoly.coeff (finrank ℝ h) = _
      rw [charpoly_adjointDifference_inv R,
        R.weylDiscriminant_eq_coeff_adjointDifference_at_rank, R.finrank_cartan_eq_rank hh]

end Geometry

variable (hC : ∀ {x y : R.zeroGroup}, x ∈ R.cartanSubgroup h → y ∈ R.cartanSubgroup h → Commute x y)

/-- The conjugation map for a Cartan subgroup known to be abelian. -/
def abelianCartanOrbit (hh : R.IsCartanSubalgebra h) :
    LeftQuotient (R.cartanSubgroup h) × R.cartanSubgroup h → R.zeroGroup :=
  fun z => R.zeroGroupUnitsEquiv.symm
    (conjOrbitMap (R.cartanRangeSubgroup h) (R.abelian_cartanRange hC hh).mul_comm
      (R.cartanQuotientEquiv h z.1, R.cartanRangeEquiv h z.2))

@[simp] theorem abelianCartanOrbit_mk (hh : R.IsCartanSubalgebra h)
    (x : R.zeroGroup) (s : R.cartanSubgroup h) :
    R.abelianCartanOrbit hC hh (Quotient.mk _ x, s) = x⁻¹ * (s : R.zeroGroup) * x := by
  change R.zeroGroupUnitsEquiv.symm
    ((R.zeroGroupUnitsEquiv x)⁻¹ * R.zeroGroupUnitsEquiv (s : R.zeroGroup) *
      R.zeroGroupUnitsEquiv x) = _
  rw [← map_inv, ← map_mul, ← map_mul, ContinuousMulEquiv.symm_apply_apply]

theorem continuous_abelianCartanOrbit (hh : R.IsCartanSubalgebra h) :
    Continuous (R.abelianCartanOrbit hC hh) :=
  R.zeroGroupUnitsEquiv.symm.continuous.comp
    ((continuous_conjOrbitMap _ (R.abelian_cartanRange hC hh).mul_comm).comp
      (((R.cartanQuotientEquiv h).continuous.comp continuous_fst).prodMk
        ((R.cartanRangeEquiv h).continuous.comp continuous_snd)))

theorem natCard_abelianCartanOrbit_regular_fibre
    (hh : R.IsCartanSubalgebra h) (x : R.zeroGroup) (s : R.cartanSubgroup h)
    (hs : R.IsRegular (s : G)) :
    Nat.card {z : LeftQuotient (R.cartanSubgroup h) × R.cartanSubgroup h //
      R.IsRegular (z.2 : G) ∧ R.abelianCartanOrbit hC hh z = x⁻¹ * (s : R.zeroGroup) * x} =
      Nat.card (R.cartanWeylGroup h) := by
  let H := R.cartanSubgroup h
  let N := Subgroup.normalizer (H : Set R.zeroGroup)
  let F := {z : LeftQuotient H × H //
    R.IsRegular (z.2 : G) ∧ R.abelianCartanOrbit hC hh z = x⁻¹ * (s : R.zeroGroup) * x}
  have fst_inj : Function.Injective (fun z : F => z.val.1) := by
    rintro ⟨⟨q, t⟩, ht⟩ ⟨⟨p, w⟩, hw⟩ (he : q = p)
    subst p
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q
    have he := ht.2.trans hw.2.symm
    rw [R.abelianCartanOrbit_mk, R.abelianCartanOrbit_mk] at he
    have he' : t = w := Subtype.ext (mul_left_cancel (mul_right_cancel he))
    subst w
    rfl
  let conjugate (n : N) : H :=
    ⟨(n : R.zeroGroup) * (s : R.zeroGroup) * (n : R.zeroGroup)⁻¹,
      (Subgroup.mem_normalizer_iff.mp n.property _).mp s.property⟩
  let representative (n : N) : F := ⟨(Quotient.mk _ ((n : R.zeroGroup) * x), conjugate n), by
    refine ⟨(R.isRegular_mul_conj_iff _ _).mpr hs, ?_⟩
    rw [R.abelianCartanOrbit_mk]
    dsimp [conjugate]
    group⟩
  have hrel (n m : N) : representative n = representative m ↔
      QuotientGroup.rightRel (H.subgroupOf N) n m := by
    rw [← fst_inj.eq_iff]
    change Quotient.mk (QuotientGroup.rightRel H) ((n : R.zeroGroup) * x) =
      Quotient.mk _ ((m : R.zeroGroup) * x) ↔ _
    rw [leftCoset_mul_eq_iff, QuotientGroup.rightRel_apply]
    rfl
  let f : LeftQuotient (H.subgroupOf N) → F :=
    Quotient.lift representative (fun n m hnm => (hrel n m).mpr hnm)
  have hbij : Function.Bijective f := by
    constructor
    · intro p q
      obtain ⟨n, rfl⟩ := Quotient.exists_rep p
      obtain ⟨m, rfl⟩ := Quotient.exists_rep q
      exact fun he => Quotient.sound ((hrel n m).mp he)
    · rintro ⟨⟨q, t⟩, ht⟩
      obtain ⟨y, rfl⟩ := Quotient.exists_rep q
      let a := y * x⁻¹
      have he := ht.2
      rw [R.abelianCartanOrbit_mk] at he
      have ha : a * (s : R.zeroGroup) * a⁻¹ = (t : R.zeroGroup) :=
        conj_eq_of_orbit_eq he.symm
      have haN : a ∈ N := Subgroup.mem_normalizer_iff_map_conj_eq.mpr
        (R.map_cartanSubgroup_of_regular_conjugate hh hh hs s.property t.property a ha)
      refine ⟨Quotient.mk _ ⟨a, haN⟩, fst_inj ?_⟩
      change Quotient.mk (QuotientGroup.rightRel H) (a * x) = Quotient.mk _ y
      rw [show a * x = y by dsimp [a]; group]
  exact Nat.card_congr ((Equiv.ofBijective f hbij).symm.trans
    (QuotientGroup.quotientRightRelEquivQuotientLeftRel (H.subgroupOf N)))

theorem image_abelianCartanOrbit_regular (hh : R.IsCartanSubalgebra h) :
    R.abelianCartanOrbit hC hh '' {z | R.IsRegular (z.2 : G)} = R.cartanRegularConjugates h := by
  ext g
  constructor
  · rintro ⟨⟨q, s⟩, hs, hEq⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact ⟨x, s, hs, (R.abelianCartanOrbit_mk hC hh x s).symm.trans hEq⟩
  · rintro ⟨x, s, hs, hEq⟩
    exact ⟨(Quotient.mk _ x, s), hs, (R.abelianCartanOrbit_mk hC hh x s).trans hEq⟩

set_option maxHeartbeats 1000000 in
/-- The weighted quotient-by-Cartan measure pushes forward to Haar measure on the associated
regular conjugates, multiplied by the number of regular preimages. -/
theorem map_abelianCartanOrbit_eq_smul (hI : R.IsInnerType) (hh : R.IsThetaStableCartan h)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure (R.cartanSubgroup h)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (R.cartanSubgroup h)))
    (hc : IsCompatible (R.cartanSubgroup h) μ μH ν) :
    (ν.prod (μH.withDensity (R.cartanWeylDensity h))).map
        (R.abelianCartanOrbit hC hh.1) =
      (Nat.card (R.cartanWeylGroup h) : ℝ≥0∞) • μ.restrict (R.cartanRegularConjugates h) := by
  let H := R.cartanSubgroup h
  let Z := R.zeroGroupToUnits.range
  let K := R.cartanRangeSubgroup h
  let e := R.zeroGroupUnitsEquiv
  let eH := R.cartanRangeEquiv h
  let eQ := R.cartanQuotientEquiv h
  let eP := eQ.prodCongr eH.toHomeomorph
  have hZc : IsClosed (Z : Set Aˣ) := R.isClosedEmbedding_zeroGroupToUnits.isClosed_range
  have hKc : IsClosed (K : Set Z) :=
    (R.isClosed_cartanUnitsSubgroup h).preimage continuous_subtype_val
  have : SecondCountableTopology Z := secondCountableTopology_subgroup Z
  have : LocallyCompactSpace Z := hZc.locallyCompactSpace
  have : LocallyCompactSpace K := hKc.locallyCompactSpace
  have : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set Z)
  have : SecondCountableTopology (LeftQuotient K) :=
    (leftQuotient_isOpenQuotientMap K).secondCountableTopology
  have : SecondCountableTopology R.zeroGroup := e.toHomeomorph.secondCountableTopology
  have : LocallyCompactSpace R.zeroGroup := R.isClosedEmbedding_zeroGroupToUnits.locallyCompactSpace
  have : LocallyCompactSpace H := (R.isClosed_cartanSubgroup h).locallyCompactSpace
  have : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set R.zeroGroup)
  let : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let : MeasurableSpace (LeftQuotient K) := borel (LeftQuotient K)
  have : BorelSpace (LeftQuotient K) := ⟨rfl⟩
  let k := R.isExpLieAlgebra_zeroGroupUnits
  let W := R.cartanLieSubmoduleInZeroGroup h
  let hA := R.abelian_cartanRange hC hh.1
  let μ' := μ.map e
  let μH' := μH.map eH
  let ν' := ν.map eQ
  have : IsHaarMeasure μ' := e.isHaarMeasure_map μ
  have : IsHaarMeasure μH' := eH.isHaarMeasure_map μH
  have : IsMulRightInvariant μH' := isMulRightInvariant_map eH μH
  have hc' : IsCompatible K μ' μH' ν' :=
    isCompatible_map_equiv e H K eH (fun _ => rfl) eQ (R.cartanQuotientEquiv_mk h) μ μH ν hc
  have : IsMulRightInvariant μ' := isMulRightInvariant_of_compatible μ' μH' ν' hc'
  obtain ⟨V, hV⟩ := W.exists_isCompl
  let p := W.projection V hV
  have hpW : ∀ X, p X ∈ W := Submodule.projection_apply_mem hV
  have hWp : ∀ X ∈ W, p X = X := fun _ hX => Submodule.projection_apply_of_mem_left hV hX
  let m := Nat.card (R.cartanWeylGroup h)
  have : Finite (R.cartanWeylGroup h) := R.finite_cartanWeylGroup_of_thetaStable
    hI hh
  have hm : 0 < m := Nat.card_pos
  let Φ := conjOrbitMap K hA.mul_comm
  let ψ := R.abelianCartanOrbit hC hh.1
  have hCom (z : LeftQuotient H × H) : e (ψ z) = Φ (eP z) := e.apply_symm_apply _
  have hD (s : H) : k.weylDenominator W (eH s) = R.weylDiscriminant (s : G) :=
    R.denominator_abelian_cartanRange hC hI hh.1 s
  have hreg (z : LeftQuotient H × H) :
      R.IsRegular (z.2 : G) ↔ k.weylDenominator W (eP z).2 ≠ 0 := by
    change R.IsRegular (z.2 : G) ↔ k.weylDenominator W (eH z.2) ≠ 0
    rw [hD, IsRegular]
  have hfiber (z' : LeftQuotient K × K) (hz' : k.weylDenominator W z'.2 ≠ 0) :
      Nat.card {w : LeftQuotient K × K // k.weylDenominator W w.2 ≠ 0 ∧ Φ w = Φ z'} = m := by
    obtain ⟨z, rfl⟩ := eP.surjective z'
    have he := eP.toEquiv.subtypeEquiv (p := fun w => R.IsRegular (w.2 : G) ∧ ψ w = ψ z)
      (q := fun w => k.weylDenominator W w.2 ≠ 0 ∧ Φ w = Φ (eP z)) (fun w => by
        change _ ↔ k.weylDenominator W (eP w).2 ≠ 0 ∧ Φ (eP w) = Φ (eP z)
        rw [← hCom, ← hCom, e.injective.eq_iff, hreg])
    rw [← Nat.card_congr he]
    obtain ⟨q, s⟩ := z
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    change Nat.card {w : LeftQuotient H × H //
      R.IsRegular (w.2 : G) ∧ ψ w = ψ (Quotient.mk _ x, s)} = m
    rw [show ψ (Quotient.mk _ x, s) = _ from R.abelianCartanOrbit_mk hC hh.1 x s]
    exact R.natCard_abelianCartanOrbit_regular_fibre hC hh.1 x s
      ((hreg (Quotient.mk _ x, s)).mpr hz')
  have hmap := k.map_conjOrbitMap_eq_smul μ' μH' ν' hKc hc'
    (Module.finBasis ℝ R.zeroGroupLieAlgebra) (fun X => hWp _ (hpW X)) hpW hWp hA hm hfiber
  let ρ' : K → ℝ≥0∞ := fun s => ENNReal.ofReal |k.weylDenominator W s|
  let ρ := R.cartanWeylDensity h
  have hρ' : Measurable ρ' := ENNReal.measurable_ofReal.comp (k.continuous_weylDenominator hA).abs.measurable
  have heH : Measurable eH := eH.continuous.measurable
  have hweight : (μH.withDensity ρ).map eH = μH'.withDensity ρ' := by
    ext s hs
    rw [Measure.map_apply heH hs, withDensity_apply _ (heH hs), withDensity_apply _ hs,
      setLIntegral_map hs hρ' heH]
    congr 1
    funext x
    change _ = ENNReal.ofReal |k.weylDenominator W (eH x)|
    rw [hD]
    rfl
  have hprod : (ν.prod (μH.withDensity ρ)).map eP = ν'.prod (μH'.withDensity ρ') := by
    rw [← hweight]
    exact (Measure.map_prod_map ν (μH.withDensity ρ) eQ.continuous.measurable heH).symm
  have himg : Φ '' {w | k.weylDenominator W w.2 ≠ 0} = e '' R.cartanRegularConjugates h := by
    rw [← R.image_abelianCartanOrbit_regular hC hh.1]
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨z, rfl⟩ := eP.surjective w
      exact ⟨ψ z, ⟨z, (hreg z).mpr hw, rfl⟩, hCom z⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨eP z, (hreg z).mp hz, (hCom z).symm⟩
  let em := e.toHomeomorph.toMeasurableEquiv
  have hres : μ'.restrict (e '' R.cartanRegularConjugates h) =
      (μ.restrict (R.cartanRegularConjugates h)).map em := by
    have he := em.restrict_map μ (em '' R.cartanRegularConjugates h)
    rw [Set.preimage_image_eq _ em.injective] at he
    exact he
  change Measure.map ψ (ν.prod (μH.withDensity ρ)) = (m : ℝ≥0∞) • μ.restrict _
  apply em.measurableEmbedding.map_injective
  rw [Measure.map_map em.measurable (R.continuous_abelianCartanOrbit hC hh.1).measurable,
    show em ∘ ψ = Φ ∘ eP from funext hCom,
    ← Measure.map_map (continuous_conjOrbitMap K hA.mul_comm).measurable eP.continuous.measurable,
    hprod, hmap, himg, Measure.map_smul, hres]
  exact em.measurable.aemeasurable

include hC in
set_option maxHeartbeats 600000 in
/-- Weyl integration over the regular conjugates of an abelian Cartan subgroup. -/
theorem setIntegral_of_abelianCartan
    (hI : R.IsInnerType) (hh : R.IsThetaStableCartan h)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure (R.cartanSubgroup h)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (R.cartanSubgroup h)))
    (hc : IsCompatible (R.cartanSubgroup h) μ μH ν) (f : R.zeroGroup → ℂ) (hf : Integrable f μ) :
    (∫ x in R.cartanRegularConjugates h, f x ∂μ) =
      (Nat.card (R.cartanWeylGroup h) : ℂ)⁻¹ *
        ∫ s : R.cartanSubgroup h,
          ((|R.weylDiscriminant (s : G)| : ℝ) : ℂ) *
            cartanOrbitalIntegral h ν (s : R.zeroGroup) f ∂μH := by
  let H := R.cartanSubgroup h
  let ψ := R.abelianCartanOrbit hC hh.1
  let orbit (s : H) := centralizingOrbitFunction H (s : R.zeroGroup) f
  let D (s : H) := |R.weylDiscriminant (s : G)|
  let ρ := R.cartanWeylDensity h
  let η := μH.withDensity ρ
  let m := Nat.card (R.cartanWeylGroup h)
  have : LocallyCompactSpace R.zeroGroup := R.isClosedEmbedding_zeroGroupToUnits.locallyCompactSpace
  have : SecondCountableTopology R.zeroGroup := by
    have := secondCountableTopology_subgroup R.zeroGroupToUnits.range
    exact R.zeroGroupUnitsEquiv.toHomeomorph.secondCountableTopology
  have : LocallyCompactSpace H := (R.isClosed_cartanSubgroup h).locallyCompactSpace
  have : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set R.zeroGroup)
  have : LocallyCompactSpace (LeftQuotient H) := leftQuotient_locallyCompactSpace H
  have : SecondCountableTopology (LeftQuotient H) :=
    (leftQuotient_isOpenQuotientMap H).secondCountableTopology
  have : ν.Regular := hc.regular
  have : SFinite ν := inferInstance
  have : SFinite η := inferInstanceAs (SFinite (μH.withDensity ρ))
  have hψ : Measurable ψ := (R.continuous_abelianCartanOrbit hC hh.1).measurable
  have hD : Continuous D := by
    have hden := R.isExpLieAlgebra_zeroGroupUnits.continuous_weylDenominator
      (R.abelian_cartanRange hC hh.1)
    have hcont := hden.abs.comp (R.cartanRangeEquiv h).continuous
    change Continuous (fun s : H => |R.isExpLieAlgebra_zeroGroupUnits.weylDenominator
      (R.cartanLieSubmoduleInZeroGroup h) (R.cartanRangeEquiv h s)|) at hcont
    simpa only [D, R.denominator_abelian_cartanRange hC hI hh.1] using hcont
  have hρ : Measurable ρ := ENNReal.measurable_ofReal.comp hD.measurable
  have hρfin : ∀ᵐ s ∂μH, ρ s < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hρreal (s : H) : (ρ s).toReal = D s := ENNReal.toReal_ofReal (abs_nonneg _)
  have hmap : (ν.prod η).map ψ = (m : ℝ≥0∞) • μ.restrict (R.cartanRegularConjugates h) :=
    R.map_abelianCartanOrbit_eq_smul hC hI hh μ μH ν hc
  have hmapInt : Integrable f ((ν.prod η).map ψ) := by
    rw [hmap]
    exact hf.integrableOn.smul_measure (by simp)
  have hprod := (integrable_map_measure hmapInt.aestronglyMeasurable hψ.aemeasurable).mp hmapInt
  have horbit (q : LeftQuotient H) (s : H) : orbit s q = (f ∘ ψ) (q, s) := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    have hcentral : H ≤ Subgroup.centralizer {(s : R.zeroGroup)} :=
      fun _ hx => Subgroup.mem_centralizer_singleton_iff.mpr
        (hC hx s.property).eq
    exact (centralizingOrbitFunction_mk hcentral f x).trans
      (congrArg f (R.abelianCartanOrbit_mk hC hh.1 x s)).symm
  have heq : (∫ s : H, (D s : ℂ) * cartanOrbitalIntegral h ν (s : R.zeroGroup) f ∂μH) =
      (m : ℂ) * ∫ x in R.cartanRegularConjugates h, f x ∂μ := by
    calc
      _ = ∫ s, (∫ q, orbit s q ∂ν) ∂η := by
        simpa only [hρreal, Complex.real_smul, orbit, cartanOrbitalIntegral] using
          (integral_withDensity_eq_integral_toReal_smul hρ hρfin (fun s => ∫ q, orbit s q ∂ν)).symm
      _ = ∫ z, (f ∘ ψ) z ∂ν.prod η := by
        rw [integral_prod_symm _ hprod]
        simp only [← horbit]
      _ = _ := by
        change (∫ z, f (ψ z) ∂ν.prod η) = _
        rw [← integral_map hψ.aemeasurable hmapInt.aestronglyMeasurable, hmap, integral_smul_measure]
        simp only [ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_natCast]
  have : Finite (R.cartanWeylGroup h) := R.finite_cartanWeylGroup_of_thetaStable
    hI hh
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
  change _ = (m : ℂ)⁻¹ * _
  rw [heq, ← mul_assoc, inv_mul_cancel₀ hm, one_mul]

section Character
variable {π : HilbertRepresentation.{v, w} G}
  {χ : R.splitComponent →* ℂˣ} {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
  {Θ : R.zeroGroup → ℂ}
  {μH : Measure (R.cartanSubgroup h)} [μH.IsHaarMeasure] [IsMulRightInvariant μH]
  {ν : Measure (LeftQuotient (R.cartanSubgroup h))}

include hC in
/-- On regular conjugates the character factors out of the orbital integral. -/
theorem setIntegral_mul_regularCharacter_of_abelianCartan
    (hI : R.IsInnerType) (hh : R.IsThetaStableCartan h)
    (hχ : Continuous χ) (hΘ : IsRegularCharacterFunction (R := R) π χ μ Θ)
    (hComp : IsCompatible (R.cartanSubgroup h) μ μH ν) {f : R.zeroGroup → ℂ}
    (hInt : Integrable (fun g => f g * Θ g) μ) :
    (∫ g in R.cartanRegularConjugates h, f g * Θ g ∂μ) =
      (Nat.card (R.cartanWeylGroup h) : ℂ)⁻¹ *
        ∫ t : R.cartanSubgroup h,
          ((|R.weylDiscriminant (t : G)| : ℝ) : ℂ) * cartanOrbitalIntegral h ν (t : R.zeroGroup) f *
            Θ t ∂μH := by
  rw [R.setIntegral_of_abelianCartan hC hI hh μ μH ν hComp (fun g => f g * Θ g) hInt]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : R.IsRegular (t : G)
  · have hc : R.cartanSubgroup h ≤ Subgroup.centralizer {(t : R.zeroGroup)} :=
      fun _ hy => Subgroup.mem_centralizer_singleton_iff.mpr (hC hy t.2).eq
    have he :
        centralizingOrbitFunction (R.cartanSubgroup h) (t : R.zeroGroup) (fun g => f g * Θ g) =
          fun q => centralizingOrbitFunction (R.cartanSubgroup h) (t : R.zeroGroup) f q * Θ t := by
      funext q
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      rw [centralizingOrbitFunction_mk hc, centralizingOrbitFunction_mk hc,
        regularCharacter_innerConj_eq hI hχ hΘ x ht]
    simp only [cartanOrbitalIntegral, he, integral_mul_const, mul_assoc]
  · have hD : R.weylDiscriminant (t : G) = 0 := not_not.mp ht
    simp [hD]

end Character

end Langlands.RealReductive.RealReductiveGroup
