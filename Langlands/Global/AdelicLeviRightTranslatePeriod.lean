import Langlands.Global.AdelicRelativeTruncationGammaTermUnfolding
import Langlands.Global.AdelicGroupPolish
import Langlands.Global.AdelicRightTranslateGammaDomination
import Langlands.Global.ArthurTruncationL2Quotient
import Langlands.Global.ArthurTruncationRightTranslate

/-! # The right-translate expansion of a Levi period

The right translate on the slice `m ↦ m k` is expressed by the ambient
translate by `k⁻¹ s k`. After moving the variable on the Levi quotient,
the right-translate truncation identity unfolds into a sum over the
lower parabolic quotients. The cutoff on each quotient uses the
original and translated Levi heights.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Finset
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open AdelicGroupPoints ArthurParabolicSpaces

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G
local notation "Rat" => rationalSubgroup F G
local notation "Std[" R "]" => Standard.parabolicHom i ν (R : Set Roots)
local notation "Pᵣ[" R "]" => parabolicRationalSubgroup F Std[R]
local notation "H₀" => height hi hK hρ
local notation "Λ[" R "," t "]" => relativeTruncation hG hi D hK hρ R t
local notation "Γs[" R "," P "]" => rightTranslateGammaPrime hG hi D hK hρ R P

omit [LocallyOfFiniteType G.X.hom] in
/-- The two heights in the cutoff can be taken on the Levi before adjoining
the compact factor on the right. -/
theorem rightTranslateGammaPrime_mul_compact_conj (R P : Finset Roots)
    (T₁ T₂ : V T) (y s : Points) (k : K) :
    Γs[R,P] T₁ T₂ (y * k.val) (k.val⁻¹ * s * k.val) = Γs[R,P] T₁ T₂ y s := by
  have h (x : Points) : H₀ (x * k.val) = H₀ x := by
    rw [height, hK.height_mul_right x k.property, ← height]
  have he : (y * k.val) * (k.val⁻¹ * s * k.val) = (y * s) * k.val := by group
  simp only [rightTranslateGammaPrime, he, h]

omit [LocallyOfFiniteType G.X.hom] in
include hν in
/-- Both heights in the translated cutoff are invariant under the lower unipotent radical. -/
theorem rightTranslateGammaPrime_radical_mul {R P : Finset Roots}
    (hR : (R : Set Roots) ⊆ Δ) (T₁ T₂ : V T)
    (n : AdelicSubgroupPoints.adelicPoints F G
      (SubgroupFunctor.range (Standard.unipotentHom i ν (R : Set Roots)))) (y s : Points) :
    Γs[R,P] T₁ T₂ (n.val * y) s = Γs[R,P] T₁ T₂ y s := by
  simp only [rightTranslateGammaPrime, mul_assoc,
    Idempotence.height_radical_mul hG hi hν hK hρ hR n]

omit [NumberField F] in
private theorem measurable_ite_positive {Z : Type*} [MeasurableSpace Z]
    {A : Set Roots} (hA : A.Countable) (f : Roots → Z → ℝ)
    (hf : ∀ a ∈ A, Measurable (f a)) :
    Measurable (fun z => if ∀ a ∈ A, 0 < f a z then (1 : ℤ) else 0) := by
  apply Measurable.ite _ measurable_const measurable_const
  have he : {z | ∀ a ∈ A, 0 < f a z} = ⋂ a ∈ A, {z | 0 < f a z} := by
    ext z
    simp
  rw [he]
  exact MeasurableSet.biInter hA fun a ha => measurableSet_lt measurable_const (hf a ha)

/-- Joint measurability in the point and the translating element. -/
theorem measurable_rightTranslateGammaPrime {R P : Finset Roots}
    (hP : P ⊆ simpleFinset ν hG hi) (T₁ T₂ : V T) :
    Measurable fun z : Points × Points => Γs[R,P] T₁ T₂ z.1 z.2 := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  simp_rw [rightTranslateGammaPrime_eq_sum]
  refine Finset.measurable_fun_sum _ fun S hS => ?_
  obtain ⟨hSP, hRS⟩ := Finset.mem_filter.mp hS
  have hP' : (P : Set Roots) ⊆ Δ := fun _ h => (mem_simpleFinset hG hi).mp (hP h)
  have hS' : (S : Set Roots) ⊆ Δ := fun _ h => hP' (Finset.mem_powerset.mp hSP h)
  have hτ : Measurable fun z : Points × Points =>
      ArthurRelative.tau hG hi ν D (R : Set Roots) (S : Set Roots) (H₀ z.1 - T₁) := by
    simp_rw [ArthurRelative.tau_eq hG hi D _ hS']
    apply measurable_ite_positive (A := (S : Set Roots) \ R)
      ((S.finite_toSet.sdiff).countable)
    intro a _
    let l := (eval T a).comp (ArthurRelative.levelProjection hG hi ν D (R : Set Roots))
    change Measurable fun z : Points × Points => l (H₀ z.1 - T₁)
    simp only [map_sub]
    exact ((continuous_linear_height hi hK hρ l).measurable.comp measurable_fst).sub
      measurable_const
  have hhat : Measurable fun z : Points × Points =>
      ArthurRelative.tauHat hG hi ν D (S : Set Roots) (P : Set Roots) (H₀ (z.1 * z.2) - T₂) := by
    simp_rw [ArthurRelative.tauHat_eq hG hi D _ hP']
    apply measurable_ite_positive (A := (P : Set Roots) \ S)
      ((P.finite_toSet.sdiff).countable)
    intro a _
    let l := ArthurRelative.weight hG hi ν D (P : Set Roots) a
    change Measurable fun z : Points × Points => l (H₀ (z.1 * z.2) - T₂)
    simp only [map_sub]
    exact ((continuous_linear_height hi hK hρ l).measurable.comp
      (measurable_fst.mul measurable_snd)).sub measurable_const
  exact (measurable_const.mul hτ).mul hhat

set_option maxHeartbeats 650000 in
private theorem measurable_rightTranslateGammaPrime_complex {R P : Finset Roots}
    (hP : P ⊆ simpleFinset ν hG hi) (T₁ T₂ : V T) (s : Points) :
    Measurable fun x => (Γs[R,P] T₁ T₂ x s : ℂ) := by
  have hpair : Measurable (fun x : Points => (x, s)) := measurable_id.prodMk measurable_const
  let g : Points × Points → ℤ := fun z => Γs[R,P] T₁ T₂ z.1 z.2
  have hΓ : Measurable g := measurable_rightTranslateGammaPrime hG hi D hK hρ (R := R) hP T₁ T₂
  let c : ℤ → ℂ := fun z => z
  have hcast : Measurable c := measurable_of_countable _
  change Measurable (c ∘ (g ∘ fun x : Points => (x, s)))
  exact hcast.comp (hΓ.comp hpair)

section Period

variable [IsAffine G.X.left]

set_option quotPrecheck false

local notation "Fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "Q[" P "]" => (Fam).finsetIndex P
local notation "M[" P "]" => (Fam).M Q[P]
local notation "incl[" P "]" => map F (M[P]) G ((Fam).l Q[P] ≫ (Fam).p Q[P])
local notation "A₁[" P "]" => normOneSubgroup F (M[P])
local notation "UQ[" P "]" => NormOneRationalQuotient F (M[P])
local notation "μQ[" P "]" => normOneRationalQuotientHaarMeasure F (M[P])

omit [NumberField F] [Mono i.hom.hom.left] in
include hν in
private theorem translatePeriod_finsetIndex_le {P R : Finset Roots} (hRP : R ⊆ P) :
    Q[R] ≤ Q[P] :=
  Set.inter_subset_inter_left _ (Finset.coe_subset.mpr hRP)

local notation "L[" P "," R "]" =>
  (Fam).intrinsicStandardIndex Q[P] Q[(R).val]
    (translatePeriod_finsetIndex_le hG hi hν (Finset.mem_powerset.mp (R).property))
local notation "Γ[" P "," R "]" =>
  parabolicRationalNormOneSubgroup (((Fam).intrinsicStandardFamily Q[P]).p L[P,R])
local notation "μR[" P "," R "]" =>
  LeftCosetSpace.discreteQuotientMeasure Γ[P,R] (isDiscrete_parabolicRationalNormOneSubgroup _)
    (Measure.haar : Measure (A₁[P]))

include hν in
/-- In the intrinsic parabolic coordinates of the upper Levi, the displacement
can be computed on the compact factor alone. -/
theorem rightTranslateGammaPrime_intrinsicParabolic_mul {P : Finset Roots} (R : P.powerset)
    (hP : P ⊆ simpleFinset ν hG hi) (T₁ T₂ : V T)
    (q : AdelicGroupPoints F (((Fam).intrinsicStandardFamily Q[P]).P L[P,R]))
    (k s : AdelicGroupPoints F (M[P])) :
    let p := map F _ (M[P]) (((Fam).intrinsicStandardFamily Q[P]).p L[P,R]) q
    Γs[R.val,P] T₁ T₂ (incl[P] (p * k)) (incl[P] s) =
      ArthurRelative.gammaPrime hG hi ν D R.val P (H₀ (incl[P] (p * k)) - T₁)
        (T₂ - T₁ - (H₀ (incl[P] (k * s)) - H₀ (incl[P] k))) := by
  intro p
  have hRP : R.val ⊆ P := Finset.mem_powerset.mp R.property
  have hRoots : (Q[R.val].val : Set Roots) = (R.val : Set Roots) := by
    change (R.val : Set Roots) ∩ Δ = (R.val : Set Roots)
    exact Set.inter_eq_left.mpr fun _ hr => (mem_simpleFinset hG hi).mp (hP (hRP hr))
  have hEq : SubgroupFunctor.range ((Fam).p Q[R.val]) = SubgroupFunctor.range Std[R.val] := by
    rw [((Fam).isCompatible Q[R.val]).parabolic_eq, hRoots,
      (Standard.isRepresentedBy_parabolicHom i ν _).2]
    rfl
  let j := ((Fam).intrinsicStandardFamily Q[P]).p L[P,R]
  let l := (Fam).l Q[P] ≫ (Fam).p Q[P]
  have hRange : SubgroupFunctor.range (j ≫ l) ≤ SubgroupFunctor.range Std[R.val] := by
    rw [← hEq]
    intro X x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    have hy : y ≫ j.hom.hom ∈ (SubgroupFunctor.range j).carrier X :=
      SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩
    rw [(Fam).range_intrinsicParabolic_eq_comap (translatePeriod_finsetIndex_le hG hi hν hRP),
      SubgroupFunctor.mem_comap] at hy
    rwa [Grp.comp_hom_hom, ← Category.assoc]
  have hpRep : (SubgroupFunctor.range Std[R.val]).IsRepresentedBy Std[R.val] :=
    ⟨Over.mono_of_mono_left _, rfl⟩
  let a := hpRep.factorHom (j ≫ l) hRange
  have ha : map F _ G Std[R.val] (map F _ _ a q) = incl[P] p := by
    rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom (p := l) j q]
    exact congrArg (fun f => map F _ G f q) (hpRep.factorHom_comp (j ≫ l) hRange)
  simp only [map_mul]
  rw [← ha]
  exact rightTranslateGammaPrime_map_mul hG hi hν D hK hρ hRP hP T₁ T₂
    (map F _ _ a q) (incl[P] k) (incl[P] s)

/-- On a Levi slice, unfolding the translated linear truncation period gives the
sum of integrals with the two-height cutoff. Integrability of the kernel at
fixed displacements for each lower parabolic implies the integrability
required after translation. -/
def LeviRightTranslatePeriodStatement : Prop :=
  ∀ (P : Finset Roots), P ⊆ simpleFinset ν hG hi →
  ∀ (T₁ T₂ : V T) (φ ψ : Points → ℂ),
    IsLocallyBoundedInvariant (parabolicRationalImage Std[P]) φ →
    Measurable ψ → (∀ r ∈ rationalImage F Std[P], ∀ x, ψ (r * x) = ψ x) →
  ∀ (k : K) (s : A₁[P]),
  let t := k.val⁻¹ * incl[P] s.val * k.val
  let Fp (R : P.powerset) (m : A₁[P]) :=
    Λ[R.val,T₁] φ (incl[P] m.val * k.val) *
      (Γs[R.val,P] T₁ T₂ (incl[P] m.val) (incl[P] s.val) : ℂ) *
      (starRingEnd ℂ) (ψ (incl[P] m.val * k.val))
  (∀ (R : P.powerset) (X : V T), Integrable (fun q : LeftCosetSpace Γ[P,R] =>
    Λ[R.val,T₁] φ (incl[P] q.out.val * k.val) *
      (ArthurRelative.gammaPrime hG hi ν D R.val P (H₀ (incl[P] q.out.val * k.val) - T₁) X : ℂ) *
      (starRingEnd ℂ) (ψ (incl[P] q.out.val * k.val))) μR[P,R]) →
    (∫ q : UQ[P],
      Λ[P,T₂] (fun g => φ (g * t⁻¹)) (incl[P] q.out.val * k.val) *
        (starRingEnd ℂ) (ψ (incl[P] q.out.val * k.val * t⁻¹)) ∂μQ[P]) =
      ∑ R : P.powerset, ∫ q : LeftCosetSpace Γ[P,R], Fp R q.out ∂μR[P,R]

set_option maxHeartbeats 5000000 in
include hν in
theorem leviRightTranslatePeriod :
    LeviRightTranslatePeriodStatement hG hi hν D hK hρ := by
  intro P hP T₁ T₂ φ ψ hφ hψm hψinv k s t Fp hint
  have hP' : (P : Set Roots) ⊆ Δ := fun _ h => (mem_simpleFinset hG hi).mp (hP h)
  have hφinv (r : Rat) (hr : r ∈ Pᵣ[P]) (x : Points) : φ (r.val * x) = φ x :=
    hφ.2.2 _ ⟨r, hr, rfl⟩ x
  let B (m : A₁[P]) :=
    Λ[P,T₂] (fun g => φ (g * t⁻¹)) (incl[P] m.val * k.val) *
      (starRingEnd ℂ) (ψ (incl[P] m.val * k.val * t⁻¹))
  have hB (r : A₁[P]) (hr : r ∈ rationalNormOneSubgroup F (M[P])) (m : A₁[P]) :
      B (r * m) = B m := by
    have hrP : incl[P] r.val ∈ rationalImage F Std[P] := by
      obtain ⟨v, rfl⟩ := hr
      rw [← rationalImage_familyParabolic hG hi hν hP]
      exact (Fam).map_levi_mem_rationalImage Q[P] v
    let a : Rat := ⟨incl[P] r.val, rationalImage_le_rationalSubgroup _ hrP⟩
    have ha : a ∈ Pᵣ[P] := (mem_parabolicRationalSubgroup_iff a).mpr hrP
    have hsub (b : Rat) (hb : b ∈ Pᵣ[P]) (x : Points) :
        (fun g => φ (g * t⁻¹)) (b.val * x) = φ (x * t⁻¹) := by
      simp only [mul_assoc, hφinv b hb]
    have hTr := relativeTruncation_rationalParabolic_mul hG hi hν D hK hρ T₂ hP'
      (φ := fun g => φ (g * t⁻¹)) hsub ⟨a, ha⟩ (incl[P] m.val * k.val)
    simpa only [B, a, Subgroup.coe_mul, map_mul, mul_assoc, hψinv _ hrP] using
      congrArg₂ (· * ·) hTr
        (congrArg (starRingEnd ℂ) (hψinv _ hrP ((incl[P] m.val * k.val) * t⁻¹)))
  have := normOneHaarRightInvariant F (M[P]) (((Fam).isCompatible Q[P]).levi.isConnectedReductive).smooth
    (((Fam).isCompatible Q[P]).levi.isConnectedReductive).connectedSpace
  let e := LeftCosetSpace.rightTranslateHomeomorph (rationalNormOneSubgroup F (M[P])) s
  have hmp : MeasurePreserving e μQ[P] μQ[P] :=
    measurePreserving_rightTranslate_normOneRationalQuotientHaarMeasure F (M[P]) s
  have hm (q : UQ[P]) : B (e q).out = B (q.out * s) := by
    change B (LeftCosetSpace.rightTranslate _ s q).out = _
    conv_lhs => rw [← LeftCosetSpace.mk_out _ q]
    rw [LeftCosetSpace.rightTranslate_mk, LeftCosetSpace.out_mk_of_invariant _ _ hB]
  have hchange : (∫ q : UQ[P], B q.out ∂μQ[P]) = ∫ q : UQ[P], B (q.out * s) ∂μQ[P] := by
    simp_rw [← hm]
    exact (hmp.integral_comp e.measurableEmbedding (fun q : UQ[P] => B q.out)).symm
  let Fr (R : P.powerset) (x : Points) :=
    Λ[R.val,T₁] φ x * (Γs[R.val,P] T₁ T₂ x t : ℂ)
  have hFp (R : P.powerset) (m : A₁[P]) :
      Fr R (incl[P] m.val * k.val) * (starRingEnd ℂ) (ψ (incl[P] m.val * k.val)) = Fp R m := by
    dsimp only [Fr, Fp, t]
    rw [rightTranslateGammaPrime_mul_compact_conj]
  have hmultiply (m : A₁[P]) : incl[P] (m * s).val * k.val = (incl[P] m.val * k.val) * t := by
    simp only [t, Subgroup.coe_mul, map_mul]
    group
  let C (R : P.powerset) (m : A₁[P]) :=
    (∑' δ : RelativeCosets (F := F) (i := i) (ν := ν) (R.val : Set Roots) (P : Set Roots),
      Fr R (((((Quotient.out δ : Pᵣ[P]) : Rat) : Points)) * (incl[P] m.val * k.val))) *
      (starRingEnd ℂ) (ψ (incl[P] m.val * k.val))
  have hsum (m : A₁[P]) : B (m * s) = ∑ R : P.powerset, C R m := by
    change Λ[P,T₂] (fun g => φ (g * t⁻¹)) (incl[P] (m * s).val * k.val) *
      (starRingEnd ℂ) (ψ (incl[P] (m * s).val * k.val * t⁻¹)) = _
    rw [hmultiply, mul_inv_cancel_right]
    have h := (relativeTruncationRightTranslate hG hi hν D hK hρ
      P hP φ hφ T₁ T₂ (incl[P] m.val * k.val) t).2
    rw [h, Finset.sum_mul, ← Finset.sum_coe_sort]
  have hrow (R : P.powerset) :
      Integrable (fun q : UQ[P] => C R q.out) μQ[P] ∧
      ∫ q : UQ[P], C R q.out ∂μQ[P] = ∫ q : LeftCosetSpace Γ[P,R], Fp R q.out ∂μR[P,R] := by
    have hRP : R.val ⊆ P := Finset.mem_powerset.mp R.property
    have hR : R.val ⊆ simpleFinset ν hG hi := hRP.trans hP
    have hRs : (R.val : Set Roots) ⊆ Δ := fun _ ha => hP' (hRP ha)
    have htrm : Measurable (Λ[R.val,T₁] φ) := by
      refine measurable_relativeTruncation hG hi hν D hK hρ hR T₁ hφ.1 ?_
      intro S hSR r hr x
      have hpar : r ∈ rationalImage F Std[S] := by
        apply rationalImage_le_of_range_le _ _ _ hr
        rw [(Standard.isRepresentedBy_unipotentHom i ν _).2,
          (Standard.isRepresentedBy_parabolicHom i ν _).2]
        exact standardUnipotent_le_standardParabolic i ν _
      let a : Rat := ⟨r, rationalImage_le_rationalSubgroup _ hpar⟩
      exact hφinv a (parabolicRationalSubgroup_mono hG hi hν
        (Finset.coe_subset.mpr (hSR.trans hRP)) hP' ((mem_parabolicRationalSubgroup_iff a).mpr hpar)) x
    have hgm := measurable_rightTranslateGammaPrime_complex hG hi D hK hρ (R := R.val)
      hP T₁ T₂ t
    have hFrR (r : Points) (hr : r ∈ rationalImage F Std[R.val]) (x : Points) :
        Fr R (r * x) = Fr R x := by
      let a : Rat := ⟨r, rationalImage_le_rationalSubgroup _ hr⟩
      have ha : a ∈ Pᵣ[R.val] := (mem_parabolicRationalSubgroup_iff a).mpr hr
      have hφR (b : Rat) (hb : b ∈ Pᵣ[R.val]) (y : Points) : φ (b.val * y) = φ y :=
        hφinv b (parabolicRationalSubgroup_mono hG hi hν (Finset.coe_subset.mpr hRP) hP' hb) y
      have he := relativeTruncation_rationalParabolic_mul hG hi hν D hK hρ T₁ hRs hφR ⟨a, ha⟩ x
      have hg := rightTranslateGammaPrime_rationalParabolic_mul hG hi hν D hK hρ hP T₁ T₂ a ha x t
      exact congrArg₂ (· * ·) he (congrArg (fun z : ℤ => (z : ℂ)) hg)
    have hFrMeas : Measurable (Fr R) := htrm.mul hgm
    let slice (m : A₁[P]) := incl[P] m.val * k.val
    let row (m : A₁[P]) := Fr R (slice m) * (starRingEnd ℂ) (ψ (slice m))
    have hsm : Measurable slice :=
      ((incl[P]).continuous.comp continuous_subtype_val).measurable.mul_const k.val
    have hrm : Measurable row :=
      (hFrMeas.comp hsm).mul (Complex.continuous_conj.measurable.comp (hψm.comp hsm))
    have hri (a : A₁[P]) (ha : a ∈ Γ[P,R]) (m : A₁[P]) : row (a * m) = row m := by
      have haR : incl[P] a.val ∈ rationalImage F Std[R.val] := by
        rw [← rationalImage_familyParabolic hG hi hν hR]
        exact (Fam).map_mem_rationalImage_of_mem_parabolicRationalNormOne
          (translatePeriod_finsetIndex_le hG hi hν hRP) ha
      let aRat : Rat := ⟨_, rationalImage_le_rationalSubgroup _ haR⟩
      have haP : incl[P] a.val ∈ rationalImage F Std[P] :=
        (mem_parabolicRationalSubgroup_iff aRat).mp
          (parabolicRationalSubgroup_mono hG hi hν (Finset.coe_subset.mpr hRP) hP'
            ((mem_parabolicRationalSubgroup_iff aRat).mpr haR))
      simp only [row, slice, Subgroup.coe_mul, map_mul, mul_assoc, hFrR _ haR, hψinv _ haP]
    have hmeas : Measurable (fun q : LeftCosetSpace Γ[P,R] => row q.out) :=
      LeftCosetSpace.measurable_out_of_invariant_complex Γ[P,R] hrm hri
    let y (q : LeftCosetSpace Γ[P,R]) := slice q.out
    let f (q : LeftCosetSpace Γ[P,R]) := Λ[R.val,T₁] φ (y q) * (starRingEnd ℂ) (ψ (y q))
    have hmeas' : AEStronglyMeasurable
        (fun q => f q * (Γs[R.val,P] T₁ T₂ (y q) t : ℂ)) μR[P,R] :=
      hmeas.aestronglyMeasurable.congr (ae_of_all _ fun _ => mul_right_comm _ _ _)
    have hfixed (X : V T) : Integrable (fun q => f q *
        (ArthurRelative.gammaPrime hG hi ν D R.val P (H₀ (y q) - T₁) X : ℂ)) μR[P,R] :=
      (hint R X).congr (ae_of_all _ fun _ => mul_right_comm _ _ _)
    have hInt' := integrable_mul_rightTranslateGammaPrime_of_fixed hG hi hν D hK hρ
      μR[P,R] hRP hP' T₁ T₂ {t} isCompact_singleton y (fun _ => t)
      (fun _ => Set.mem_singleton t) f hmeas' hfixed
    have hInt : Integrable (fun q : LeftCosetSpace Γ[P,R] => row q.out) μR[P,R] :=
      hInt'.congr (ae_of_all _ fun _ => mul_right_comm _ _ _)
    have h := integral_relativeCosets_unfold hG hi hν hP hRP
      (translatePeriod_finsetIndex_le hG hi hν hRP) (Measure.haar : Measure (A₁[P]))
      (Fp := Fr R) hFrMeas hψm hFrR hψinv k.val hInt
    refine ⟨h.1, h.2.trans ?_⟩
    exact integral_congr_ae (ae_of_all _ fun q => hFp R q.out)
  change (∫ q : UQ[P], B q.out ∂μQ[P]) = _
  rw [hchange]
  simp_rw [hsum]
  rw [integral_finsetSum _ fun R _ => (hrow R).1]
  exact Finset.sum_congr rfl fun R _ => (hrow R).2

end Period

end Langlands.Global.ArthurTruncation
