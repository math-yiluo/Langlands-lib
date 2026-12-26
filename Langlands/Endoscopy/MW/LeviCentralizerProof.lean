import Langlands.Endoscopy.MW.LeviCentralizer
import Langlands.Endoscopy.MW.WeylParametersProof
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower
import Langlands.Endoscopy.SimultaneousTransfer.LeviCentralizer
import Langlands.Endoscopy.Weighted.FixedLeviCentralizerProof
import Langlands.GroupScheme.SubgroupFunctor.NormalizerBaseChange

/-! # The orbit sum and the full twisted centralizer of the fixed split center -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer SubgroupFunctor

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
local notation "𝕊" => Spec (CommRingCat.of F)
local notation "bF" => toAlgebraicClosure F
local notation "BC" => GroupScheme.baseChange bF

set_option backward.isDefEq.respectTransparency false

private theorem conjugation_ratio {K : Type*} [Group K] (s b y t : K)
    (hb : b * y * b⁻¹ = t) : s * y * s⁻¹ = t ↔ Commute (s * b⁻¹) t := by
  change _ ↔ s * b⁻¹ * t = t * (s * b⁻¹)
  rw [← mul_inv_eq_iff_eq_mul, ← hb, mul_inv_rev, inv_inv]
  simp only [mul_assoc, inv_mul_cancel_left]

theorem twistedCentralizer_iff {T : CommGroupScheme 𝕊} {i : T.toGrp ⟶ G}
    {z : rationalPoints G} (hi : i ≫ (adjointAt θ z).hom = i)
    {U : Over 𝕊} (p : U ⟶ G.X) :
    p ∈ twistedCentralizer θ i U ↔
      p * (G.constantPoint z U)⁻¹ ∈ (torusCentralizer i).carrier U := by
  rw [mem_torusCentralizer]
  apply forall_congr'
  intro V
  apply forall_congr'
  intro a
  apply forall_congr'
  intro x
  rw [MonObj.comp_mul, GrpObj.comp_inv, constantPoint_naturality]
  apply conjugation_ratio
  have he := congrArg (fun f : T.toGrp ⟶ G => x ≫ f.hom.hom) hi
  simp only [adjointAt, Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom] at he
  simpa only [MonObj.comp_mul, GrpObj.comp_inv, constantPoint_naturality, Category.assoc] using he

namespace LeviSpace

private theorem iterate_square {P : GroupScheme 𝕊} {i : P ⟶ G} {σ : P ≅ P}
    {z : rationalPoints G} (h : σ.hom ≫ i = i ≫ (adjointAt θ z).hom) (n : ℕ) :
    ((fun e => e ≪≫ (BC).mapIso σ)^[n] (Iso.refl _)).hom ≫ (BC).map i =
      (BC).map i ≫ (BC).map (adjointPower θ z n).hom := by
  induction n with
  | zero => simp [adjointPower]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Iso.trans_hom, Category.assoc, Functor.mapIso_hom,
      ← Functor.map_comp, h, Functor.map_comp, ← Category.assoc, ih,
      show adjointPower θ z (n+1) = adjointPower θ z n ≪≫ adjointAt θ z from
        Function.iterate_succ_apply' _ _ _, Iso.trans_hom, Functor.map_comp, Category.assoc]

private theorem iterated_normalizer {P : GroupScheme 𝕊} {i : P ⟶ G} {σ : P ≅ P}
    {z : rationalPoints G} (h : σ.hom ≫ i = i ≫ (adjointAt θ z).hom) {n : ℕ}
    {t : rationalPoints ((BC).obj G)}
    (ht : (BC).mapIso (adjointPower θ z n) = ((BC).obj G).innerIso t) :
    t ∈ ((range i).normalizer.baseChange bF).carrier (Over.mk (𝟙 _)) := by
  rw [normalizer_baseChange, ← range_baseChangeHom]
  apply mem_normalizer_range_of_innerIso ((fun e => e ≪≫ (BC).mapIso σ)^[n] (Iso.refl _))
  rw [← ht, Functor.mapIso_hom]
  exact (iterate_square h n).symm

theorem outerOrder (A : LeviSpace θ) (hθ : FiniteGeometricOuterOrder θ) :
    FiniteGeometricOuterOrder A.origin.actM := by
  obtain ⟨n, hn, t, ht⟩ := adjointPower.exists_inner hθ A.origin.z
  have hm : A.origin.actM.hom ≫ A.m = A.m ≫ (adjointAt θ A.origin.z).hom := by
    rw [ParabolicPair.m, ← Category.assoc, A.origin.restrictM, Category.assoc,
      A.origin.restrictP, Category.assoc]
  have htM : t ∈ (range ((BC).map A.m)).carrier (Over.mk (𝟙 _)) := by
    rw [range_baseChangeHom, mem_baseChange, ← A.joint_iff]
    exact ⟨iterated_normalizer A.origin.restrictP ht, iterated_normalizer hm ht⟩
  obtain ⟨m, hm'⟩ := mem_range.mp htM
  refine ⟨n, hn, m, Iso.ext ?_⟩
  have hrep : (range A.m).IsRepresentedBy A.m := ⟨A.mono_m, rfl⟩
  have := (hrep.baseChange bF).1
  apply Grp.hom_ext
  apply (cancel_mono ((BC).map A.m).hom.hom).mp
  rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, iterate_square hm n,
    innerIso_hom_comp, hm', ← ht, Functor.mapIso_hom]

open LeviCentralizerProof Weighted.FixedLeviCentralizerProof CommGroupScheme

private theorem invariant (A : LeviSpace θ) (hM : FiniteGeometricOuterOrder A.origin.actM) :
    ∃ ψ : (Gm 𝕊).toGrp ⟶ A.M, IsCentral ψ ∧ ψ ≫ A.origin.actM.hom = ψ ∧
      (Dynamic.parabolic (ψ ≫ A.m)).IsRepresentedBy A.i := by
  have := A.levi.isConnectedReductive.isAffineHom
  obtain ⟨χ, hχ⟩ := (parabolicDynamic F G A.reductive A.P A.i
    A.parabolic.isClosedSubgroup).mp A.parabolic
  obtain ⟨ψ, hψ, hp⟩ := A.levi.exists_centralCocharacter_of_dynamicParabolic
    A.reductive χ ⟨A.mono_i, hχ⟩
  obtain ⟨T, a, ha⟩ := (splitComponentStatement F A.M A.levi.isConnectedReductive).1
  let β := A.origin.actM
  let f : ℕ → ((Gm 𝕊).toGrp ⟶ A.M) := fun r => (fun u => u ≫ β.hom)^[r] ψ
  have step (r : ℕ) : f (r+1) = f r ≫ β.hom := Function.iterate_succ_apply' _ _ _
  have hc (r : ℕ) : IsCentral (f r) := by
    induction r with
    | zero => exact hψ
    | succ r ih => rw [step]; exact ih.comp_iso β
  have hl (r : ℕ) : ∃ ν : cocharacterLattice T, groupHom ν ≫ a = f r := by
    obtain ⟨v, hv⟩ := ha.exists_factor isSplitTorus_gm (hc r)
    exact ⟨Additive.ofMul v, hv⟩
  choose ν hν using hl
  obtain ⟨k, hk, hper⟩ := periodic β hM ψ hψ
  have hend : ν k = ν 0 := by
    have := ha.1.1.2.mono_overHom
    have hv : groupHom (ν k) ≫ a = groupHom (ν 0) ≫ a := by rw [hν, hν]; exact hper
    apply CommGroupScheme.hom_ext_points
    intro U x
    rw [← cancel_mono a.hom.hom, Category.assoc, Category.assoc, ← Grp.comp_hom_hom,
      ← Grp.comp_hom_hom, hv]
  have hshift (r : ℕ) : groupHom (ν r) ≫ a ≫ β.hom = groupHom (ν (r+1)) ≫ a := by
    rw [← Category.assoc, hν, hν, step]
  have hsum : (∑ r ∈ Finset.range k, ν (r+1)) = ∑ r ∈ Finset.range k, ν r := by
    apply add_right_cancel (b := ν 0)
    rw [← Finset.sum_range_succ' ν, Finset.sum_range_succ, hend]
  refine ⟨groupHom (∑ r ∈ Finset.range k, ν r) ≫ a, ha.1.2.comp _, ?_, A.mono_i, ?_⟩
  · rw [Category.assoc, sum_shift a β ν hshift k, hsum]
  · have hm : β.hom ≫ A.m = A.m ≫ (adjointAt θ A.origin.z).hom := by
      rw [ParabolicPair.m, ← Category.assoc, A.origin.restrictM, Category.assoc,
        A.origin.restrictP, Category.assoc]
    have hf (r : ℕ) : range A.i = Dynamic.parabolic (f r ≫ A.m) := by
      induction r with
      | zero => exact hp.2
      | succ r ih =>
        rw [step, Category.assoc, hm, ← Category.assoc, parabolic_comp_hom, ← ih,
          comap_inv_range _ _ A.origin.restrictP.symm]
    rw [Category.assoc]
    apply sum_parabolic (a ≫ A.m) A.reductive ha.1.1.1 ν _ _ k hk
    intro r
    rw [← Category.assoc, hν, ← hf]

theorem definingCocharacter (A : LeviSpace θ) (hM : FiniteGeometricOuterOrder A.origin.actM)
    (C : A.Center) : ∃ ν : cocharacterLattice C.torus,
      (Dynamic.parabolic (groupHom ν ≫ A.inclusion C)).IsRepresentedBy A.i := by
  obtain ⟨ψ, hψ, hfix, hp⟩ := A.invariant hM
  obtain ⟨ν, hν⟩ := C.universal _ _ isSplitTorus_gm hψ hfix
  exact ⟨ν, by rw [inclusion, ← Category.assoc, hν]; exact hp⟩

end LeviSpace

theorem leviCentralizer : LeviCentralizerStatement.{u} := by
  intro F _ G θ hθ A
  have hM := A.outerOrder hθ
  refine ⟨hM, fun C => ?_⟩
  obtain ⟨ν, hν⟩ := A.definingCocharacter hM C
  have hz := A.levi.torusCentralizer_eq_of_dynamicParabolic A.reductive C.i C.central.2
    (CommGroupScheme.groupHom ν) hν
  refine ⟨⟨ν, hν, ?_⟩, hz, fun U => ?_⟩
  · rw [LeviSpace.inclusion, ← Category.assoc] at hν ⊢
    exact A.levi.centralizer_eq_of_dynamicParabolic A.reductive _ hν
  · ext p
    rw [twistedCentralizer_iff (LeviSpace.inclusion_fixed C), A.levi_iff A.origin,
      LeviSpace.inclusion, hz]

end Langlands.Endoscopy.MW
