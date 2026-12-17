import Langlands.Representation.RealReductive.HilbertSubquotient
import Langlands.Representation.RealReductive.ZeroGroupHarishChandraModule
import Langlands.Representation.RealReductive.CentralBlockSubquotient
import Langlands.Representation.RealReductive.TensorCentralPredecessor
import Langlands.Representation.RealReductive.Vogan.RealParabolicInducedTensorSubquotient

/-! # Comparing a central block of parabolic induction by its coefficients -/

noncomputable section
set_option autoImplicit false
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
namespace Langlands.RealReductive.ParabolicPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} (P : ParabolicPair R)

/-- A coefficient subquotient with two image conditions on tests at `χ`.
The image must lie in the numerator. If it lies in the denominator it is zero. -/
def IsolatedCoefficientSubquotient (W Z : ModuleRep.{v,u,w} P.realParabolicPair)
    (χ : R.envelopingCenter → ℂ) : Prop :=
  ∃ (U : ModuleRep.{v,u,w} P.realParabolicPair) (j : U.Space →ₗ[ℂ] W.Space)
    (q : U.Space →ₗ[ℂ] Z.Space), U.Intertwines W j ∧ Function.Injective j ∧
    U.Intertwines Z q ∧ Function.Surjective q ∧
    ∀ (X : ModuleRep.{v,u,w} R.harishChandraPair) (f : X.Space →ₗ[ℂ] W.Space),
      (∀ x, x ∈ generalizedEigenspace X.lieAction χ) →
      (∀ k x, f (X.groupAction (P.realParabolicPairInclusion.groupHom k) x) = W.groupAction k (f x)) →
      (∀ a x, f (X.lieAction (P.realParabolicPairInclusion.lieHom a) x) = W.lieAction a (f x)) →
      LinearMap.range f ≤ LinearMap.range j ∧
        (LinearMap.range f ≤ (LinearMap.ker q).map j → f = 0)

variable {P} {χ : R.envelopingCenter → ℂ}

private theorem supported_of_injection {X : ModuleRep.{v,u,w} R.harishChandraPair}
    {V : GKModule.{u,v,w} R} {i : X.Space →ₗ[ℂ] V.Space} (hi : X.Intertwines V.toPairModule i)
    (hinj : Function.Injective i) (h : ∀ x, i x ∈ generalizedEigenspace V.lieAction χ) :
    ∀ x, x ∈ generalizedEigenspace X.lieAction χ :=
  fun x => mem_generalizedEigenspace_of_map_mem i hinj
    (fun z y => lift_apply_map_of_intertwines _ _ _ hi.2 z y) (h x)

section Coinduction
variable {W Z : ModuleRep.{v,u,max u w} P.realParabolicPair}
  {V Y : GKModule.{u,v,max u w} R} {c : V.Space →ₗ[ℂ] W.Space} {d : Y.Space →ₗ[ℂ] Z.Space}

/-- An isolated coefficient subquotient induces the entire generalized block
when the coinduced modules are admissible and the smaller one is supported at `χ`. -/
theorem IsolatedCoefficientSubquotient.coinduced_equivalent
    (h : P.IsolatedCoefficientSubquotient W Z χ) (hI : R.IsInnerType)
    (hV : V.IsAdmissible) (hY : Y.IsAdmissible) (hχ : ∀ y, y ∈ generalizedEigenspace Y.lieAction χ)
    (hc : ModuleRep.IsRightAdjointValue P.realParabolicPairInclusion W V.toPairModule c)
    (hd : ModuleRep.IsRightAdjointValue P.realParabolicPairInclusion Z Y.toPairModule d) :
    (V.generalizedCentralBlock χ hI).IsEquivalent Y := by
  obtain ⟨U, j, q, hj, hjinj, hq, hqs, ht⟩ := h
  have ho := realParabolicCoinductionSubquotient P W Z V.toPairModule Y.toPairModule c d hc hd
    ⟨U, j, q, hj, hjinj, hq, hqs⟩
  let B := (V.generalizedCentralBlock χ hI).toPairModule
  let i : B.Space →ₗ[ℂ] V.Space := (generalizedEigenspace V.lieAction χ).subtype
  have hi : B.Intertwines V.toPairModule i := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hiinj : Function.Injective i := Subtype.val_injective
  have hB := supported_of_injection (χ := χ) hi hiinj (fun x => x.prop)
  have hle := (ht B (c.comp i) hB (fun k x => hc.2.1 k (i x))
    (fun a x => hc.2.2.1 a (i x))).1
  let e := LinearEquiv.ofInjective j hjinj
  let r := (c.comp i).codRestrict (LinearMap.range j) (fun x => hle ⟨x, rfl⟩)
  let b := e.symm.toLinearMap.comp r
  have he (x : B.Space) : j (b x) = c (i x) := congrArg Subtype.val (e.apply_symm_apply (r x))
  have hk (k x) : q (b (B.groupAction (P.realParabolicPairInclusion.groupHom k) x)) =
      Z.groupAction k (q (b x)) := by
    refine (congrArg q (hjinj ?_)).trans (hq.1 k (b x))
    exact (he _).trans ((hc.2.1 k (i x)).trans
      (((hj.1 k (b x)).trans (congrArg (W.groupAction k) (he x))).symm))
  have hl (a x) : q (b (B.lieAction (P.realParabolicPairInclusion.lieHom a) x)) =
      Z.lieAction a (q (b x)) := by
    refine (congrArg q (hjinj ?_)).trans (hq.2 a (b x))
    exact (he _).trans ((hc.2.2.1 a (i x)).trans
      (((hj.2 a (b x)).trans (congrArg (W.lieAction a) (he x))).symm))
  obtain ⟨g, ⟨hg, hfac⟩, -⟩ := hd.2.2.2 B (q.comp b) hk hl
  refine GKModule.isEquivalent_generalizedCentralBlock_of_subquotient hV hY hχ ho
    (f := g) hg ?_
  let D := ModuleRep.kerModule hg
  let a := i.comp g.ker.subtype
  have ha : D.Intertwines V.toPairModule a := hi.comp (ModuleRep.kerModule_inclusion hg)
  have hai : Function.Injective a := hiinj.comp Subtype.val_injective
  have hD := supported_of_injection (χ := χ) ha hai (fun x => x.val.prop)
  have hz : c.comp a = 0 := by
    apply (ht D (c.comp a) hD (fun k x => (congrArg c (ha.1 _ x)).trans (hc.2.1 k _))
      (fun t x => (congrArg c (ha.2 _ x)).trans (hc.2.2.1 t _))).2
    rintro _ ⟨x, rfl⟩
    refine ⟨b x.val, LinearMap.mem_ker.mpr ?_, he x.val⟩
    change (q.comp b) x.val = 0
    exact (LinearMap.congr_fun hfac x.val).symm.trans
      ((congrArg d (LinearMap.mem_ker.mp x.prop)).trans (map_zero d))
  have hzero : a = 0 := (hc.2.2.2 D 0 (by simp) (by simp)).unique ⟨ha, hz⟩
    ⟨D.intertwines_zero _, by simp⟩
  apply LinearMap.ker_eq_bot.mp
  exact bot_unique fun x hx => hiinj ((LinearMap.congr_fun hzero ⟨x, hx⟩).trans (map_zero i).symm)

end Coinduction

section Induction

variable (P) (σ τ : HilbertRepresentation.{v,max u v w} P.zeroLeviSubgroup)
  (ν μ : P.ComplexDual) (F : GKModule.{u,v,max u v w} R)

private theorem induction_admissible (hσ : IsAdmissibleLC σ.action P.zeroLevi.maximalCompact) :
    (hilbertGKModule R (P.normalizedInduction σ ν)).IsAdmissible :=
  isAdmissibleGKModule_of_isHarishChandraModuleOf
    (normalizedInductionOfAdmissible P σ ν hσ)
    (isHarishChandraModuleOf_harishChandra R (P.normalizedInduction σ ν).toFrechet)

/-- Identify a translated normalized induction by isolating a subquotient of
its inducing coefficient tensored with the restricted finite-dimensional factor. -/
theorem translation_normalizedInduction_of_isolatedCoefficient [FiniteDimensional ℂ F.Space]
    (hI : R.IsInnerType) (hσ : IsAdmissibleLC σ.action P.zeroLevi.maximalCompact)
    (hτ : IsAdmissibleLC τ.action P.zeroLevi.maximalCompact)
    (hχ : ∀ y, y ∈ generalizedEigenspace (hilbertGKModule R (P.normalizedInduction τ μ)).lieAction χ)
    (h : P.IsolatedCoefficientSubquotient (P.inducingTensor F.toPairModule σ ν)
      (P.realParabolicCoefficient (realParabolicInducingHC.{u,v,max u w} P τ) μ) χ) :
    ((hilbertGKModule R (P.normalizedInduction σ ν)).translation F χ hI).IsEquivalent
      (hilbertGKModule R (P.normalizedInduction τ μ)) := by
  obtain ⟨c, hc⟩ := realParabolicInductionAdjoint.{u,v,max u w} P σ ν hσ
  obtain ⟨d, hd⟩ := realParabolicInductionAdjoint.{u,v,max u w} P τ μ hτ
  have hone : ∀ γ a, R.harishChandraPair.IsTangent γ a → γ 0 = 1 :=
    fun _ _ h => (show R.IsPairTangent _ _ from h).1
  let : FiniteDimensional ℂ F.toPairModule.Space := ‹FiniteDimensional ℂ F.Space›
  have ht := coinductionTensor _ _ _ _ _ _ P.realParabolicPairInclusion
    (P.realParabolicCoefficient (realParabolicInducingHC.{u,v,max u w} P σ) ν)
    (realParabolicInducedHC.{u,v,max u w} P σ ν) F.toPairModule c
    P.realParabolicTangent_one hone P.realParabolicTangent_inv (fun _ _ h => R.isPairTangent_inv h) hc
  exact IsolatedCoefficientSubquotient.coinduced_equivalent.{u,v,max v w} h
    (V := (hilbertGKModule R (P.normalizedInduction σ ν)).tensor F)
    (Y := hilbertGKModule R (P.normalizedInduction τ μ)) hI
    (isAdmissibleGKModule_tensor (induction_admissible P σ ν hσ) F.compatible.2.1)
    (induction_admissible P τ μ hτ) hχ ht hd

end Induction
end Langlands.RealReductive.ParabolicPair
