import Langlands.Stabilization.Geometric.UnipotentLinearTests

/-! # Simultaneous linear choices preserving stable errors -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

variable {F : Type} [Field F] [NumberField F]
    {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V}

namespace LeviInduction

private theorem splitProjection {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (π : V →ₗ[ℂ] W) (h : Function.Surjective π) :
    ∃ s : W →ₗ[ℂ] V, π.comp s = LinearMap.id :=
  π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)

variable (I : LeviInduction A)

private theorem term_of_pair (hs : I.SaturatedConstantTerm) {f : A.T.space} {g : I.M.T.space}
    (h : (f,g) ∈ I.adjointPairs) : I.constantTerm f g := by
  obtain ⟨g',hg'⟩ := I.exists_term f
  exact hs _ _ _ hg' fun μ => (I.evaluates f g' hg' μ).symm.trans
    ((I.mem_adjointPairs f g).mp h μ)

/-- Split the projection on the adjoint pairs of stably null tests, then
extend the section on a complementary subspace. -/
theorem linear_stable_term (hs : I.SaturatedConstantTerm)
    (h : ∀ f ∈ A.D.stablyNull, ∃ g ∈ I.M.D.stablyNull, I.constantTerm f g) :
    ∃ C : A.T.space →ₗ[ℂ] I.M.T.space,
      (∀ f, I.constantTerm f (C f)) ∧ A.D.stablyNull ≤ I.M.D.stablyNull.comap C := by
  let B := (A.D.stablyNull.prod I.M.D.stablyNull) ⊓ I.adjointPairs
  let π : B →ₗ[ℂ] A.D.stablyNull :=
    ((LinearMap.fst ℂ A.T.space I.M.T.space).comp B.subtype).codRestrict _ fun x => x.property.1.1
  have hp : Function.Surjective π := by
    intro f
    obtain ⟨g,hg,ht⟩ := h f.val f.property
    exact ⟨⟨(f.val,g),⟨f.property,hg⟩,(I.mem_adjointPairs _ _).mpr (I.evaluates _ _ ht)⟩,rfl⟩
  obtain ⟨s,hs'⟩ := splitProjection (V := ↥B) (W := ↥A.D.stablyNull) π hp
  obtain ⟨r,hr⟩ := LinearMap.exists_extend (p := A.D.stablyNull) (V' := ↥A.D.stablyNull)
    LinearMap.id
  obtain ⟨C,hC⟩ := I.linear_term hs
  let L := (LinearMap.snd ℂ A.T.space I.M.T.space).comp (B.subtype.comp s)
  refine ⟨L.comp r + C.comp (LinearMap.id - A.D.stablyNull.subtype.comp r),?_,?_⟩
  · intro f
    apply I.term_of_pair hs
    have he : (s (r f)).val.1 = (r f).val := congrArg Subtype.val (DFunLike.congr_fun hs' (r f))
    have hl : ((r f).val,L (r f)) ∈ I.adjointPairs := by
      rw [← he]
      exact (s (r f)).property.2
    have hc := (I.mem_adjointPairs _ _).mpr (I.evaluates _ _ (hC (f - (r f).val)))
    have ha := I.adjointPairs.add_mem hl hc
    rw [Prod.mk_add_mk,show (r f).val + (f - (r f).val) = f by abel] at ha
    exact ha
  · intro f hf
    have he : r f = ⟨f,hf⟩ := DFunLike.congr_fun hr ⟨f,hf⟩
    change L (r f) + C (f - (r f).val) ∈ I.M.D.stablyNull
    rw [he,sub_self,map_zero,add_zero]
    exact (s ⟨f,hf⟩).property.1.2

end LeviInduction

section Proper

variable {G : GlobalKGroup F} {W : GlobalCentralTorus G} {V : Finset (Place F)}
    {ξ : W.Character} {T : GeometricTests ξ V} {D : DistributionBasis ξ V T}

def ProperTransfers.LinearMatches (P : ProperTransfers.{0,0,0,0} D) : Prop :=
  ∀ e, ∃ L : T.space →ₗ[ℂ] (P.aux e).tests.space, ∀ f, (P.aux e).Match f (L f)

theorem RealizedTransfers.linearMatches {S : Setting F} {Z : GlobalCentralTorus S.G}
    {ζ : Z.Character} {U : GeometricTests ζ V} {E : DistributionBasis ζ V U}
    (R : RealizedTransfers (S := S) E)
    (H : ∀ e, (R.entry e).data.matrix.LocalTransfer)
    (onto : ∀ e, Function.Surjective (R.entry e).src) : R.proper.LinearMatches :=
  fun e => (R.entry e).linear_match (H e) (onto e)

theorem RealizedTransfers.linearMatches_of_inputs {S : Setting F} {Z : GlobalCentralTorus S.G}
    {ζ : Z.Character} {U : GeometricTests ζ V} {E : DistributionBasis ζ V U}
    (R : RealizedTransfers (S := S) E) (h : ∀ e, (R.entry e).Inputs) : R.proper.LinearMatches :=
  R.linearMatches (fun e => (h e).2.2.choose.transfer) (fun e => (h e).1)

end Proper

namespace CoefficientCase

variable [DecidableEq (Place F)] {S : Finset (Place F)} {R : StableLevel A p S}

namespace StableLevel

def Restriction.Preserves (U : R.Restriction) : Prop :=
  ∀ j, A.D.stablyNull ≤ (R.L.groupAt j).D.stablyNull.comap (U.atLevi j)

theorem stable_section (hs : ∀ i, (R.L.levi i).SaturatedConstantTerm) (h : R.StabilityInputs) :
    ∃ U : R.Restriction, U.Preserves := by
  choose C hC hK using fun i => (R.L.levi i).linear_stable_term (hs i) (h.2 i).2.1
  refine ⟨⟨C,hC⟩,?_⟩
  rintro (_|i)
  · exact fun _ hx => hx
  · exact hK i

end StableLevel

namespace IdentityAuxiliaries

variable {H : A.IdentityAuxiliaries p} {K : ∀ e, StableLevel (H.aux e) (H.q e) S}

/-- Stability at the auxiliary groups suffices for changing the transfer
representatives before taking their constant terms. -/
theorem TestLaws.linear_sections (ht : H.TestLaws R K)
    (hm : A.C.proper.LinearMatches)
    (hb : ∀ i, (R.L.levi i).SaturatedConstantTerm)
    (ha : ∀ e i, ((K e).L.levi i).SaturatedConstantTerm) :
    ∃ U : H.LinearTests R K, ∀ e, (U.aux e).Preserves := by
  choose L hL using hm
  choose C hC using fun e => StableLevel.stable_section (ha e) (ht.stable e)
  exact ⟨⟨StableLevel.restrictionOfSaturated hb,L,hL,C⟩,hC⟩

end IdentityAuxiliaries
end CoefficientCase
end Langlands.Stabilization.Geometric
