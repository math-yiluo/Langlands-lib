import Langlands.Stabilization.Geometric.FullTestProducts
import Langlands.Stabilization.Geometric.LeviFamilyEpsilon
import Langlands.Stabilization.Geometric.LeviLocalizedOrbit

/-! # The invariant parabolic difference on unrestricted product tests -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.Stabilization.Ordinary.TestRestrictions MulAction
open scoped Classical

universe u v w r z

namespace Langlands.Stabilization.Geometric

attribute [local instance] FullTestProducts.points_nonempty

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
  {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
  {TV : GeometricTests ζ V} {H : V → Type*}
  [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]

/-- Local tables and comparison below the full ambient group for one global Levi.
The extended rows and ordinary entries use the same volume coefficients. -/
structure InvariantFamilyData (N : LeviTerm.{u,v,w,r} TV) (m : N.M.Index)
    (H : V → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)] where
  L : V → Type*
  [finite : ∀ i, Fintype (L i)]
  A : LeviFamily (N.embedding.map m) L
  I : V → Type*
  K : V → Type*
  B : DistributionBasis.AmbientProducts.{u,_,_,z} N.basis I K
  c : (∀ i, L i) → ℂ
  support : A.Supported c
  W : ∀ i, L i → I i → H i →ₗ[ℂ] ℂ
  E : ∀ i, L i → I i → H i →ₗ[ℂ] ℂ
  lower : ∀ i l, l ≠ A.full i → ∀ a, E i l a = W i l a
  arch : ∀ i : V, ¬i.val.isRight → ∀ a, E i (A.full i) a = W i (A.full i) a

attribute [instance] InvariantFamilyData.finite

namespace InvariantFamilyData

variable {N : LeviTerm.{u,v,w,r} TV} {m : N.M.Index} (A : InvariantFamilyData N m H)
  (D : FullTestProducts TV H) (C J : ∀ i, Submodule ℂ (H i))

abbrev epsilon := N.familyEpsilon m A.A A.B A.c A.W A.E J

/-- The ordinary splitting identity and the extended endoscopic row equations
on the restricted products of the chosen generators. -/
def Equations : Prop :=
  ∀ f, AtTwo C f → (∀ i, f i ∈ J i) →
    (∀ γ, N.weighted γ (D.onDomain f) =
      A.B.familyValues A.c (fun i l a => A.W i l a (f i)) γ) ∧
    (∀ δ, N.basis.weightedTransfer _ N.endoscopicWeighted δ (D.onDomain f) =
      A.B.familyRows A.c (fun i l a => A.E i l a (f i)) δ)

theorem localized (h : A.Equations D C J)
    (t : D.space) (ht : t ∈ twoPlaceZero D.prod C Set.univ J) (γ : N.basis.Γ) :
    N.endoscopicWeighted γ (D.restrict t) - N.weighted γ (D.restrict t) =
      (A.epsilon J).localized D.evaluation t γ := by
  rw [D.evaluation.twoPlaceZero_eq C J] at ht
  refine D.localized (A.epsilon J) (fun x => N.endoscopicWeighted x - N.weighted x) ?_ t ht γ
  rintro f ⟨hf, hj⟩
  obtain ⟨hi, he⟩ := h f hf hj
  refine ⟨(A.epsilon J).allowed_of_mem hj, ?_⟩
  simp only [LinearMap.sub_apply, hi, N.endoscopic_of_rows (p := D.onDomain) A.B A.c A.E f he]
  exact N.family_splits m A.A A.B A.c A.W A.E J A.support A.lower A.arch f

theorem local_zero
    (h : ∀ i ∈ distinguished V (N.embedding.map m), ∀ a,
      A.E i (A.A.full i) a = A.W i (A.A.full i) a) (v : ↥(distinguished V (N.embedding.map m))) :
    (A.epsilon J).a v = 0 := by
  apply LinearMap.ext
  intro x
  funext a
  change A.I v at a
  change A.c (A.A.single v) • ((A.E v (A.A.full v) a - A.W v (A.A.full v) a) x.val) = 0
  rw [h v v.property, sub_self, LinearMap.zero_apply, smul_zero]

end InvariantFamilyData

namespace ParabolicTerms

variable (P : ParabolicTerms.{u,v,w,r} TV) (M : P.Levi) (rank : P.Levi → ℕ)
  {W : Type*} [Group W] [Fintype W] [MulAction W P.Levi] (orders : P.OrbitOrders M W)
  (C : CuspidalFamily V P.Levi) (D : FullTestProducts TV C.H)
  (J : ∀ i, Submodule ℂ (C.H i)) (m : ∀ L, (P.term L).M.Index)
  (A : ∀ L, InvariantFamilyData (P.term L) (m L) C.H)
  (hs : ∀ L, (A L).Equations D C.spaces J)
  (hex : ∀ f, AtTwo C.spaces f → (∀ i, f i ∈ J i) → C.Excludes M rank W f)
  (hb : ∀ L ∉ orbit W M, ∀ i a, LinearMap.ker (C.constantTerm i (C.atPlace i L)) ≤
    LinearMap.ker ((A L).W i ((A L).A.base i) a))
  (hr : ∀ L ∉ orbit W M, rank L < rank M → ∀ i ∈ P.places L (m L), ∀ a,
    (A L).E i ((A L).A.full i) a = (A L).W i ((A L).A.full i) a)
  (t : D.space) (ht : t ∈ twoPlaceZero D.prod C.spaces Set.univ J)
  (hf : P.FiniteAt (D.restrict t))
  (ha : ∀ L γ, (P.term L).coefficients.aEnd γ = (P.term L).coefficients.a γ)
  (horb : ∀ L ∈ orbit W M, (∑ᶠ γ, P.differenceTerm L (D.restrict t) γ) =
    ∑ᶠ γ, P.differenceTerm M (D.restrict t) γ)

include hs hex hb hr ht hf ha horb in
theorem full_invariant_orbit :
    P.endoscopicPar (D.restrict t) - P.invariantPar (D.restrict t) =
      (orders.relativeOrder : ℂ)⁻¹ * ∑ᶠ γ, (P.term M).coefficients.a γ *
        ((A M).epsilon J).localized D.evaluation t γ := by
  have hval := fun L => (A L).localized D C.spaces J (hs L) t ht
  rw [P.sub_par_orbit _ hf ha M orders horb]
  · simp only [differenceTerm, hval]
  intro L ho
  have he : ((A L).epsilon J).OffOrbit C M rank L := by
    refine ⟨?_, fun h => (A L).local_zero J (hr L ho h)⟩
    intro i x hx
    apply LinearMap.mem_ker.mpr
    funext a
    exact hb L ho i a hx
  have hz : ((A L).epsilon J).localized D.evaluation t = 0 := by
    rw [D.evaluation.twoPlaceZero_eq C.spaces J] at ht
    exact ((A L).epsilon J).localized_zero C M rank W L D.evaluation ho he
      (fun f h => ⟨hex f h.1 h.2, ((A L).epsilon J).allowed_of_mem h.2⟩) ht
  simp [differenceTerm, hval, hz]

include hs hex hb hr ht hf ha horb in
theorem full_invariant_trace
    (Y : TraceExpansion (P.term M).toCase ↥(P.places M (m M)))
    (hy : Y.InvariantInput)
    (hl : ((A M).epsilon J).LocalLifts C.spaces Y.tests (P.term M).basis.invariant) :
    P.endoscopicPar (D.restrict t) - P.invariantPar (D.restrict t) =
      (orders.relativeOrder : ℂ)⁻¹ * Y.hatInvariant
        (((A M).epsilon J).localized D.evaluation t) := by
  rw [Y.hatInvariant_apply geometricExpansion hy (((A M).epsilon J).localized D.evaluation t)
    (hl.invariant D.evaluation t ht)]
  exact P.full_invariant_orbit M rank orders C D J m A hs hex hb hr t ht hf ha horb

end ParabolicTerms
end Langlands.Stabilization.Geometric
