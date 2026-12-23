import Langlands.Endoscopy.CoTempered.MixedRealization
import Langlands.Representation.Induction.SurjectivityProof
import Langlands.Representation.Mirabolic.MixedProducts
import Langlands.Representation.CompactCoefficient.CompactProjectionDistributionConstruction
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Inducing a residual head from a sum of standard modules -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedRealization
open Langlands.Endoscopy.Classification Induction.BinaryTensor
open scoped Classical TensorProduct
universe g r s j u v w i o a z
set_option maxHeartbeats 1600000

section Outer
variable {G M H : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group M] [TopologicalSpace M] [Group H] [TopologicalSpace H]
    (P : ParabolicModel G (M × H)) {E : Type r} [AddCommGroup E] [Module ℂ E]
    (σ : Representation ℂ M E)
    {X : Type s} [AddCommGroup X] [Module ℂ X] {π : Representation ℂ H X}
    {Y : Type z} [AddCommGroup Y] [Module ℂ Y] {τ : Representation ℂ H Y}

/-- Keep the GL factor fixed and apply the given intertwiner on the residual factor. -/
def induceRight (f : π.IntertwiningMap τ) :
    (P.ind (external σ π)).IntertwiningMap (P.ind (external σ τ)) :=
  let t := MixedProductTensor.externalMap (Representation.IntertwiningMap.id σ) f
  let l : Representation.IntertwiningMap ((external σ π).comp P.project) ((external σ τ).comp P.project) :=
    { toLinearMap := t.toLinearMap, isIntertwining' := fun p => t.isIntertwining' (P.project p) }
  Induction.smoothInducedMap P.P (twistIntertwining P.half.toMonoidHom l)

theorem induceRight_surjective [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (hσ : IsSmooth σ) (hπ : IsSmooth π) (hτ : IsSmooth τ) (f : π.IntertwiningMap τ)
    (hf : Function.Surjective f) : Function.Surjective (induceRight P σ f) := by
  have h : Function.Surjective (TensorProduct.map (LinearMap.id : E →ₗ[ℂ] E) f.toLinearMap) :=
    TensorProduct.map_surjective Function.surjective_id hf
  unfold induceRight
  apply Induction.smoothInductionSurjectivity G
    Renard.CompactRepresentation.ProjectionDistribution.compactOpenCofinal P.P P.closed
  · exact (isSmooth_twist_iff _ _ P.half.isOpen_ker).mpr
      (isSmooth_comp _ P.contProject (MixedProductTensor.isSmooth_external hσ hπ))
  · exact (isSmooth_twist_iff _ _ P.half.isOpen_ker).mpr
      (isSmooth_comp _ P.contProject (MixedProductTensor.isSmooth_external hσ hτ))
  · exact h

variable {J : Type j} [Fintype J] {V : J → Type z} [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)]
    {ρ : ∀ b, Representation ℂ H (V b)}

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace M] [TopologicalSpace H] in
private theorem tensorTotal (S : Summands π ρ) (x : E ⊗[ℂ] X) :
    ∑ b, MixedProductTensor.externalMap (Representation.IntertwiningMap.id σ) (S.inc b)
      (MixedProductTensor.externalMap (Representation.IntertwiningMap.id σ) (S.proj b) x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul e x =>
    change ∑ b, e ⊗ₜ[ℂ] (S.inc b (S.proj b x)) = e ⊗ₜ[ℂ] x
    rw [← TensorProduct.tmul_sum,S.total]
  | add x y hx hy => simp only [map_add,Finset.sum_add_distrib,hx,hy]

/-- The sum of the induced projections followed by the induced inclusions is the identity. -/
theorem induceRight_total (S : Summands π ρ) (x : Induction.SmoothFunctions P.P
    (twist P.half.toMonoidHom ((external σ π).comp P.project))) :
    ∑ b, induceRight P σ (S.inc b) (induceRight P σ (S.proj b) x) = x := by
  apply Induction.FiniteProductTensorBijective.smoothFunctions_ext
  intro g
  rw [Induction.FiniteProductTensorBijective.eval_sum]
  exact tensorTotal σ S (Induction.eval _ _ x g)
end Outer

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {y : Key K} (q : B.Presentation y)
    (U : StandardModule.{g,r} (B.group q.residual).X)

/-- The induction for `q` before projecting the standard module to its simple head. -/
abbrev fromStandard := (R.model q).ind (external
  (FiniteTensor.external fun j =>
    ((R.linear.group (B.C.dim (q.gl j))).model (R.linear.rep (q.gl j))).representation)
  U.rep.representation)

theorem fromStandard_onto (c : q.Class) (hc : c.val.val = U.label) :
    ∃ f : (fromStandard R q U).IntertwiningMap (R.ind q c), Function.Surjective f := by
  obtain ⟨p,hp,-⟩ := U.simpleHead.2
  obtain ⟨e⟩ := (SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv U.simpleHead.1
    c.val.val.exists_eq.choose_spec.choose).mp (hc.symm.trans c.val.val.exists_eq.choose_spec.choose_spec.symm)
  let f := e.toIntertwiningMap.comp p
  refine ⟨induceRight (R.model q) _ f, induceRight_surjective _ _ ?_ U.rep.property
    ((B.group q.residual).model c.val).property f (e.surjective.comp hp)⟩
  exact FiniteTensor.isSmooth_external _ (fun j =>
    ((R.linear.group (B.C.dim (q.gl j))).model (R.linear.rep (q.gl j))).property)

variable {t : Key K} {J : Type j} [Fintype J] {X : Type s} [AddCommGroup X] [Module ℂ X]
    (π : Representation ℂ (B.group t).X X) (l : J → LocalGroup.Irr.{g,r} (B.group t))
    (A : J → StandardModule.{g,r} (B.group y).X)

/-- The two changes of induction coordinates used after commuting the GL factors. -/
structure Reordering where
  gl : LocalGroup.{g}
  segment : SmoothRep.{0,g,r} ℂ gl.X
  P : ParabolicModel (B.group y).X (gl.X × (B.group t).X)
  whole : (P.ind (external segment.representation π)).Equiv (fromStandard R q U)
  part : ∀ b, (A b).rep.representation.Equiv
    (P.ind (external segment.representation ((B.group t).model (l b)).representation))

variable {R q U π l A}

/-- The inner decomposition can be indexed directly by a packet, even if the
inner induction has no presentation on the table. -/
theorem Reordering.joint (E : Reordering R q U π l A)
    (S : Summands π (fun b => ((B.group t).model (l b)).representation))
    (c : q.Class) (hc : c.val.val = U.label) :
    ∃ f : ∀ b, (A b).rep.representation.IntertwiningMap (R.ind q c),
      ∀ y, ∃ x : ∀ b, (A b).rep, ∑ b, f b (x b) = y := by
  obtain ⟨p,hp⟩ := fromStandard_onto R q U c hc
  let F := p.comp E.whole.toIntertwiningMap
  refine ⟨fun b => F.comp ((induceRight E.P E.segment.representation (S.inc b)).comp
    (E.part b).toIntertwiningMap), ?_⟩
  intro y
  obtain ⟨x,rfl⟩ := (show Function.Surjective F from hp.comp E.whole.surjective) y
  refine ⟨fun b => (E.part b).symm (induceRight E.P E.segment.representation (S.proj b) x),?_⟩
  simp only [Representation.IntertwiningMap.comp_apply,Representation.Equiv.coe_toIntertwiningMap,
    Representation.Equiv.apply_symm_apply]
  rw [← map_sum,induceRight_total]

/-- A realization of the inner induction supplies all the summands needed
to construct the quotient in the mixed realization. -/
theorem surjection_of_reordering {p : B.Presentation t} {L : p.Counts}
    {F : MixedHead.Family B p.residual q.residual} {V : MixedHead.Family B t y}
    (hr : R.Realizes p L)
    (E : ∀ j, Reordering R q (F.standard j)
      (R.ind p ((B.packet p.residual).toSupport j)) (L.label ((B.packet p.residual).label j))
      (fun b => V.standard (L.matchOcc ⟨j,b⟩))) : Surjection R q p L F V := by
  obtain ⟨S⟩ := hr.1
  intro j c hc
  exact (E j).joint (S ((B.packet p.residual).toSupport j)) c
    ((congrArg Subtype.val hc).trans (F.head j))

/-- The packet form of the quotient for induction from a plane. A direct
decomposition of the inner representation suffices. -/
theorem packet_surjection_of_reordering {base : Key K}
    {F : MixedHead.Family B base q.residual} {V : MixedHead.Family B t y}
    (S : Summands π (fun b => ((B.group t).model ((B.packet t).label b)).representation))
    (E : ∀ j, Reordering R q (F.standard j) π (B.packet t).label V.standard)
    (j : (B.packet base).Occ) (c : q.Class) (hc : c.val = F.quotient j) :
    ∃ f : ∀ b, (V.standard b).rep.representation.IntertwiningMap (R.ind q c),
      ∀ y, ∃ x : ∀ b, (V.standard b).rep, ∑ b, f b (x b) = y :=
  (E j).joint S c ((congrArg Subtype.val hc).trans (F.head j))

end Langlands.Endoscopy.CoTempered.MixedRealization
