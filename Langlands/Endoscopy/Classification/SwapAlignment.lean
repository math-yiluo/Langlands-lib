import Langlands.Endoscopy.Classification.SwapDerivative
import Langlands.Endoscopy.Classification.LocalArthurPlaneProof
import Langlands.Endoscopy.Generic.DescentProof
import Langlands.Endoscopy.Parameter.WeilConstituents
import Langlands.Galois.QuadraticFrobeniusPatching.CharacterRigidity

/-! # Alignment of ordered endoscopic keys under the Arthur interchange -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet Parameter Parameter.LocalKind Matrix
open scoped Classical
universe u v w i g r o l a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x y : Key K}

/-- The interchange on block classes. The character comparison uses the
standard representation of the group at which the blocks are read. -/
structure BlockInterchange (B : PacketTable.{u,v,w,i,g,r,o} K) where
  op : Equiv.Perm B.C.Block
  twist : ∀ η, B.C.character η → (∀ z, η (B.C.conjugate z) = (η z)⁻¹) →
    ∀ b, B.C.twist η (op b) = op (B.C.twist η b)
  trace : ∀ (x : Key K) b z,
    Matrix.trace ((B.block x.G x.field_eq (op b)).val z).val =
      Matrix.trace ((swapRep (B.block x.G x.field_eq b)).val z).val

/-- Complete reducibility for the whole Arthur source, in the dimensions
used by the table. -/
def SemisimpleParameters (K : Option (Quadratic W)) : Prop :=
  ∀ (G : Index (Quadratic W)), G.extension = K →
    ∀ ρ : ARep nonarchimedean G.Weil G.degree,
      (matrixObject ρ.val).representation.IsSemisimpleRepresentation

private theorem class_eq {V : Type u} [Group V] [TopologicalSpace V] {n : ℕ}
    {ρ τ : ARep nonarchimedean V n}
    (hr : (matrixObject ρ.val).representation.IsSemisimpleRepresentation)
    (ht : (matrixObject τ.val).representation.IsSemisimpleRepresentation)
    (h : ∀ z, trace (ρ.val z).val = trace (τ.val z).val) : aClassOf ρ = aClassOf τ := by
  have he : (matrixObject ρ.val).representation.character =
      (matrixObject τ.val).representation.character := by
    funext z
    change LinearMap.trace ℂ _ (toLin' (ρ.val z).val) = LinearMap.trace ℂ _ (toLin' (τ.val z).val)
    rw [trace_toLin'_eq, trace_toLin'_eq, h]
  obtain ⟨f⟩ := GaloisRepresentation.QuadraticFrobeniusPatching.equiv_of_character_eq hr ht he
  let m : ComplexGL n := GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv f.toLinearEquiv)
  refine Quotient.sound ⟨m, fun z => ?_⟩
  change m * ρ.val z = τ.val z * m
  apply GeneralLinearGroup.toLin.injective
  rw [map_mul, map_mul, show GeneralLinearGroup.toLin m = _ from
    GeneralLinearGroup.toLin.apply_symm_apply _]
  exact Units.ext (f.isIntertwining' z)

namespace BlockInterchange
variable (F : BlockInterchange B) (ss : SemisimpleParameters K) (hp : ∀ z, B.Presents z)

include ss hp in
theorem key_eq (d : B.Swap x) (hg : y.G = x.G)
    (hb : (B.P y).blocks = (B.P x).blocks.map F.op) : y = d.original := by
  obtain ⟨G, h, ψ⟩ := x
  obtain ⟨H, h', φ⟩ := y
  change H = G at hg
  subst H
  obtain ⟨ρ, he, hρ⟩ := (hp ⟨G,h,ψ⟩).1
  obtain ⟨τ, ht, hτ⟩ := (hp ⟨G,h,φ⟩).1
  have eq : aClassOf τ = aClassOf (swapRep ρ) := by
    apply class_eq (ss _ h τ) (ss _ h _)
    intro z
    rw [hτ, hb, Multiset.map_map]
    change _ = Matrix.trace (ρ.val ((z.1.1, z.2), z.1.2)).val
    rw [hρ]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun b _ => F.trace ⟨G,h,ψ⟩ b z)
  change aClassOf τ = swapClass (aClassOf ρ) at eq
  have he' : φ.val = d.φ.val := by
    rw [← ht, eq, he, ← d.swapped, swapClass_swapClass]
  exact congrArg (fun a : G.Param => Key.mk G h a) (Subtype.ext he')

include ss hp in
theorem side_eq {M N : Multiset B.C.Block} (p : B.Side x M) (q : B.Side y N)
    (d : B.Swap p.key) (hg : q.key.G = p.key.G) (ht : q.factor.eta = p.factor.eta)
    (hb : N = M.map F.op) : q.key = d.original := by
  apply F.key_eq ss hp d hg
  rw [p.eq, q.eq, p.factor.twisted, q.factor.twisted, ht, hb, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun b _ => F.twist _ p.factor.isCharacter p.factor.selfDual b

end BlockInterchange

namespace Swap.Blocks
variable {d : B.Swap x} (J : d.Blocks) (s : A (B.P x).I)

def representative : A (B.P d.original).I := s ∘ J.index.symm

@[simp] theorem representative_index (j : (B.P x).I) : J.representative s (J.index j) = s j :=
  congrArg s (J.index.symm_apply_apply j)

theorem quotient_rep : d.quotient ((B.P x).family.centralRelations.mkQ s) =
    (B.P d.original).family.centralRelations.mkQ (J.representative s) := by
  have hx : s = ∑ j, s j • e j := by funext j; simp [Finset.sum_apply, e]
  have hy : J.representative s = ∑ j, J.representative s j • e j := by
    funext j; simp [Finset.sum_apply, e]
  conv_lhs => rw [hx]
  rw [hy]
  simp only [map_sum]
  refine Fintype.sum_equiv J.index _ _ fun j => ?_
  rw [representative_index]
  have h01 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  rcases h01 (s j) with h | h
  · simp [h]
  · rw [h, one_smul, one_smul]
    exact J.gen j

theorem det_rep : (B.P x).family.det s = (B.P d.original).family.det (J.representative s) := by
  change ∑ j, s j * ((B.P x).family.dim j : ZMod 2) =
    ∑ j, J.representative s j * ((B.P d.original).family.dim j : ZMod 2)
  exact Fintype.sum_equiv J.index _ _ fun j => by rw [J.dim, representative_index]

private theorem support_cast {P Q : ECR.Parameter.{u,v,w,i} B.C} {m : A P.I} {n : A Q.I}
    (h : P.group = Q.group) (he : P.family.det m = Q.family.det n)
    (f : B.S.Test P.group) (hf : B.S.Support P m f) :
    B.S.Support Q n (cast (congrArg B.S.Test h) f) := by
  have hmem : m ∈ P.family.plus ↔ n ∈ Q.family.plus := by
    change P.family.det m = 0 ↔ Q.family.det n = 0
    rw [he]
  unfold ECR.Spectrum.Support at *
  rw [hmem] at hf
  generalize Q.group = H at h ⊢
  subst H
  exact hf

theorem support (f : B.S.Test (B.P x).group) (hf : B.S.Support (B.P x) s f) :
    B.S.Support (B.P d.original) (J.representative s) (d.test f) :=
  support_cast (B := B) d.packetGroup_eq.symm (J.det_rep s) f hf


/-- The full multiset comparison and the good occurrence comparison suffice.
No choice of one half of the bad summands has to be respected. -/
structure Carries (F : BlockInterchange B) : Prop where
  total : (B.P d.original).blocks = (B.P x).blocks.map F.op
  good : ∀ j, (B.P d.original).block (J.index j) = F.op ((B.P x).block j)

variable {F : BlockInterchange B} (H : J.Carries F)

include H in
theorem minus : (B.P d.original).minus (J.representative s) = ((B.P x).minus s).map F.op := by
  have h : Finset.univ.filter (fun j => J.representative s j ≠ 0) =
      (Finset.univ.filter fun j => s j ≠ 0).map J.index.toEmbedding := by
    apply Finset.ext
    intro j
    rw [Finset.mem_filter, Finset.mem_map_equiv, Finset.mem_filter]
    simp only [Finset.mem_univ, representative, Function.comp_apply]
  rw [ECR.Parameter.minus, ECR.Parameter.minus, h, Finset.map_val, Multiset.map_map,
    Multiset.map_map]
  exact Multiset.map_congr rfl fun j _ => H.good j

include H in
theorem plus : (B.P d.original).plus (J.representative s) = ((B.P x).plus s).map F.op := by
  apply add_right_cancel (b := (B.P d.original).minus (J.representative s))
  rw [Generic.split_blocks, H.total, J.minus s H, ← Multiset.map_add, Generic.split_blocks]

end Swap.Blocks

namespace AubertFamily
variable {n : ℕ} {U : B.AubertFamily.{u,v,w,i,g,r,o,l} n}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {h : x.G.degree ≤ n} {c : x.G.CoTempered x.ψ}
    {s : A (B.P x).I} {F : BlockInterchange B}

/-- The choices of groups and twisting characters agree in the indicated order.
The equality of the parameter classes is a consequence. -/
structure SideChoices (D : B.Transfers.{u,v,w,i,g,r,o,a}) (s : A (B.P x).I)
    {d : B.Swap x} (J : d.Blocks) : Prop where
  pos : (D.choice d.original (J.representative s)).pos.key.G = (D.choice x s).pos.key.G
  neg : (D.choice d.original (J.representative s)).neg.key.G = (D.choice x s).neg.key.G
  posTwist : (D.choice d.original (J.representative s)).pos.factor.eta = (D.choice x s).pos.factor.eta
  negTwist : (D.choice d.original (J.representative s)).neg.factor.eta = (D.choice x s).neg.factor.eta

/-- Align the actual keys, retaining the chosen representative of the component. -/
def alignment (cl : Closed (n := n) D x) (J : (U.source x h c).swap.Blocks)
    (ss : SemisimpleParameters K) (hp : ∀ z, B.Presents z) (H : J.Carries F)
    (hs : SideChoices D s J) : U.Alignment D x h c cl s where
  rep := J.representative s
  quotient := J.quotient_rep s
  pos := F.side_eq ss hp _ _ _ hs.pos hs.posTwist (J.plus s H)
  neg := F.side_eq ss hp _ _ _ hs.neg hs.negTwist (J.minus s H)
  posTwist := hs.posTwist
  negTwist := hs.negTwist

end AubertFamily
end Langlands.Endoscopy.Classification.PacketTable
