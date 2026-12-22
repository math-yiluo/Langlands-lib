import Langlands.Endoscopy.CoTempered.Initial.Parameters
import Langlands.Endoscopy.CoTempered.StarShape
import Langlands.Endoscopy.Parameter.ExtremalPairing
import Langlands.Endoscopy.Parameter.ConjugateDualityPairing

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet ECR
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients Matrix
open scoped Classical

universe u g r i o w t v k a l h f

section
variable {G : Type u} [Group G] [TopologicalSpace G] {m n : ℕ}

omit [TopologicalSpace G] in
private theorem boundedSlice (φ : G →* ComplexGL m) (ψ : G →* ComplexGL n)
    (j : Fin m → Fin n) (hb : BoundedOnWeil ψ)
    (he : ∀ w i k, (ψ w).val (j i) (j k) = (φ w).val i k) :
    BoundedOnWeil φ := by
  let Q : ComplexGL n → Matrix (Fin m) (Fin m) ℂ := fun x => x.val.submatrix j j
  have hQ : Continuous Q := by
    apply continuous_matrix
    intro i k
    exact (show Continuous (fun x : ComplexGL n => x.val) from
      Units.continuous_val).matrix_elem (j i) (j k)
  let q := fun x : ComplexGL n => (Q x, MulOpposite.op (Q x⁻¹))
  have hq : Continuous q :=
    hQ.prodMk (MulOpposite.continuous_op.comp (hQ.comp continuous_inv))
  have hc := Units.isClosedEmbedding_embedProduct.isCompact_preimage (hb.image hq)
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  rintro _ ⟨w,rfl⟩
  refine ⟨ψ w, subset_closure (Set.mem_range_self w), ?_⟩
  have hei (y : G) : Q (ψ y) = (φ y).val := Matrix.ext (he y)
  change (Q (ψ w), MulOpposite.op (Q (ψ w)⁻¹)) = ((φ w).val,MulOpposite.op ((φ w)⁻¹).val)
  rw [← map_inv,hei,hei,map_inv]

private def trivialBase (G : Type u) [Group G] [TopologicalSpace G] (n : ℕ) :
    LRep nonarchimedean G n :=
  ⟨1, fun _ => by
    change Module.End.IsSemisimple (Matrix.toLin' (1 : Matrix (Fin n) (Fin n) ℂ))
    rw [Matrix.toLin'_one]
    exact Module.End.isSemisimple_id,
    continuous_const, fun i j => ⟨MvPolynomial.C ((1 : Matrix (Fin n) (Fin n) ℂ) i j),
      fun _ => (MvPolynomial.eval_C _).symm⟩⟩

private theorem onWeil (φ : LRep nonarchimedean G m)
    (ht : ∀ x : SL₂, φ.val (1,x) = 1) (w : G) (d : SL₂) :
    φ.val (w,d) = φ.val (w,1) := by
  rw [show (w,d) = (w,1) * (1,d) by simp, map_mul,ht,mul_one]

private theorem graphWeil [IsTopologicalGroup G] (ν : WeilNorm G)
    (φ : LRep nonarchimedean G m) (ht : ∀ x : SL₂, φ.val (1,x) = 1) :
    wdWeil ν φ = φ.val.comp (MonoidHom.inl G SL₂) :=
  MonoidHom.ext fun w => onWeil φ ht w (ν.diagonal w)

private theorem dualOfWeil (D : ConjugationData G) (φ : LRep nonarchimedean G m)
    (ht : ∀ x : SL₂, φ.val (1,x) = 1)
    (hd : IsConjugateSelfDual D (φ.val.comp (MonoidHom.inl G SL₂))) :
    IsConjugateSelfDual (D.prodTrivial SL₂) φ.val := by
  obtain ⟨A,hA⟩ := hd
  refine ⟨A,?_⟩
  rintro ⟨w,d⟩
  change A.val * (φ.val (w,d)).val = (((φ.val (D.c w,d))⁻¹).val)ᵀ * A.val
  rw [onWeil φ ht w d, onWeil φ ht (D.c w) d]
  exact hA w
end

section
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m n : ℕ+}

theorem tempOfArthurTensor
    (φ : LRep nonarchimedean (weilSubgroup F E) m)
    (ψ : ARep nonarchimedean (weilSubgroup F E) (m.val * n.val))
    (h : GlobalGL.TensorFormula m n φ ψ.val) : TemperedL φ := by
  apply boundedSlice (φ.val.comp (MonoidHom.inl _ SL₂))
    (ψ.val.comp ((MonoidHom.inl _ SL₂).comp (MonoidHom.inl _ SL₂)))
    (fun i => finProdFinEquiv (i,(0 : Fin n))) ψ.property.2
  intro w i j
  have he := arthurEntry_diagonal (artinNorm F E) n 1 0 0
  rw [map_one, map_one, ite_eq_left rfl, Units.val_one] at he
  exact (h (w,1) 1 i j 0 0).trans (by rw [he,mul_one]; rfl)

end

private theorem unpackOne {G : Type u} [Group G] [TopologicalSpace G]
    {m n : ℕ} (e : m = n) (ρ : G →* ComplexGL m)
    (D : ConjugationData (LSource nonarchimedean G)) (δ : LRep nonarchimedean G n)
    (ht : TemperedL δ) (hd : IsConjugateSelfDual D δ.val)
    (he : ∀ w d i j, (δ.val (w,d)).val (Fin.cast e i) (Fin.cast e j) = (ρ w).val i j) :
    ∃ σ : LRep nonarchimedean G m, (∀ w, σ.val (w,1) = ρ w) ∧
      (∀ d : SL₂, σ.val (1,d) = 1) ∧ TemperedL σ ∧ IsConjugateSelfDual D σ.val := by
  subst n
  refine ⟨δ,fun w => Units.ext (Matrix.ext (he w 1)),?_,ht,hd⟩
  intro d
  exact (show δ.val (1,d) = ρ 1 from Units.ext (Matrix.ext (he 1 d))).trans (map_one ρ)

theorem glBaseExists (X : StarFactors.{u}) (ha : X.a.val = 1) :
    ∃ σ : LRep nonarchimedean (weilSubgroup X.F X.E) X.h,
      (∀ w, σ.val (w,1) = X.ρ w) ∧ (∀ d : SL₂, σ.val (1,d) = 1) ∧
      TemperedL σ ∧ IsConjugateSelfDual (match X.lift with
        | none => ConjugationData.untwisted _ | some s => s.lData) σ.val := by
  let e : X.h.val = X.h.val * X.a.val := by rw [ha,Nat.mul_one]
  refine unpackOne e X.ρ _ X.δ (tempOfArthurTensor (m := X.h * X.a)
    (n := X.b) (F := X.F) (E := X.E) X.δ X.gl X.arthur) ?_ ?_
  · let D : ConjugationData (LSource nonarchimedean (weilSubgroup X.F X.E)) :=
      match X.lift with
      | none => ConjugationData.untwisted _
      | some s => s.lData
    have hd : IsConjugateSelfDual (D.prodTrivial SL₂) X.gl.val := by
      have hd := X.dual
      unfold D
      cases hl : X.lift <;> rw [hl] at hd <;> exact hd
    obtain ⟨B,hB⟩ := (conjugateDualityPairing _ _ _ _).mp hd
    have hδ : IsConjugateSelfDual D X.δ.val :=
      (conjugateDualityPairing _ _ _ _).mpr ⟨_,X.arthur.invariant_extremal hB⟩
    unfold D at hδ
    cases hl : X.lift <;> rw [hl] at hδ <;> exact hδ
  · intro w d i j
    have hk (k : Fin X.h) : Fin.cast e k = finProdFinEquiv (k,(0 : Fin X.a)) := by
      apply Fin.ext
      simp [finProdFinEquiv,ha]
    have he : GlobalGL.arthurEntry X.a d 0 0 = 1 := by
      simp [GlobalGL.arthurEntry,ha]
    rw [hk,hk,X.deligne,he,mul_one]

variable {W : Type w} {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
  {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
  {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
  (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
local notation "F₀" => c.X.D.factors
local notation "G₀" => weilSubgroup c.X.D.factors.F c.X.D.factors.E

private def BlockBase (b : W) {m : ℕ} (ρ : LRep nonarchimedean G₀ m) : Prop :=
  TemperedL ρ ∧ IsConjugateSelfDual (match (F₀).lift with
    | none => ConjugationData.untwisted _
    | some s => s.lData) ρ.val ∧
  (matrixObject (ρ.val.comp (MonoidHom.inl G₀ SL₂))).IsIrreducible ∧
  matrixConstituents (ρ.val.comp (MonoidHom.inl G₀ SL₂)) = {c.blocks.basis b}

private theorem blockBase (j : (B.P c.pres.residual).I) :
    BlockBase c (c.blocks.label j) (c.blocks.block j).φ := by
  have he := graphWeil (artinNorm (F₀).F (F₀).E) _ (c.blocks.trivialDeligne j)
  refine ⟨tempOfArthurTensor _ _ (c.blocks.block j).tensor,?_,?_,?_⟩
  · have hd := c.blocks.dual j
    rw [he] at hd
    cases hl : (F₀).lift with
    | none =>
      rw [hl] at hd
      exact dualOfWeil (ConjugationData.untwisted _) _ (c.blocks.trivialDeligne j) hd
    | some s =>
      rw [hl] at hd
      exact dualOfWeil s.weilData _ (c.blocks.trivialDeligne j) hd
  · rw [← he]
    exact (c.blocks.block j).simple
  · rw [← he,c.blocks.weil]
    exact (c.blocks.block j).singleton

private theorem baseAt (b : W) :
    ∃ ρ : LRep nonarchimedean G₀ (c.X.dim b), (∀ d : SL₂, ρ.val (1,d) = 1) ∧
      ∀ n, (b,n) ∈ c.X.φ₀ → BlockBase c b ρ := by
  by_cases hb : ∃ j, c.blocks.label j = b
  · obtain ⟨j,rfl⟩ := hb
    rw [c.blocks.dim]
    exact ⟨(c.blocks.block j).φ,c.blocks.trivialDeligne j,fun _ _ => blockBase c j⟩
  refine ⟨trivialBase _ _,fun _ => rfl,?_⟩
  intro n hn
  rw [c.blocks.blocks, ofFamily, Multiset.mem_map] at hn
  obtain ⟨j,_,hj⟩ := hn
  exact (hb ⟨j,congrArg Prod.fst hj⟩).elim

theorem initialBasesExist : Nonempty (InitialBases c) := by
  obtain ⟨σ,hv,ht,hb,hd⟩ := glBaseExists (F₀) c.X.gl
  choose ρ hρ hr using baseAt c
  refine ⟨⟨σ,hv,ht,hb,?_,ρ,hρ,?_⟩⟩
  · cases hl : (F₀).lift <;> rw [hl] at hd <;> exact hd
  intro b n hn
  obtain ⟨ha,hc,hi,he⟩ := hr b n hn
  refine ⟨ha,?_,hi,he⟩
  cases hl : (F₀).lift <;> rw [hl] at hc <;> exact hc

theorem initialBasesTrace (U : InitialBases c) (j : (B.P c.pres.residual).I) (w : G₀) :
    Matrix.trace ((U.ρ (c.blocks.label j)).val (w,1)).val =
      Matrix.trace ((c.blocks.block j).φ.val (w,1)).val := by
  have hj : (c.blocks.label j, B.C.arthurDim ((B.P c.pres.residual).block j)) ∈ c.X.φ₀ := by
    rw [c.blocks.blocks,ofFamily, Multiset.mem_map]
    exact ⟨j,Finset.mem_univ _,rfl⟩
  obtain ⟨_,_,hi,he⟩ := U.block _ _ hj
  obtain ⟨_,_,hi',he'⟩ := blockBase c j
  obtain ⟨A,Q,hA,hQ,h⟩ := (initialWeilMatch c.blocks.basis hi hi' he he').mpr rfl
  let M := ((U.ρ (c.blocks.label j)).val (w,1)).val
  let N := ((c.blocks.block j).φ.val (w,1)).val
  have hw : A * M = N * A := h w
  calc
    Matrix.trace M = Matrix.trace (Q * (A * M)) := by rw [← Matrix.mul_assoc,hQ,Matrix.one_mul]
    _ = Matrix.trace N := by rw [Matrix.trace_mul_comm,hw,Matrix.mul_assoc,hA,Matrix.mul_one]

theorem basesArthurShape (hsh : StarShapeStatement.{u,g,r,i,o,w,t,v,k})
    (hd : DirectSumLStatement.{u}) (hp : B.Presents c.pres.residual) (U : InitialBases c) :
    InitialFamilyShape (F₀).F (F₀).E (associatedArtinRep (F₀).ψ₀) U.ρ
      (initialStrings c.X.φ₀) :=
  hsh hd c.blocks hp U.ρ U.second (initialBasesTrace c U)

end Langlands.Endoscopy.CoTempered
