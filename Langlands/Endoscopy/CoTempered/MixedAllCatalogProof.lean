import Langlands.Endoscopy.CoTempered.MixedAllCatalog
import Langlands.Endoscopy.CoTempered.MixedBlockShapeProof
import Langlands.Endoscopy.CoTempered.MixedKeyNames
import Langlands.Endoscopy.Parameter.ParityCharacterTwist
import Langlands.Endoscopy.Parameter.ParityChangeBasisProof
import Langlands.Endoscopy.Parameter.TemperedSpecialization

/-! # Twisted catalog entries on each side of the mixed comparison -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered.MixedAllCatalog
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet MainDiagram
open MixedKeyRows MixedAllSource MixedBlockShape
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u g r i o w t v k a l uc ul m z
set_option maxHeartbeats 3600000

section Tensor
open GlobalGL
variable {G : Type u} [Group G] [TopologicalSpace G]
    {m n : ℕ+} {φ : LRep nonarchimedean G m}
    {A : ARep nonarchimedean G (m.val * n.val)}

private theorem tempered_one (h : TensorFormula m n φ A.val) (hn : n.val = 1) :
    TemperedA A := by
  intro a
  refine Eq.trans ?_ (show A.val (1,1) = 1 from map_one _)
  apply Units.ext
  ext i j
  obtain ⟨⟨x,r⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨y,s⟩,rfl⟩ := finProdFinEquiv.surjective j
  have hs : s.val = 0 := by omega
  rw [h,h]
  simp only [arthurEntry,hs,hn,Nat.sub_self,pow_zero]

/-- At Arthur coordinate one a diagonal slice of the tensor matrix is the first factor. -/
private theorem bounded_first (h : TensorFormula m n φ A.val) : TemperedL φ := by
  let r : Fin n := ⟨0,n.pos⟩
  let j := fun i : Fin m => finProdFinEquiv (i,r)
  apply boundedOnWeil_of_continuous (φ.val.comp (MonoidHom.inl _ SL₂))
    (A.val.comp ((MonoidHom.inl _ SL₂).comp (MonoidHom.inl _ SL₂)))
    (fun M => M.submatrix j j) (continuous_id.matrix_submatrix j j) A.property.2
  intro w
  ext i k
  change (A.val ((w,1),1)).val (finProdFinEquiv (i,r)) (finProdFinEquiv (k,r)) =
    (φ.val (w,1)).val i k
  rw [h, ← arthurHom_apply, map_one, Units.val_one, Matrix.one_apply_eq, mul_one]

private theorem parity_of_class (D : ConjugationData G) {N N' : ℕ}
    {X : ARep nonarchimedean G N} {Y : ARep nonarchimedean G N'}
    (h : (⟨N,aClassOf X⟩ : Σ d, AClass nonarchimedean G d) = ⟨N',aClassOf Y⟩)
    (ε : ℂ) (hy : HasParity ((D.prodTrivial SL₂).prodTrivial SL₂) Y.val ε) :
    HasParity ((D.prodTrivial SL₂).prodTrivial SL₂) X.val ε := by
  have he : N = N' := congrArg Sigma.fst h
  subst N'
  have hc : aClassOf X = aClassOf Y := eq_of_heq (Sigma.mk.inj h).2
  obtain ⟨Q,hQ⟩ := Quotient.exact hc
  change ∀ z, Q * X.val z = Y.val z * Q at hQ
  have heq : Y.val = changeBasis X.val Q := by
    ext1 z
    change Y.val z = Q * X.val z * Q⁻¹
    rw [hQ z, mul_inv_cancel_right]
  rw [heq] at hy
  exact ((parityChangeBasis _ _ _ X.val Q).2.1 ε).mp hy

end Tensor

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {H : StarPlace.{u,t} V}
    (M : StarFieldModels H B)

private theorem shape_two (b : B.C.Block) (hb : B.C.arthurDim b = 2) :
    Nonempty (MixedOperators.Shape (M.rep b)) := by
  have ht := bounded_first (m := ⟨_,B.C.lPos b⟩) (n := ⟨_,B.C.arthurPos b⟩) (A := M.rep b) (M.tensor b)
  let φ := M.first b
  let Y : ARep nonarchimedean (weilSubgroup H.F H.E) (B.C.lDim b) :=
    ⟨inflateHom φ.val, ⟨φ.property.1, φ.property.2.1, φ.property.2.2.inflateHom⟩, ht⟩
  refine ⟨⟨_, B.C.lPos b, Y, fun _ => map_one φ.val, ?_, ?_⟩⟩
  · intro U hU
    exact eq_bot_or_top_of_span _ (span_of_isIrreducible φ.val (M.simple b)) U
      (fun g => hU (g,1))
  · intro w d a
    have h2 : (⟨_,B.C.arthurPos b⟩ : ℕ+) = (2 : ℕ+) := Subtype.ext hb
    refine (trace_tensorFormula (M.tensor b) (w,d) a).trans ?_
    exact congrArg (fun t => Matrix.trace (φ.val (w,d)).val * t)
      ((congrArg (fun n : ℕ+ => Matrix.trace (GlobalGL.arthurHom n a).val) h2).trans
        (trace_arthurHom_two a))

private theorem parity_list (R : MixedOperators.RowContext.{u,uc,ul} H.F H.E)
    (hr : R.lift = H.lift) {N : Multiset B.C.Block} {y : Key K} (q : B.Side y N)
    (hgood : ∀ b ∈ N, B.C.goodType (B.P y).group b)
    (ht : TwistAt M N q.factor.eta) :
    ∃ ε, ∀ b ∈ (B.P q.key).blocks, R.Parity (M.rep b) ε := by
  obtain ⟨χ,hc,hχ,hrep⟩ := ht
  let Δ := ((weilAction H.lift).prodTrivial SL₂).prodTrivial SL₂
  let η := χ.toMonoidHom.comp ((weilProj nonarchimedean _).comp (MonoidHom.fst _ SL₂))
  have hs : ∀ g, η (Δ.c g) = (η g)⁻¹ := fun g => hχ g.1.1
  refine ⟨M.sign (B.P y).group * (η Δ.d : ℂ), ?_⟩
  rw [q.eq,q.factor.twisted]
  intro b hb
  obtain ⟨b,hmem,rfl⟩ := Multiset.mem_map.mp hb
  have hpar := ((parityCharacterTwist _ Δ _ (M.rep b).val η hs).2.2.1 _).mpr
    ((M.good _ b).mp (hgood b hmem))
  have hp := parity_of_class (weilAction H.lift) (X := M.rep (B.C.twist q.factor.eta b))
    (Y := twistA χ hc (M.rep b)) (hrep b hmem) _ hpar
  unfold MixedOperators.RowContext.Parity
  rw [hr]
  revert hp
  cases H.lift <;> exact id

private theorem family_shape {n : ℕ} (e : Fin n → B.C.Block)
    (h : (∑ j, (B.C.arthurDim (e j) - 1)) ≤ 1) :
    (∀ j, TemperedA (M.rep (e j))) ∨ ∃ k, (∀ j, j ≠ k → TemperedA (M.rep (e j))) ∧
      Nonempty (MixedOperators.Shape (M.rep (e k))) := by
  by_cases he : ∃ k, B.C.arthurDim (e k) ≠ 1
  · obtain ⟨k,hk⟩ := he
    let f := fun j => B.C.arthurDim (e j) - 1
    have hk' := (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)).trans h
    have hp := B.C.arthurPos (e k)
    dsimp only [f] at hk'
    refine .inr ⟨k,?_,shape_two M _ (by omega)⟩
    intro j hj
    have hkj : (∑ i ∈ ({j,k} : Finset (Fin n)), f i) ≤ 1 :=
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans h
    rw [Finset.sum_pair hj] at hkj
    dsimp only [f] at hkj
    have hj' := B.C.arthurPos (e j)
    have hone : B.C.arthurDim (e j) = 1 := by omega
    exact tempered_one (m := ⟨_,B.C.lPos (e j)⟩) (n := ⟨_,B.C.arthurPos (e j)⟩)
      (A := M.rep (e j)) (M.tensor (e j)) hone
  · exact .inl fun j => tempered_one (m := ⟨_,B.C.lPos (e j)⟩) (n := ⟨_,B.C.arthurPos (e j)⟩)
      (A := M.rep (e j)) (M.tensor (e j))
      (Classical.byContradiction fun hj => he ⟨j,hj⟩)

private theorem side_of_le
    (hK : ChartedKeyChangeStatement.{u,uc,ul,t,v,k,i,g,r,o,a,m})
    (R : MixedOperators.RowContext.{u,uc,ul} H.F H.E) (hr : R.lift = H.lift)
    (D : B.Transfers.{t,v,k,i,g,r,o,a}) (J : B.Duality)
    {y : Key K} {N : Multiset B.C.Block} (q : B.Side y N) (a' : Key K)
    (hgood : ∀ b ∈ (B.P y).blocks, B.C.goodType (B.P y).group b)
    (hsum : ((B.P y).blocks.map (fun b => B.C.arthurDim b - 1)).sum = 1)
    (hle : N ≤ (B.P y).blocks) (hg : q.key.G = a'.G)
    (A : Input.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} M hK R D J q a') :
    MixedAllCharts.Side.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} hK R D J q.key a' := by
  obtain ⟨n,e,he,hcharts⟩ := A.charts
  obtain ⟨ε,hε⟩ := parity_list M R hr q (fun b hb => hgood b (Multiset.mem_of_le hle hb)) A.twist
  refine ⟨A.toGL,n,fun j => B.C.dim (e j),fun j => M.rep (e j),?_,
    fun j => Nat.mul_pos (B.C.lPos _) (B.C.arthurPos _),⟨ε,?_⟩,family_shape M e ?_,hcharts⟩
  · rw [← hg, ← B.degree, ECR.Catalog.dimension, ← he, Multiset.map_map]
    rfl
  · intro j
    apply hε
    rw [← he]
    exact Multiset.mem_map.mpr ⟨j,Finset.mem_val.mpr (Finset.mem_univ j),rfl⟩
  · let f := fun b => B.C.arthurDim b - 1
    change (Finset.univ.val.map (f ∘ e)).sum ≤ 1
    rw [← Multiset.map_map,he,q.eq,q.factor.twisted,Multiset.map_map]
    have heq : f ∘ B.C.twist q.factor.eta = f := by
      funext b
      simp only [Function.comp_apply, f, B.twist_arthur _ q.factor.isCharacter]
    rw [heq]
    obtain ⟨N',hN'⟩ := exists_add_of_le hle
    rw [hN',Multiset.map_add,Multiset.sum_add] at hsum
    exact (Nat.le_add_right _ _).trans hsum.le

private theorem total (P : ECR.Parameter.{t,v,k,i} B.C) (s : A P.I) :
    P.plus s + P.minus s = P.blocks := by
  have h : (Finset.univ.filter fun j => s j = 0).val +
      (Finset.univ.filter fun j => s j ≠ 0).val = Finset.univ.val :=
    Multiset.filter_add_not (fun j => s j = 0) _
  rw [ECR.Parameter.plus, ECR.Parameter.minus, add_right_comm, add_assoc P.bad,
    ← Multiset.map_add, h]
  rfl

/-- Apply the same bound on Arthur dimensions to both ordered factors. -/
theorem allCatalog : AllCatalogStatement.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,m,z} := by
  intro hK V _ _ K B D Λ S W _ O ok c I X P T M C line hline R hr J s
  have good : ∀ b ∈ (B.P P.y).blocks, B.C.goodType (B.P P.y).group b := by
    have hgl (j) : B.C.goodType (B.P P.y).group (P.q.gl j) := by
      rw [P.gl' j, ← P.gl' T.new.val]
      exact T.new.property
    rw [P.q.blocks]
    intro b hb
    rcases Multiset.mem_add.mp hb with hb|hb
    · rcases Multiset.mem_add.mp hb with hb|hb
      · rw [ECR.Parameter.blocks,ECR.Catalog.expand,P.pure',Multiset.map_zero,
          zero_add,add_zero] at hb
        obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hb
        rw [← P.q.keeps]
        exact (B.P P.y).good _
      · obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hb
        exact hgl j
    · obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hb
      rw [Function.comp_apply,P.q.selfDual]
      exact hgl j
  have excess : ((B.P P.y).blocks.map (fun b => B.C.arthurDim b - 1)).sum = 1 := by
    rw [P.ambient']
    simp [MixedReplacement.ambient, MixedReplacement.plus, MixedReplacement.minus,
      MixedBlocks.residual, Multiset.map_map, C.adim, hline]
  have htotal := total (B := B) (B.P P.y) s
  constructor
  · exact side_of_le M hK R hr D J (D.choice P.y s).pos _ good excess
      (le_self_add.trans_eq htotal)
  · exact side_of_le M hK R hr D J (D.choice P.y s).neg _ good excess
      (le_add_self.trans_eq htotal)

end Langlands.Endoscopy.CoTempered.MixedAllCatalog
