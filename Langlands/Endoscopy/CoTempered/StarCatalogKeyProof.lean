import Langlands.Endoscopy.CoTempered.StarCatalogKey
import Langlands.Endoscopy.CoTempered.JacquetDeterminant
import Langlands.Endoscopy.Parameter.Diagonal
import Langlands.Endoscopy.CoTempered.GoodPartKeysProof

/-! # Construction in the smaller classical group -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Matrix PacketCoordinates
open scoped Classical
universe u v k i g r o t

namespace StarCatalogKey
private def coeff {α : Type*} (s : Multiset α) : α →₀ ℂ :=
  (s.map fun x => Finsupp.single x (1 : ℂ)).sum

private theorem eval_coeff {α δ : Type*} (f : α → δ → ℂ) (s : Multiset α) (z : δ) :
    Finsupp.linearCombination ℂ f (coeff s) z = (s.map fun x => f x z).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [coeff]
  | cons x s ih =>
    simp only [coeff, Multiset.map_cons, Multiset.sum_cons, map_add,
      Finsupp.linearCombination_single, one_smul, Pi.add_apply] at ih ⊢
    rw [ih]

private theorem coeff_apply {α : Type*} (s : Multiset α) (x : α) :
    coeff s x = (s.count x : ℂ) := by
  induction s using Multiset.induction_on with
  | empty => simp [coeff]
  | cons y s ih =>
    simp only [coeff, Multiset.map_cons, Multiset.sum_cons, Finsupp.add_apply,
      Multiset.count_cons, Finsupp.single_apply, Nat.cast_add] at ih ⊢
    rw [ih, add_comm]
    by_cases h : x = y <;> simp [h, Ne.symm]

private theorem blocks_eq {α δ : Type*} {f : α → δ → ℂ} (h : LinearIndependent ℂ f)
    (s t : Multiset α) (he : ∀ z, (s.map fun x => f x z).sum = (t.map fun x => f x z).sum) :
    s = t := by
  have hc : coeff s = coeff t := h (by funext z; rw [eval_coeff, eval_coeff, he])
  apply Multiset.ext.mpr
  intro x
  have hh := congrArg (fun q : α →₀ ℂ => q x) hc
  simp only [coeff_apply] at hh
  exact_mod_cast hh

private theorem trace_eq {n : ℕ} {a b g : ComplexGL n} (h : g * a = b * g) :
    Matrix.trace a.val = Matrix.trace b.val := by
  calc
    _ = Matrix.trace (g⁻¹ * (b * g)).val := by rw [← h, inv_mul_cancel_left]
    _ = Matrix.trace ((b * g) * g⁻¹).val := Matrix.trace_mul_comm _ _
    _ = _ := by rw [mul_inv_cancel_right]

private theorem enumerate {α : Type*} (s : Multiset α) :
    ∃ (n : ℕ) (a : Fin n → α), s = Finset.univ.val.map a := by
  refine ⟨s.toList.length, s.toList.get, ?_⟩
  rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]

private theorem lengthOne (t : SL₂) (i j : Fin ((1 : ℕ+) : ℕ)) :
    GlobalGL.arthurEntry 1 t i j = 1 := by
  change Fin 1 at i j
  fin_cases i
  fin_cases j
  simp [GlobalGL.arthurEntry]

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,k,i,g,r,o} K} {V : Type t} [Group V] [TopologicalSpace V]
    {ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)}

private theorem block_trace (M : B.TensorCatalog ρ) (G : Index (Quadratic W))
    (e : G.extension = K) (b : B.C.Block) (h : B.C.arthurDim b = 1)
    (z : ASource nonarchimedean G.Weil) :
    trace ((diagonalD (B.block G e b)).val z).val = trace ((B.block G e b).val z).val := by
  have hl : (M.shape b).2.2 = 1 := Subtype.ext ((M.adim b).symm.trans h)
  have hc (a : SL₂) : PacketTable.TensorCatalog.slTrace 1 a = 1 := by
    unfold PacketTable.TensorCatalog.slTrace
    exact (Finset.sum_congr rfl (fun j _ => lengthOne a j j)).trans (by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
      change (1 : ℕ) • (1 : ℂ) = 1
      exact one_smul _ _)
  rcases z with ⟨⟨w,d⟩,a⟩
  have tr (c : SL₂) := M.toBlockModels.trace G e b (M.weil G e w) d c
  simp only [MulEquiv.symm_apply_apply, M.tensor_trace,hl,hc] at tr
  exact (tr d).trans (tr a).symm

private theorem diagonal_parity (G : Index (Quadratic W)) {n : ℕ}
    (P : ARep nonarchimedean G.Weil n) (h : HasParity (familyConj G) P.val G.blockSign) :
    HasParity (familyConj G) (diagonalD P).val G.blockSign := by
  cases G <;> obtain ⟨hs, X, ⟨hn, hi⟩, hp⟩ := h <;>
    refine ⟨hs,X,⟨hn,?_⟩,hp⟩ <;> rintro ⟨⟨w,d⟩,a⟩ x y <;> exact hi ((w,d),d) x y

private theorem sign (G : Index (Quadratic W)) : G.blockSign = 1 ∨ G.blockSign = -1 := by
  cases G with
  | unitary E n =>
    rw [Index.blockSign,neg_one_pow_eq_pow_mod_two]
    rcases Nat.mod_two_eq_zero_or_one (n+1) with h|h <;> simp [h]
  | _ => simp [Index.blockSign]

private theorem unitary (gram : ParityMatrixStatement.{u}) (E : Quadratic W) (n : ℕ)
    (P : ARep nonarchimedean (Index.unitary E n).Weil (Index.unitary E n).degree)
    (h : HasParity (familyConj (Index.unitary E n)) P.val (Index.unitary E n).blockSign) :
    (Index.unitary E n).Fits P.val := by
  by_cases hn : n = 0
  · subst n
    apply (gram _ (quadraticAction E) 0 P.val ((-1 : ℂ) ^ (0 - 1 : ℕ))).mpr
    refine ⟨by simp,1,fun _ => Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  rw [Index.unitary_blockSign E n hn] at h
  exact h

private theorem target (gram : ParityMatrixStatement.{u}) (x : Key K)
    (s : Multiset B.C.Block) (bal : x.G.degree % 2 = B.C.dimension s % 2)
    (det : B.OrdinaryDeterminants) (hd : K = none → B.C.det s = B.C.det (B.P x).blocks)
    (p : B.Presents x) :
    ∃ (H : Index (Quadratic W)) (f : H.extension = K), x.G.SameFamily H ∧ H.degree = B.C.dimension s ∧
      ∀ Φ : ARep nonarchimedean H.Weil H.degree, HasParity (familyConj H) Φ.val H.blockSign →
      (∀ z, (Φ.val z).val.det = B.blockDet H f s ((z.1.1,z.1.2),z.1.2)) → H.Fits Φ.val := by
  obtain ⟨σ,hs,fit⟩ := x.ψ.property
  have eq (hk : K = none) (H : Index (Quadratic W)) (f : H.extension = K) (v : H.Weil)
      (w : x.G.Weil) (hw : ground H v = ground x.G w) (d : SL₂) :
      B.blockDet H f s ((v,d),d) = (σ.val ((w,d),d)).val.det := by
    obtain ⟨q,_,hq⟩ := det hk
    rw [← hq,hw,hd hk,hq x.G x.field_eq,p.blockDet_eq σ hs]
  clear hd p hs det
  obtain ⟨G,e,ψ⟩ := x
  change G.degree % 2 = _ at bal
  let n := B.C.dimension s / 2
  cases G with
  | oddSO m =>
    refine ⟨.oddSO n,e,trivial,?_,fun Φ hp h => ⟨hp,?_⟩⟩
    · simp only [Index.degree] at bal ⊢
      dsimp [n]; omega
    · apply MonoidHom.ext
      rintro ⟨⟨w,d⟩,a⟩
      apply Units.ext
      exact (h _).trans ((eq e.symm (.oddSO n) e w w rfl d).trans
        (congrArg Units.val (DFunLike.congr_fun fit.2 ((w,d),d))))
  | sp m =>
    refine ⟨.sp n,e,trivial,?_,fun Φ hp h => ⟨hp,?_⟩⟩
    · simp only [Index.degree] at bal ⊢
      dsimp [n]; omega
    · apply MonoidHom.ext
      rintro ⟨⟨w,d⟩,a⟩
      apply Units.ext
      exact (h _).trans ((eq e.symm (.sp n) e w w rfl d).trans
        (congrArg Units.val (DFunLike.congr_fun fit.2 ((w,d),d))))
  | evenO m η valid =>
    have dim : 2 * n = B.C.dimension s := by
      simp only [Index.degree] at bal
      dsimp [n]; omega
    have hn : n = 0 → η = none := by
      intro zero
      have empty := blocks_eq_zero_of_dimension_eq_zero (B := B) s (by omega)
      cases η with
      | none => rfl
      | some q =>
        obtain ⟨w,hw⟩ := q.property.2.1
        have he := (eq e.symm (.evenO m (some q) valid) e w w rfl 1).trans
          (congrArg Units.val (DFunLike.congr_fun fit.2 ((w,1),1)))
        rw [empty] at he
        exact False.elim (hw (Units.ext (he.symm.trans (by simp [PacketTable.blockDet]))))
    refine ⟨.evenO n η hn,e,rfl,dim,fun Φ hp h => ⟨hp,?_⟩⟩
    apply MonoidHom.ext
    rintro ⟨⟨w,d⟩,a⟩
    apply Units.ext
    have he := (h ((w,d),a)).trans ((eq e.symm (.evenO n η hn) e w w rfl d).trans
      (congrArg Units.val (DFunLike.congr_fun fit.2 ((w,d),d))))
    cases η <;> exact he
  | unitary E m =>
    exact ⟨.unitary E (B.C.dimension s),e,rfl,rfl,fun Φ hp _ => unitary gram _ _ Φ hp⟩

end StarCatalogKey
open StarCatalogKey

set_option maxHeartbeats 2400000 in
theorem starCatalogKey : StarCatalogKeyStatement.{u,v,k,i,g,r,o,t} := by
  intro assembly direct gram index W _ _ K B V _ _ ρ M A det presents x s good bal hd
  have cat := M.catalogConditions A
  obtain ⟨H,f,same,dim,fit⟩ := target gram x s bal det hd (presents x)
  obtain ⟨ψ,_⟩ := index H
  let y₀ : Key K := ⟨H,f,ψ⟩
  obtain ⟨m,b,eb⟩ := enumerate s
  have mem (j : Fin m) : b j ∈ s := eb.symm ▸ Multiset.mem_map.mpr ⟨j,Finset.mem_univ j,rfl⟩
  have sum : (∑ j, B.C.dim (b j)) = H.degree := by
    rw [dim,eb,ECR.Catalog.dimension,Multiset.map_map]
    rfl
  have parity : ∀ j, HasParity (familyConj H) (diagonalD (B.block H f (b j))).val H.blockSign := by
    intro j
    apply diagonal_parity
    apply (M.good y₀ (b j)).mp
    exact (cat.good x y₀ same (by change _ = H.degree % 2; rw [dim,bal]) _).mp (good _ (mem j)).2
  obtain ⟨Φ,ht,hp,tr,dt⟩ := assembly direct gram (familyConj H) H.blockSign (sign H)
    (fun j => diagonalD (B.block H f (b j))) (fun _ => diagonalD_tempered _) parity sum
  have fits : H.Fits Φ.val := fit Φ hp (by
    intro z
    rw [dt,PacketTable.blockDet,eb,Multiset.map_map]
    rfl)
  let y : Key K := ⟨H,f,⟨aClassOf Φ, Φ, rfl, fits⟩⟩
  have eq : (B.P y).blocks = s := by
    obtain ⟨τ,hτ,tτ⟩ := (presents y).1
    change aClassOf τ = aClassOf Φ at hτ
    obtain ⟨g,hg⟩ := Quotient.exact hτ
    apply blocks_eq (cat.independent H f)
    intro z
    refine (tτ z).symm.trans ((trace_eq (hg z)).trans ((tr z).trans ?_))
    rw [eb,Multiset.map_map]
    exact Finset.sum_congr rfl fun j _ => block_trace M H f (b j) (good _ (mem j)).1 z
  refine ⟨y,same,⟨Φ,rfl,ht⟩,?_,eq⟩
  apply Multiset.eq_zero_of_forall_notMem
  intro c hc
  have hmem : c ∈ s := by
    rw [← eq]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hc)))
  exact ((B.P y).other c hc).1 ((cat.good x y same (by change _ = H.degree % 2; rw [dim,bal]) c).mp
    (good c hmem).2)

end Langlands.Endoscopy.CoTempered
