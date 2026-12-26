import Langlands.Endoscopy.Classification.TensorRange
import Langlands.Endoscopy.Parameter.HyperbolicPairProof

/-! # Standard range from actual block models -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Parameter Parameter.LocalKind Parameter.HyperbolicPair CoTempered
open CoTempered.PacketCoordinates PacketTable Matrix
open scoped Classical
universe u v w i g r o l

namespace TensorRange
section DualPair
variable {Γ : Type u} [Group Γ] {D : ConjugationData Γ} {ε : ℂ}
    {m n : ℕ} {σ : Γ →* ComplexGL m} {τ : Γ →* ComplexGL n}

private abbrev reorder := reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := m) (n := n))

private theorem gram {P Q : Γ →* ComplexGL m} {A : ComplexGL m}
    (h : ∀ g, A.val * (Q g).val = (((P (D.c g))⁻¹).val)ᵀ * A.val) (g : Γ) :
    (P (D.c g)).valᵀ * A.val * (Q g).val = A.val := by
  rw [mul_assoc, h, ← mul_assoc, ← transpose_mul]
  simp

private theorem dualDet (h : DualModels (.untwisted Γ) σ τ) (g : Γ) :
    (σ g).val.det * (τ g).val.det = 1 := by
  obtain ⟨R,e,A,hA⟩ := h
  obtain ⟨rfl,hR⟩ := Sigma.mk.inj e
  cases eq_of_heq hR
  have eq : (σ g).valᵀ * A.val * (τ g).val = A.val := gram hA g
  have det := congrArg Matrix.det eq
  rw [det_mul, det_mul, det_transpose, mul_comm (σ g).val.det, mul_assoc] at det
  exact mul_left_cancel₀ ((isUnit_iff_isUnit_det _).mp A.isUnit).ne_zero (det.trans (mul_one _).symm)

/-- The off-diagonal form for a pair of dual models need not identify either
summand with its own conjugate dual. -/
private theorem dualParity (he : ε = 1 ∨ ε = -1) (h : DualModels D σ τ) :
    HasMatrixParity D (sumGL.comp (σ.prod τ)) ε := by
  obtain ⟨R,e,A,hA⟩ := h
  obtain ⟨rfl,hR⟩ := Sigma.mk.inj e
  cases eq_of_heq hR
  have ha := gram hA
  let B := ε • (A.val * (τ D.d).val)ᵀ
  have hu : IsUnit B := by
    unfold B
    rcases he with rfl|rfl <;> simp
  have hb (g : Γ) : (τ (D.c g)).valᵀ * B * (σ g).val = B := by
    let z := D.c.symm g
    have hz : D.c z = g := D.c.apply_symm_apply _
    have eq : D.d * D.c g = z * D.d := by
      rw [← hz, D.twice, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    have eq' : (τ D.d).val * (τ (D.c g)).val = (τ z).val * (τ D.d).val := by
      change (τ D.d * τ (D.c g)).val = (τ z * τ D.d).val
      rw [← map_mul, eq, map_mul]
    have hi := ha z
    rw [hz] at hi
    unfold B
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    apply transpose_injective
    rw [transpose_mul, transpose_mul, transpose_transpose, transpose_transpose, mul_assoc A.val,
      eq', ← mul_assoc A.val, ← mul_assoc, ← mul_assoc, hi]
  have hp : A.valᵀ = ε • (B * (σ D.d).val) := by
    have hi := ha D.d
    rw [D.fixed] at hi
    unfold B
    rw [transpose_mul, smul_mul_assoc, smul_smul]
    have ee : ε * ε = 1 := by rcases he with rfl|rfl <;> simp
    rw [ee, one_smul]
    simpa [transpose_mul, mul_assoc] using (congrArg Matrix.transpose hi).symm
  let J : ComplexGL (n+n) := ⟨reorder (fromBlocks 0 A.val B 0),
    reorder (fromBlocks 0 hu.unit.inv A.inv 0), by
      rw [← map_mul, fromBlocks_multiply, show B * hu.unit.inv = 1 from hu.unit.val_inv]
      simp, by
      rw [← map_mul, fromBlocks_multiply, show hu.unit.inv * B = 1 from hu.unit.inv_val]
      simp⟩
  refine ⟨he, J, ?_, ?_⟩
  · intro g
    change reorder (fromBlocks (σ (D.c g)).val 0 0 (τ (D.c g)).val)ᵀ *
      reorder (fromBlocks 0 A.val B 0) * reorder (fromBlocks (σ g).val 0 0 (τ g).val) = _
    rw [fromBlocks_transpose, transpose_zero, ← map_mul, ← map_mul,
      fromBlocks_multiply, fromBlocks_multiply]
    simp only [mul_zero, zero_mul, add_zero, zero_add, ha, hb]
    rfl
  · change reorder (fromBlocks 0 A.val B 0)ᵀ = ε •
      (reorder (fromBlocks 0 A.val B 0) * reorder (fromBlocks (σ D.d).val 0 0 (τ D.d).val))
    rw [← map_mul, ← map_smul, fromBlocks_multiply, fromBlocks_transpose, fromBlocks_smul]
    have ht : Bᵀ = ε • (A.val * (τ D.d).val) := by
      unfold B
      rw [transpose_smul, transpose_transpose]
    simp only [zero_mul, mul_zero, zero_add, add_zero, transpose_zero, smul_zero, ht, hp]

end DualPair

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {V : Type l} [Group V] [TopologicalSpace V]
    {ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)} (M : B.TensorCatalog ρ)

private theorem sign (G : Index (Quadratic W)) : G.blockSign = 1 ∨ G.blockSign = -1 := by
  cases G <;> simp only [Index.blockSign] <;> try simp
  rename_i E n
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (n+1) with h|h <;> simp [h]

private def zeroRep (U : Type u) [Group U] [TopologicalSpace U] : ARep nonarchimedean U 0 := by
  refine ⟨1,⟨?_,?_,?_⟩,?_⟩
  · intro w
    rw [Subsingleton.elim (Matrix.toLin' _) 0]
    exact Module.End.isSemisimple_zero
  · exact continuous_const
  · intro i; exact Fin.elim0 i
  · change IsCompact (closure (Set.range fun _ : U => (1 : ComplexGL 0)))
    simp

private def Realizes (B : PacketTable.{u,v,w,i,g,r,o} K) (G : Index (Quadratic W))
    (e : G.extension = K) (L : Multiset B.C.Block) : Prop :=
  ∀ n, B.C.dimension L = n → ∃ P : ARep nonarchimedean G.Weil n,
    HasMatrixParity (familyConj G) P.val G.blockSign ∧
    (∀ z, trace (P.val z).val = (L.map fun b => trace ((B.block G e b).val z).val).sum) ∧
    (∀ z, (P.val z).val.det = B.blockDet G e L z)

variable {G : Index (Quadratic W)} {e : G.extension = K}
    {L J : Multiset B.C.Block}

private theorem Realizes.add (hL : Realizes B G e L) (hJ : Realizes B G e J) :
    Realizes B G e (L + J) := by
  intro n hn
  have eq : n = B.C.dimension L + B.C.dimension J := by
    simp only [← hn, ECR.Catalog.dimension, Multiset.map_add, Multiset.sum_add]
  clear hn; subst n
  obtain ⟨P,hP,tP,dP⟩ := hL _ rfl
  obtain ⟨Q,hQ,tQ,dQ⟩ := hJ _ rfl
  have hs := sumParity hP hQ
  refine ⟨sumRep P Q, hs, ?_, ?_⟩
  · intro z
    change trace (sumGL (P.val z,Q.val z)).val = _
    rw [sumTrace,tP,tQ,Multiset.map_add,Multiset.sum_add]
  · intro z
    change (sumGL (P.val z,Q.val z)).val.det = _
    rw [sumDet,dP,dQ]
    simp only [blockDet, Multiset.map_add, Multiset.prod_add]

private theorem empty : Realizes B G e 0 := by
  intro n hn
  have h : n = 0 := by simp [← hn, ECR.Catalog.dimension]
  clear hn; subst n
  refine ⟨zeroRep G.Weil, ⟨sign G, 1, fun _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
    fun z => ?_, fun z => ?_⟩
  · simp [trace]
  · simp [blockDet]

private theorem goodSum (hg : ∀ b ∈ L, HasParity (familyConj G) (B.block G e b).val G.blockSign) :
    Realizes B G e L := by
  induction L using Multiset.induction_on with
  | empty => exact empty
  | cons b L ih =>
    have hb : Realizes B G e {b} := by
      intro n hn
      have h : n = B.C.dim b := by simp [← hn, ECR.Catalog.dimension]
      clear hn; subst n
      exact ⟨B.block G e b, (parityMatrix _ _ _ _ _).mp (hg b (by simp)), fun _ => by simp,
        fun _ => by simp [blockDet]⟩
    rw [← Multiset.singleton_add]
    exact hb.add (ih fun c hc => hg c (Multiset.mem_cons_of_mem hc))

include M in
private theorem pairSum (G : Index (Quadratic W)) (e : G.extension = K) (J : Multiset B.C.Block) :
    Realizes B G e (J + J.map B.C.dualConj) := by
  induction J using Multiset.induction_on with
  | empty => simpa using (empty (B := B) (e := e))
  | cons b J ih =>
    have hb : Realizes B G e ({b} + {B.C.dualConj b}) := by
      intro n hn
      have h : n = B.C.dim b + B.C.dim (B.C.dualConj b) := by
        simp [← hn, ECR.Catalog.dimension]
      clear hn; subst n
      let P := B.block G e b
      let Q := B.block G e (B.C.dualConj b)
      refine ⟨sumRep P Q,dualParity (sign G) (M.dual G e b),?_,?_⟩
      · intro z
        change trace (sumGL (P.val z,Q.val z)).val = _
        rw [sumTrace]
        simp [P,Q]
      · intro z
        change (sumGL (P.val z,Q.val z)).val.det = _
        rw [sumDet]
        simp [P,Q,blockDet]
    rw [Multiset.map_cons, ← Multiset.singleton_add, ← Multiset.singleton_add, add_add_add_comm]
    exact hb.add ih

include M in
private theorem realize (x : Key K) (hL : (B.P x).GoodAndPaired L) :
    Realizes B x.G x.field_eq L := by
  obtain ⟨R,J,hg,rfl⟩ := hL
  rw [add_assoc]
  exact (goodSum (fun b hb => (M.good x b).mp (hg b hb))).add (pairSum M _ _ J)

private def expected (G : Index (Quadratic W)) : ASource nonarchimedean G.Weil →* ℂˣ := by
  cases G with
  | evenO _ η _ => exact discriminant η
  | _ => exact 1

private theorem det_of_fits (P : ARep nonarchimedean G.Weil G.degree) (h : G.Fits P.val)
    (he : G.extension = none) (z) : (P.val z).val.det = (expected G z : ℂ) := by
  cases G <;> simp only [Index.extension, reduceCtorEq] at he
  all_goals exact congrArg Units.val (DFunLike.congr_fun h.2 z)

private theorem fits_of (G : Index (Quadratic W)) (P : ARep nonarchimedean G.Weil G.degree)
    (hp : HasMatrixParity (familyConj G) P.val G.blockSign)
    (hd : G.extension = none → ∀ z, (P.val z).val.det = (expected G z : ℂ)) : G.Fits P.val := by
  have h := (parityMatrix _ _ _ _ _).mpr hp
  cases G with
  | unitary E n =>
    by_cases hn : n = 0
    · subst n
      apply (parityMatrix _ _ _ _ _).mpr
      exact ⟨.inl (by norm_num),1,fun _ => Subsingleton.elim _ _,Subsingleton.elim _ _⟩
    · rw [Index.unitary_blockSign E n hn] at h
      exact h
  | _ => exact ⟨h, MonoidHom.ext fun z => Units.ext (hd rfl z)⟩

private theorem det_of_trace (ss : SemisimpleParameters K) (e : G.extension = K)
    (P Q : ARep nonarchimedean G.Weil G.degree)
    (h : ∀ z, trace (P.val z).val = trace (Q.val z).val) (z) :
    (P.val z).val.det = (Q.val z).val.det := by
  have hc : (matrixObject P.val).representation.character =
      (matrixObject Q.val).representation.character := by
    funext t
    change LinearMap.trace ℂ _ (toLin' (P.val t).val) = LinearMap.trace ℂ _ (toLin' (Q.val t).val)
    rw [trace_toLin'_eq, trace_toLin'_eq, h]
  obtain ⟨f⟩ := GaloisRepresentation.QuadraticFrobeniusPatching.equiv_of_character_eq
    (ss G e P) (ss G e Q) hc
  let U : ComplexGL G.degree := GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv f.toLinearEquiv)
  have hu : U * P.val z = Q.val z * U := by
    apply GeneralLinearGroup.toLin.injective
    rw [map_mul, map_mul, show GeneralLinearGroup.toLin U = _ from
      GeneralLinearGroup.toLin.apply_symm_apply _]
    exact Units.ext (f.isIntertwining' z)
  have hd := congrArg GeneralLinearGroup.det hu
  rw [map_mul, map_mul, mul_comm _ (GeneralLinearGroup.det U)] at hd
  exact congrArg Units.val (mul_left_cancel hd)

private theorem traceAt (x : Key K) (h : B.Presents x)
    (P : ARep nonarchimedean x.G.Weil x.G.degree) (eq : aClassOf P = x.ψ.val) (z) :
    trace (P.val z).val = ((B.P x).blocks.map fun b =>
      trace ((B.block x.G x.field_eq b).val z).val).sum := by
  obtain ⟨Q, ht, tr⟩ := h.1
  obtain ⟨a, ha⟩ : ∃ a : ComplexGL x.G.degree, ∀ z, a * P.val z = Q.val z * a :=
    Quotient.exact (eq.trans ht.symm)
  have hz : Q.val z = a * P.val z * a⁻¹ := by rw [ha, mul_inv_cancel_right]
  rw [← tr, hz, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← mul_assoc]
  simp

include M in
private theorem tableDet (ss : SemisimpleParameters K) (x : Key K) (h : B.Presents x)
    (he : x.G.extension = none) (z) :
    B.blockDet x.G x.field_eq (B.P x).blocks z = (expected x.G z : ℂ) := by
  have hL : (B.P x).GoodAndPaired (B.P x).blocks := by
    refine ⟨Finset.univ.val.map (B.P x).block, (B.P x).bad, ?_, ?_⟩
    · intro b hb
      obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hb
      exact (B.P x).good j
    · rw [ECR.Parameter.blocks,ECR.Catalog.expand,add_comm (B.P x).bad]
  obtain ⟨P,_,ht,hd⟩ := realize M x hL _ (B.degree x)
  obtain ⟨Q,hQ,hfit⟩ := x.ψ.property
  rw [← hd,det_of_trace ss x.field_eq P Q
    (fun t => (ht t).trans (traceAt x h Q hQ t).symm), det_of_fits Q hfit he]

private theorem rankSign {H : Index (Quadratic W)} (hs : RankChange G H) :
    G.blockSign = H.blockSign := by
  obtain ⟨h,m,hd⟩ := hs
  cases G <;> cases H <;> simp only [Index.SameFamily] at h
  all_goals try rfl
  simp only [Index.degree] at hd
  simp only [Index.blockSign, hd, pow_add, pow_mul]
  norm_num

/-- A condition on the character in ground coordinates, with the standard
determinant imposed in ordinary families. The degree and sign are free. -/
private def Carries (G : Index (Quadratic W)) (n : ℕ) (s : ℂ)
    (T : W → SL₂ → SL₂ → ℂ → Prop) : Prop :=
  ∃ P : ARep nonarchimedean G.Weil n, HasMatrixParity (familyConj G) P.val s ∧
    (G.extension = none → ∀ z, (P.val z).val.det = (expected G z : ℂ)) ∧
    ∀ w d a, T (ground G w) d a (trace (P.val ((w,d),a)).val)

private theorem changeIndex {H : Index (Quadratic W)} (hf : G.SameFamily H)
    (n : ℕ) (s : ℂ) (T : W → SL₂ → SL₂ → ℂ → Prop) :
    Carries G n s T ↔ Carries H n s T := by
  cases G <;> cases H <;> simp only [Index.SameFamily] at hf
  all_goals subst_vars; rfl

include M in
private theorem lower {H : Index (Quadratic W)} (e : G.extension = K) (f : H.extension = K)
    (hs : RankChange G H) (L : Multiset B.C.Block) (hR : Realizes B G e L)
    (hn : B.C.dimension L = H.degree)
    (hd : G.extension = none → ∀ z, B.blockDet G e L z = (expected G z : ℂ)) :
    ∃ Q : ARep nonarchimedean H.Weil H.degree, H.Fits Q.val ∧
      ∀ z, trace (Q.val z).val = (L.map fun b => trace ((B.block H f b).val z).val).sum := by
  obtain ⟨P,hp,ht,hdet⟩ := hR _ hn
  have he : G.extension = none → ∀ z, (P.val z).val.det = (expected G z : ℂ) :=
    fun h z => (hdet z).trans (hd h z)
  rw [rankSign hs] at hp
  let T := fun (v : W) (d a : SL₂) (t : ℂ) => ∀ w : H.Weil, v = ground H w →
    t = (L.map fun b => trace ((B.block H f b).val ((w,d),a)).val).sum
  have hT : Carries G H.degree H.blockSign T := by
    refine ⟨P,hp,he,fun w d a v hw => ?_⟩
    rw [ht]
    exact congrArg (fun a : B.C.Block → ℂ => (L.map a).sum)
      (funext fun b => M.trace_ground G H e f b w v hw d a)
  obtain ⟨Q,hp',he',ht'⟩ := (changeIndex hs.same _ _ T).mp hT
  exact ⟨Q,fits_of H Q hp' he',fun z => ht' z.1.1 z.1.2 z.2 z.1.1 rfl⟩

private theorem recover {α β : Type*} (f : α → β → ℂ) (hf : LinearIndependent ℂ f)
    {s t : Multiset α} (h : ∀ z, (s.map (fun b => f b z)).sum = (t.map (fun b => f b z)).sum) :
    s = t := by
  let m := fun l : Multiset α => (l.map fun a => Finsupp.single a (1 : ℂ)).sum
  have eval (l : Multiset α) (z : β) : Finsupp.linearCombination ℂ f (m l) z =
      (l.map fun b => f b z).sum := by
    induction l using Multiset.induction_on with
    | empty => simp [m]
    | cons a l ih => simp [m] at ih ⊢; exact ih
  have eq : m s = m t := hf (funext fun z => (eval s z).trans ((h z).trans (eval t z).symm))
  have count (l : Multiset α) (a : α) : m l a = (l.count a : ℂ) := by
    induction l using Multiset.induction_on with
    | empty => simp [m]
    | cons b l ih =>
      simp only [m, Multiset.map_cons, Multiset.sum_cons, Finsupp.add_apply,
        Multiset.count_cons, Nat.cast_add] at ih ⊢
      rw [ih, add_comm]
      by_cases e : a = b <;> simp [e]
  exact Multiset.ext.mpr fun a => Nat.cast_injective (R := ℂ) ((count s a).symm.trans
    ((congrArg (fun x : α →₀ ℂ => x a) eq).trans (count t a)))

private theorem field_eq {H : Index (Quadratic W)} (hs : G.SameFamily H) :
    H.extension = G.extension := by
  cases G <;> cases H <;> simp only [Index.SameFamily] at hs
  all_goals subst_vars; rfl

include M in
private theorem range (A : PacketCoordinates B) (ss : SemisimpleParameters K)
    (hd : B.OrdinaryDeterminants) (pres : ∀ x, B.Presents x)
    (x : Key K) (H : Index (Quadratic W)) (hs : RankChange x.G H)
    (L : Multiset B.C.Block) (hg : (B.P x).GoodAndPaired L)
    (hn : B.C.dimension L = H.degree)
    (hc : K = none → B.C.det L = B.C.det (B.P x).blocks) :
    ∃ y : Key K, y.G = H ∧ (B.P y).blocks = L := by
  have f := (field_eq hs.same).trans x.field_eq
  obtain ⟨Q, hQ, ht⟩ := lower M x.field_eq f hs L (realize M x hg) hn (by
    rintro he ⟨⟨w,d⟩,a⟩
    have hk := x.field_eq.symm.trans he
    obtain ⟨q, _, hq⟩ := hd hk
    rw [← hq, hc hk, hq x.G x.field_eq, tableDet M ss x (pres x) he])
  let y : Key K := ⟨H,f,⟨aClassOf Q,Q,rfl,hQ⟩⟩
  refine ⟨y,rfl,recover _ ((M.catalogConditions A).independent H f) ?_⟩
  intro z
  exact (traceAt y (pres y) Q rfl z).symm.trans (ht z)

private theorem ordinaryEmpty (hd : B.OrdinaryDeterminants) (hk : K = none) :
    B.C.det 0 = 1 := by
  obtain ⟨q, hsurj, hq⟩ := hd hk
  let G : Index (Quadratic W) := .oddSO 0
  have e : G.extension = K := hk.symm
  apply MonoidHom.ext
  intro a
  obtain ⟨w,rfl⟩ := hsurj a
  apply Units.ext
  change (B.C.det 0 (q (ground G w)) : ℂ) = 1
  rw [hq G e 0 w 1 1]
  simp [blockDet]

include M in
private theorem ordinaryPair (hd : B.OrdinaryDeterminants) (hk : K = none)
    (L J : Multiset B.C.Block) : B.C.det (L + J + J.map B.C.dualConj) = B.C.det L := by
  obtain ⟨q, hsurj, hq⟩ := hd hk
  let G : Index (Quadratic W) := .oddSO 0
  have e : G.extension = K := hk.symm
  apply MonoidHom.ext
  intro a
  obtain ⟨w,rfl⟩ := hsurj a
  apply Units.ext
  let z : ASource nonarchimedean G.Weil := ((w,1),1)
  refine (hq G e _ w 1 1).trans (Eq.trans ?_ (hq G e L w 1 1).symm)
  have pairs : B.blockDet G e J z * B.blockDet G e (J.map B.C.dualConj) z = 1 := by
    induction J using Multiset.induction_on with
    | empty => simp [blockDet]
    | cons b J ih =>
      simp only [blockDet,Multiset.map_cons,Multiset.prod_cons] at ih ⊢
      rw [mul_mul_mul_comm,dualDet (M.dual G e b) z,ih,one_mul]
  change B.blockDet G e _ z = B.blockDet G e L z
  simp only [blockDet,Multiset.map_add,Multiset.prod_add,mul_assoc]
  exact (congrArg (B.blockDet G e L z * ·) pairs).trans (mul_one _)

include M in
private theorem discriminant_trivial (ss : SemisimpleParameters K)
    (hd : B.OrdinaryDeterminants) (x : Key K) (pres : B.Presents x) (n η h)
    (hx : x.G = .evenO n η h) (ht : B.C.det (B.P x).blocks = 1) : η = none := by
  have htriv : ∀ z, (expected x.G z : ℂ) = 1 := by
    rintro ⟨⟨w,d⟩,a⟩
    have he : x.G.extension = none := by rw [hx]; rfl
    obtain ⟨q,_,hq⟩ := hd (x.field_eq.symm.trans he)
    rw [← tableDet M ss x pres he, ← hq, ht]
    rfl
  rw [hx] at htriv
  cases η with
  | none => rfl
  | some χ =>
    obtain ⟨w, hw⟩ := χ.property.2.1
    exact False.elim (hw (Units.ext (htriv ((w,1),1))))

include M in
private theorem standard (A : PacketCoordinates B) (ss : SemisimpleParameters K)
    (hd : B.OrdinaryDeterminants) (pres : ∀ x, B.Presents x) : StandardRange B := by
  refine ⟨fun b => (M.dual A.base.G A.base.field_eq b).dim, ordinaryEmpty hd,
    ordinaryPair M hd, fun x => discriminant_trivial M ss hd x (pres x), ?_, ?_⟩
  · intro x y hs
    obtain ⟨hm,n,hn⟩ := hs
    exact (M.catalogConditions A).good x y hm (by omega)
  · intro x H hs L J hg hn hc
    exact range M A ss hd pres x H hs _ ⟨L,J,hg,rfl⟩ hn hc

end TensorRange

theorem tensorRange : TensorRangeStatement.{u,v,w,i,g,r,o,l} := by
  intro W _ _ K B V _ _ ρ M A ss hd pres
  have H := TensorRange.standard M A ss hd pres
  exact ⟨H,fun x => pairRemoval_of_range H (M.good_fixed A x)⟩

end Langlands.Endoscopy.Classification
