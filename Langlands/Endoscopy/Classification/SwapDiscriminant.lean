import Langlands.Endoscopy.Classification.SwapSide
import Langlands.Endoscopy.Classification.OrderedPacketSigns
import Langlands.Endoscopy.Generic.DescentProof

/-! # Discriminants of the two inner even orthogonal factors -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Classification
open Parameter Parameter.LocalKind Matrix Packet
open scoped Classical
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W]

private theorem det_of_block_powers {ι : Type*} {d : ι → ℕ} {m : ℕ} (A : ComplexGL m)
    (N : Multiset ι) (R : ∀ b, ComplexGL (d b))
    (h : ∀ k : ℕ, trace (A.val ^ k) = (N.map fun b => trace ((R b).val ^ k)).sum) :
    A.val.det = (N.map fun b => (R b).val.det).prod := by
  have e : A.val.charpoly.roots = N.bind (fun b => (R b).val.charpoly.roots) := by
    refine Cohomology.Weights.multiset_eq_of_eventual_powerSums_eq (N := 0) ?_ ?_ ?_
    · intro hz
      exact A.det_ne_zero ((det_eq_prod_roots_charpoly _).trans (Multiset.prod_eq_zero hz))
    · intro hz
      obtain ⟨b,_,hb⟩ := Multiset.mem_bind.mp hz
      exact (R b).det_ne_zero ((det_eq_prod_roots_charpoly _).trans (Multiset.prod_eq_zero hb))
    · intro k _
      rw [Multiset.map_bind, Multiset.sum_bind]
      simpa only [Automorphic.Unramified.trace_pow_eq_sum_roots_charpoly_pow] using h k
  rw [det_eq_prod_roots_charpoly, e, Multiset.prod_bind]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun b _ =>
    (det_eq_prod_roots_charpoly (R b).val).symm)

private theorem twisted_det {m n : ℕ} (P : ARep nonarchimedean W m)
    (Q : ARep nonarchimedean W n) (χ : W →ₜ* ℂˣ) (hc : IsCompact (closure (Set.range χ)))
    (h : (⟨_,aClassOf Q⟩ : Σ k, AClass nonarchimedean W k) =
      ⟨_, twistAClass χ hc (aClassOf P)⟩) (w : W) :
    (Q.val ((w,1),1)).val.det = (χ w : ℂ) ^ m * (P.val ((w,1),1)).val.det := by
  have e : n = m := congrArg Sigma.fst h
  subst n
  have he : aClassOf (twistA χ hc P) = aClassOf Q := eq_of_heq (Sigma.mk.inj h).2.symm
  obtain ⟨u,hu⟩ := Quotient.exact he
  have hq : Q.val ((w,1),1) = u * (twistA χ hc P).val ((w,1),1) * u⁻¹ := by
    rw [hu, mul_inv_cancel_right]
  have hd : GeneralLinearGroup.det (Q.val ((w,1),1)) =
      χ w ^ m * GeneralLinearGroup.det (P.val ((w,1),1)) := by
    rw [hq, map_mul, map_mul, map_inv, mul_comm (GeneralLinearGroup.det u), mul_inv_cancel_right]
    change GeneralLinearGroup.det (GeneralLinearGroup.scalar _ (χ w) * P.val ((w,1),1)) = _
    rw [map_mul, GeneralLinearGroup.det_scalar, Fintype.card_fin]
  simpa only [Units.val_mul, Units.val_pow_eq_pow_val, GeneralLinearGroup.val_det_apply] using
    congrArg Units.val hd

namespace PacketTable
namespace OrdinaryCatalog
variable {B : PacketTable.{u,v,w,i,g,r,o} (W := W) none} (M : B.OrdinaryCatalog)

/-- The product of determinants on a multiset of blocks, evaluated on the Weil group. -/
def weilDet (N : Multiset B.C.Block) (w : W) : ℂ :=
  (N.map fun b => ((M.rep b).val ((w,1),1)).val.det).prod

theorem weilDet_twist (N : Multiset B.C.Block) (η : B.C.U →* ℂˣ) (hη : B.C.character η)
    (hs : ∀ z, η (B.C.conjugate z) = (η z)⁻¹) (w : W) :
    M.weilDet (N.map (B.C.twist η)) w =
      (η (M.toUnits w) : ℂ) ^ B.C.dimension N * M.weilDet N w := by
  induction N using Multiset.induction_on with
  | empty => simp [weilDet, ECR.Catalog.dimension]
  | @cons b N ih =>
    obtain ⟨χ,hc,he,ht⟩ := M.twist η hη hs b
    have hw : χ w = η (M.toUnits w) := DFunLike.congr_fun he w
    simp only [weilDet, Multiset.map_cons, Multiset.prod_cons, ECR.Catalog.dimension,
      Multiset.sum_cons] at ih ⊢
    rw [ih, twisted_det _ _ _ hc ht, hw, pow_add]
    ac_rfl

theorem weilDet_evenO {x : Key (W := W) none} (hp : B.Presents x) {n η h}
    (hx : x.G = .evenO n η h) (w : W) (d a : SL₂) :
    M.weilDet (B.P x).blocks w = (discriminant η ((w,d),a) : ℂ) := by
  obtain ⟨G,hG,ψ⟩ := x
  change G = _ at hx
  subst G
  obtain ⟨σ,hs,hσ⟩ := ψ.property
  have hd : GeneralLinearGroup.det (σ.val ((w,1),1)) = discriminant η ((w,d),a) := by
    have he := DFunLike.congr_fun hσ.2 ((w,1),1)
    cases η <;> exact he
  rw [← hd]
  symm
  apply det_of_block_powers (σ.val ((w,1),1)) _ (fun b => (M.rep b).val ((w,1),1))
  intro k
  simp only [← Units.val_pow_eq_pow_val, ← map_pow, Prod.pow_mk, one_pow]
  exact M.models.trace_at_key hp _ hs (w ^ k)

/-- On an even orthogonal factor the twist is quadratic on the base Weil
  group and the dimension is even. Its contribution to the determinant is trivial. -/
theorem weilDet_side {x : Key (W := W) none} {N : Multiset B.C.Block} (S : B.Side x N)
    (hp : B.Presents S.key) {n η h} (hx : S.key.G = .evenO n η h) (w : W) (d a : SL₂) :
    M.weilDet N w = (discriminant η ((w,d),a) : ℂ) := by
  have ht : Generic.TwistDimensions B.C := fun ξ hξ _ b =>
    ⟨B.twist_dim ξ hξ b, B.twist_arthur ξ hξ b⟩
  have hd : B.C.dimension N = 2 * n := by
    rw [← Generic.factor_dimension ht S.factor, ← S.eq, B.degree, hx, Index.degree]
  have hχ := S.factor.selfDual (M.toUnits w)
  rw [M.fixed] at hχ
  have hsq : S.factor.eta (M.toUnits w) ^ 2 = 1 := by
    exact (pow_two _).trans ((congrArg (S.factor.eta (M.toUnits w) * ·) hχ).trans (mul_inv_cancel _))
  have hsq' : (S.factor.eta (M.toUnits w) : ℂ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hsq, Units.val_one]
  rw [← M.weilDet_evenO hp hx w d a, S.eq, S.factor.twisted,
    M.weilDet_twist N _ S.factor.isCharacter S.factor.selfDual, hd, pow_mul, hsq', one_pow, one_mul]

include M in
theorem inner_product (hp : ∀ z, B.Presents z) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (x : Key (W := W) none) (s : A (B.P x).I) {n η h p ηp hp' m ηm hm}
    (hx : x.G = .evenO n η h) (h₁ : (D.choice x s).pos.key.G = .evenO p ηp hp')
    (h₂ : (D.choice x s).neg.key.G = .evenO m ηm hm) :
    discriminant η = discriminant ηp * discriminant ηm := by
  apply MonoidHom.ext
  rintro ⟨⟨w,d⟩,a⟩
  apply Units.ext
  rw [MonoidHom.mul_apply, Units.val_mul, ← M.weilDet_evenO (hp x) hx w d a,
    ← M.weilDet_side (D.choice x s).pos (hp _) h₁ w d a,
    ← M.weilDet_side (D.choice x s).neg (hp _) h₂ w d a, ← Generic.split_blocks (P := B.P x) s]
  simp only [weilDet, Multiset.map_add, Multiset.prod_add]

end OrdinaryCatalog

namespace Transfers
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K) (s : A (B.P x).I)

/-- The group types in the inner even case, without a discriminant condition. -/
def InnerKinds : Prop :=
  s ∈ (B.P x).family.plus → x.G.kind = .evenO →
    (D.choice x s).pos.key.G.kind = .evenO ∧ (D.choice x s).neg.key.G.kind = .evenO

private theorem even_of_kind {G : Index (Quadratic W)} (h : G.kind = .evenO) :
    ∃ n η v, G = .evenO n η v := by
  cases G <;> simp only [Index.kind, reduceCtorEq] at h
  exact ⟨_,_,_,rfl⟩

/-- A catalog is needed only over the ordinary field. -/
theorem innerDiscriminants (hp : ∀ z, B.Presents z)
    (M : ∀ h : K = none, Nonempty (h ▸ B : PacketTable (W := W) none).OrdinaryCatalog)
    (hk : D.InnerKinds x s) : D.InnerDiscriminants x s := by
  intro hi n η v hx
  have h : K = none := x.field_eq.symm.trans (congrArg Index.extension hx)
  subst K
  obtain ⟨R⟩ := M rfl
  obtain ⟨h₁,h₂⟩ := hk hi (by rw [hx, Index.kind])
  obtain ⟨p,ηp,hp',e₁⟩ := even_of_kind h₁
  obtain ⟨m,ηm,hm,e₂⟩ := even_of_kind h₂
  exact ⟨p,ηp,hp',m,ηm,hm,e₁,e₂,R.inner_product hp D x s hx e₁ e₂⟩

end Transfers
end PacketTable
end Langlands.Endoscopy.Classification
