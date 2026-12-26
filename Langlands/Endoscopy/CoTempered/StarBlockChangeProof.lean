import Langlands.Endoscopy.CoTempered.StarBlockChange
import Langlands.Endoscopy.Parameter.InvariantGramParityProof
import Langlands.Endoscopy.Parameter.ExtremalPairing
import Langlands.Endoscopy.Parameter.BlockRealization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! # Parity and determinant comparison in the tensor coordinates -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Matrix PacketCoordinates
open Parameter.GlobalGL
open scoped Classical Kronecker
universe u v k i g r o t

namespace StarBlockChange
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,k,i,g,r,o} K} {V : Type t} [Group V] [TopologicalSpace V]
    {ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)} (M : B.TensorCatalog ρ)

private theorem action {m n : ℕ} {X : Matrix (Fin m) (Fin m) ℂ}
    {Y : Matrix (Fin n) (Fin n) ℂ} (e : Fin m ≃ Fin n)
    (h : ∀ i j, Y (e i) (e j) = X i j) (v : Fin n → ℂ) :
    (LinearEquiv.funCongrLeft ℂ ℂ e) (Y *ᵥ v) = X *ᵥ ((LinearEquiv.funCongrLeft ℂ ℂ e) v) := by
  funext i
  change ∑ j, Y (e i) j * v j = ∑ j, X i j * v (e j)
  rw [← e.sum_comp]
  simp only [h]

private theorem unitEntry (n : ℕ+) (hn : n.val = 1) (a : SL₂) (i j : Fin n) :
    arthurEntry n a i j = 1 := by
  have hi : i.val = 0 := by omega
  have hj : j.val = 0 := by omega
  simp [arthurEntry, hn, hi, hj]

private theorem semisimple (a : M.T) : SemisimpleOnWeil (M.τ a) := by
  let b := M.shape.symm (a,1,1)
  have hb : M.shape b = (a,1,1) := M.shape.apply_symm_apply _
  have h1 : (M.shape b).2.1.val = 1 := by rw [hb]; rfl
  have h2 : (M.shape b).2.2.val = 1 := by rw [hb]; rfl
  suffices SemisimpleOnWeil (M.τ (M.shape b).1) by rwa [hb] at this
  obtain ⟨e,he⟩ := M.tensor b
  let f : Fin (M.rank (M.shape b).1) ≃ Fin (B.C.dim b) :=
    { toFun i := e ((i,0),0)
      invFun j := (e.symm j).1.1
      left_inv i := by simp
      right_inv j := by
        rw [← e.apply_symm_apply j]
        simp only [Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
        exact Prod.ext (Prod.ext rfl (Fin.ext (by simp; omega))) (Fin.ext (by simp; omega)) }
  intro w
  let E := LinearEquiv.funCongrLeft ℂ ℂ f
  refine (LinearEquiv.isSemisimple_iff _ _ E ?_).mp ((ρ b).property.1.1 w)
  apply LinearMap.ext
  intro v
  refine action f ?_ v
  intro i j
  change ((ρ b).val ((w,1),1)).val (e ((i,0),0)) (e ((j,0),0)) = _
  rw [he, unitEntry _ h1, unitEntry _ h2, mul_one, mul_one]

private def base (a : M.T) : LRep archimedean V (M.rank a) := by
  refine ⟨M.τ a, semisimple M a, M.continuous a, ?_⟩
  intro i j
  exact ⟨MvPolynomial.C ((M.τ a 1).val i j), fun d => (MvPolynomial.eval_C _).symm⟩

private def twist (G : Index (Quadratic W)) : ConjugationData G.Weil := by
  cases G with
  | unitary q m =>
    exact .ofLift q.val.ker q.property.2.1.choose (by
      change q.val (_ ^ 2) = 1
      rw [map_pow, q.property.2.2])
  | _ => exact .untwisted _

private def moved (x : Key K) : ConjugationData V :=
  let e := M.weil x.G x.field_eq
  let D := twist x.G
  { c := (e.symm.trans D.c).trans e
    d := e D.d
    fixed := by simp [D.fixed]
    twice w := by simp [D.twice] }

private theorem family_c (G : Index (Quadratic W)) (w : G.Weil) (d a : SL₂) :
    (familyConj G).c ((w,d),a) = (((twist G).c w,d),a) := by cases G <;> rfl

private theorem family_d (G : Index (Quadratic W)) :
    (familyConj G).d = (((twist G).d,1),1) := by cases G <;> rfl

private theorem tensorParity (x : Key K) (b : B.C.Block) {ε : ℂ}
    (h : HasParity (familyConj x.G) (B.block x.G x.field_eq b).val ε) :
    HasParity ((moved M x).prodTrivial SL₂)
      ((ρ b).val.comp (MonoidHom.inl (V × SL₂) SL₂)) ε := by
  let e := M.weil x.G x.field_eq
  let f : V × SL₂ →* ASource nonarchimedean x.G.Weil :=
    (MonoidHom.inl _ SL₂).comp (e.symm.toMonoidHom.prodMap (MonoidHom.id SL₂))
  have hf : HasParity ((moved M x).prodTrivial SL₂)
      ((B.block x.G x.field_eq b).val.comp f) ε := by
    refine h.pullback f 1 ?_ (map_one _) (fun _ => Commute.one_left _) ?_
    · rintro ⟨w,d⟩
      change ((e.symm (e ((twist x.G).c (e.symm w))),d),1) =
        (familyConj x.G).c ((e.symm w,d),1)
      rw [family_c,e.symm_apply_apply]
    · rw [one_mul, one_mul,family_d]
      change ((e.symm (e (twist x.G).d),1),1) = _
      rw [e.symm_apply_apply]
  obtain ⟨A,hA⟩ := M.compare x.G x.field_eq b
  refine HasParity.pull (σ := (B.block x.G x.field_eq b).val.comp f)
    (Representation.Equiv.mk A.symm ?_) hf
  rintro ⟨w,d⟩
  apply LinearMap.ext
  intro v
  change A.symm (toLin' ((ρ b).val ((w,d),1)).val v) =
    toLin' ((B.block x.G x.field_eq b).val ((e.symm w,d),1)).val (A.symm v)
  have H := hA (e.symm w) d 1
  rw [show M.weil x.G x.field_eq (e.symm w) = w from e.apply_symm_apply w] at H
  rw [H]
  exact A.symm_apply_apply _

private theorem baseParity (x : Key K) (b : B.C.Block) {ε : ℂ}
    (hb : B.C.arthurDim b = 1) (h : HasParity (familyConj x.G) (B.block x.G x.field_eq b).val ε) :
    HasParity (moved M x) (M.τ (M.shape b).1) (ε * (-1) ^ ((M.shape b).2.1.val - 1)) := by
  rw [M.adim] at hb
  obtain ⟨e,he⟩ := M.tensor b
  let f : (Fin (M.rank (M.shape b).1) × Fin (M.shape b).2.1) ≃ Fin (B.C.dim b) :=
    { toFun i := e (i,0)
      invFun j := (e.symm j).1
      left_inv i := by simp
      right_inv j := by
        rw [← e.apply_symm_apply j]
        simp only [Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
        exact Prod.ext rfl (Fin.ext (by simp; omega)) }
  let g := finProdFinEquiv.symm.trans f
  let T := blockRep (M.shape b).2.1 (base M (M.shape b).1)
  apply (tensorFormula_blockRep (m := M.rank (M.shape b).1) (M.shape b).2.1
    (base M (M.shape b).1)).parity_first (D := moved M x)
  have H := tensorParity M x b h
  let R := (ρ b).val.comp (MonoidHom.inl (V × SL₂) SL₂)
  suffices Nonempty (FiniteRepresentation.Equiv (matrixObject R) (matrixObject T.val)) by
    exact HasParity.pull this.some.symm H
  refine ⟨Representation.Equiv.mk (LinearEquiv.funCongrLeft ℂ ℂ g) ?_⟩
  rintro ⟨w,d⟩
  apply LinearMap.ext
  intro v
  refine action g ?_ v
  intro i j
  change ((ρ b).val ((w,d),1)).val (e (finProdFinEquiv.symm i,0)) (e (finProdFinEquiv.symm j,0)) =
    (tensorGL (M.τ (M.shape b).1 w, arthurHom (M.shape b).2.1 d)).val i j
  rw [he,unitEntry _ hb, mul_one,tensorGL_apply,arthurHom_apply]

private theorem mul_eq_of_val {a b c d : SL₂}
    (h : ∀ i j, a.val i 0 * b.val 0 j + a.val i 1 * b.val 1 j =
      c.val i 0 * d.val 0 j + c.val i 1 * d.val 1 j) : a * b = c * d := by
  apply Subtype.ext
  change a.val * b.val = c.val * d.val
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, h]

private theorem inverse_conjugate (d : SL₂) : ∃ J : SL₂, J * d = d⁻¹ * J := by
  by_cases hc : d.val 1 0 = 0
  · by_cases hb : d.val 0 1 = 0
    · refine ⟨⟨!![0,-1;1,0], by simp [det_fin_two]⟩, ?_⟩
      rw [SpecialLinearGroup.SL2_inv_expl]
      apply mul_eq_of_val
      intro i j
      fin_cases i <;> fin_cases j <;> simp [hb, hc]
    · let x := Complex.I * (d.val 1 1 - d.val 0 0) / d.val 0 1
      refine ⟨⟨!![Complex.I,0;x,-Complex.I], by simp [det_fin_two]⟩, ?_⟩
      rw [SpecialLinearGroup.SL2_inv_expl]
      apply mul_eq_of_val
      intro i j
      fin_cases i <;> fin_cases j <;> simp [x] <;> field_simp <;> ring
  · let x := Complex.I * (d.val 1 1 - d.val 0 0) / d.val 1 0
    refine ⟨⟨!![Complex.I,x;0,-Complex.I], by simp [det_fin_two]⟩, ?_⟩
    rw [SpecialLinearGroup.SL2_inv_expl]
    apply mul_eq_of_val
    intro i j
    fin_cases i <;> fin_cases j <;> simp [x] <;> field_simp <;> ring


private theorem slInv (n : ℕ+) (d : SL₂) : PacketTable.TensorCatalog.slTrace n d⁻¹ =
    PacketTable.TensorCatalog.slTrace n d := by
  obtain ⟨J,hJ⟩ := inverse_conjugate d
  change trace (arthurHom n d⁻¹).val = trace (arthurHom n d).val
  rw [show d⁻¹ = J * d * J⁻¹ by rw [hJ,mul_inv_cancel_right],map_mul,map_mul,map_inv]
  exact trace_units_conj (arthurHom n J) (arthurHom n d).val

private theorem fromBase (A : PacketCoordinates B) (x : Key K) (b : B.C.Block) {δ : ℂ}
    (h : HasParity (moved M x) (M.τ (M.shape b).1) δ) :
    ∃ ε, HasParity (familyConj x.G) (B.block x.G x.field_eq b).val ε := by
  obtain ⟨_,f,hf,_⟩ := h
  have hd : PacketTable.DualModels (moved M x) (M.τ (M.shape b).1) (M.τ (M.shape b).1) :=
    ⟨_, rfl, (conjugateDualityPairing _ _ _ _).mpr ⟨f,hf⟩⟩
  have he : B.C.dualConj b = b := by
    apply ((M.catalogConditions A).independent x.G x.field_eq).injective
    funext ⟨⟨w,d⟩,a⟩
    dsimp only
    rw [(M.dual x.G x.field_eq b).trace_eq, family_c]
    have H (w : x.G.Weil) (d a : SL₂) := M.toBlockModels.trace x.G x.field_eq b
      (M.weil x.G x.field_eq w) d a
    simp only [MulEquiv.symm_apply_apply, M.tensor_trace] at H
    change trace ((B.block x.G x.field_eq b).val ((((twist x.G).c w)⁻¹,d⁻¹),a⁻¹)).val = _
    rw [H,H,slInv,slInv,hd.trace_eq (M.weil x.G x.field_eq w)]
    simp [moved]
  obtain ⟨U,hU⟩ := (M.self_iff A x b).mp he
  have hi (z) : ((B.block x.G x.field_eq b).val ((familyConj x.G).c z)).valᵀ * U.val *
      ((B.block x.G x.field_eq b).val z).val = U.val := by
    rw [Matrix.mul_assoc,hU,← Matrix.mul_assoc,← transpose_mul,← Units.val_mul,
      inv_mul_cancel, Units.val_one, transpose_one, Matrix.one_mul]
  obtain ⟨ε,hε,_⟩ := invariantGramParity _ _ _ _ (M.irreducible _ _ b) U hi
  exact ⟨ε,hε⟩

private theorem detFormula (x : Key K) (b : B.C.Block) (hb : B.C.arthurDim b = 1)
    (w : x.G.Weil) : ((B.block x.G x.field_eq b).val ((w,1),1)).val.det =
      (M.τ (M.shape b).1 (M.weil x.G x.field_eq w)).val.det ^ (M.shape b).2.1.val := by
  rw [M.adim] at hb
  obtain ⟨A,hA⟩ := M.compare x.G x.field_eq b
  rw [← LinearMap.det_toLin', ← LinearMap.det_conj _ A]
  refine (congrArg LinearMap.det (hA w 1 1).symm).trans ?_
  rw [LinearMap.det_toLin']
  obtain ⟨e,he⟩ := M.tensor b
  let v := M.weil x.G x.field_eq w
  have hmat : reindex e.symm e.symm ((ρ b).val ((v,1),1)).val =
      ((M.τ (M.shape b).1 v).val ⊗ₖ (1 : Matrix (Fin (M.shape b).2.1) _ ℂ)) ⊗ₖ
      (1 : Matrix (Fin (M.shape b).2.2) _ ℂ) := by
    ext i j
    change ((ρ b).val ((v,1),1)).val (e i) (e j) = _
    rw [he,← arthurHom_apply,← arthurHom_apply,map_one,map_one,Units.val_one,Units.val_one]
    rfl
  rw [← Matrix.det_reindex_self e.symm, hmat, Matrix.det_kronecker, Matrix.det_kronecker]
  simp [hb, v]

private theorem detSq (x : Key K) (a : M.T) {δ : ℂ}
    (h : HasParity (moved M x) (M.τ a) δ) (hk : K = none) (w : V) :
    (M.τ a w).val.det ^ 2 = 1 := by
  have hc (G : Index (Quadratic W)) (he : G.extension = none) (v : G.Weil) :
      (twist G).c v = v := by cases G <;> first | rfl | cases he
  have hw : (moved M x).c w = w := by simp [moved, hc x.G (x.field_eq.trans hk)]
  obtain ⟨_,f,hf,_⟩ := h
  obtain ⟨U,hU⟩ := (conjugateDualityPairing _ _ _ _).mpr ⟨f,hf⟩
  have H := hU w
  rw [hw] at H
  have hh : (M.τ a w).valᵀ * U.val * (M.τ a w).val = U.val := by
    rw [Matrix.mul_assoc,H,← Matrix.mul_assoc,← transpose_mul,← Units.val_mul,
      inv_mul_cancel, Units.val_one, transpose_one, Matrix.one_mul]
  have hdet := congrArg Matrix.det hh
  rw [det_mul,det_mul,det_transpose,mul_comm _ U.val.det,mul_assoc,← pow_two] at hdet
  exact mul_left_cancel₀ U.det_ne_zero (hdet.trans (mul_one _).symm)

end StarBlockChange
open StarBlockChange

theorem starBlockChange : StarBlockChangeStatement.{u,v,k,i,g,r,o,t} := by
  intro W _ _ K B V _ _ ρ M A x b hb gb
  have hp := baseParity M x b hb ((M.good _ _).mp gb)
  constructor
  · intro h2 hk w
    rw [detFormula M x b hb,h2]
    exact detSq M x _ hp hk _
  intro c hc he hd
  have hp' := hp
  rw [← he] at hp'
  obtain ⟨ε,hε⟩ := fromBase M A x c hp'
  constructor
  · have hs := HasParity.unique (M.simple _) (baseParity M x c hc hε) hp'
    have hlen : (M.shape b).2.1.val - 1 = ((M.shape c).2.1.val - 1) + 2 := by
      have := (M.shape c).2.1.pos
      omega
    rw [hlen,pow_add,show (-1 : ℂ) ^ 2 = 1 by norm_num, mul_one] at hs
    rw [mul_right_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) hs] at hε
    exact (M.good _ _).mpr hε
  · intro hk w
    rw [detFormula M x c hc,detFormula M x b hb,he,hd,pow_add,detSq M x _ hp hk,mul_one]

end Langlands.Endoscopy.CoTempered
