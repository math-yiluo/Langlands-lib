import Langlands.Endoscopy.CoTempered.MixedTensorParity
import Langlands.Endoscopy.CoTempered.SegmentBlocks
import Langlands.Endoscopy.CoTempered.ShapeParityProof
import Langlands.Endoscopy.Parameter.ArthurColumns

/-! # Parity from the torus and Weyl element on both special linear factors -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MixedKeys
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Matrix
open Langlands.VirtualRepresentation.Weil ExactCoefficients Langlands.FiniteRepresentation
open GlobalGL ShapeParity
open scoped Classical
universe u g r i o w t v k a l m
namespace MixedTensorParity

private theorem sym_sign (n : ℕ+) :
    HasParity (.untwisted SL₂) (arthurHom n) ((-1 : ℂ) ^ (n.val - 1)) := by
  obtain ⟨P,hP⟩ := (arthurEntry_dual_simConj n).symm.exists_units
  have inv (g : SL₂) : (arthurHom n g).valᵀ * P.val * (arthurHom n g).val = P.val := by
    have h : P.val * (arthurHom n g).val = (arthurHom n g⁻¹).valᵀ * P.val := hP g
    rw [Matrix.mul_assoc,h,← Matrix.mul_assoc,← Matrix.transpose_mul,← Units.val_mul,
      ← map_mul,inv_mul_cancel,map_one,Units.val_one,transpose_one,one_mul]
  apply (parityMatrix _ _ _ _ _).mpr
  refine ⟨?_, P, inv, ?_⟩
  · rcases Nat.even_or_odd (n.val-1) with e|e
    · exact Or.inl e.neg_one_pow
    · exact Or.inr e.neg_one_pow
  change P.valᵀ = _ • (P.val * (arthurHom n 1).val)
  rw [map_one,Units.val_one,Matrix.mul_one]
  have mono (g : SL₂) (k : Fin n → Fin n) (v : Fin n → ℂ)
      (h : ∀ i j, arthurEntry n g i j = if i = k j then v j else 0) (i j : Fin n) :
      v i * P.val (k i) (k j) * v j = P.val i j := by
    have hh : ∀ i j, (arthurHom n g).val i j = if i = k j then v j else 0 := h
    have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) (inv g)
    simpa [Matrix.mul_apply, Matrix.transpose_apply, hh, ite_mul, mul_ite] using he
  have support (i j : Fin n) (hn : P.val i j ≠ 0) : i.val + j.val = n.val - 1 := by
    have ht := mono arthurTorus id (fun j => (2 : ℂ) ^ (n.val - 1 - j.val) / 2 ^ j.val)
      (arthurEntry_torus n) i j
    simp only [id_eq] at ht
    rw [mul_right_comm] at ht
    have he := mul_right_cancel₀ hn (ht.trans (one_mul _).symm)
    rw [div_mul_div_comm,← pow_add,← pow_add,div_eq_one_iff_eq
      (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0))] at he
    have eq : (2 : ℕ) ^ (n.val - 1 - i.val + (n.val - 1 - j.val)) =
        2 ^ (i.val + j.val) := by exact_mod_cast he
    have := (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective eq
    omega
  ext i j
  rw [Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases e : i.val + j.val = n.val - 1
  · have hj : j.rev = i := Fin.ext (by rw [Fin.val_rev]; omega)
    have hi : i.rev = j := Fin.ext (by rw [Fin.val_rev]; omega)
    have hw := mono arthurWeyl Fin.rev (fun j => (-1 : ℂ) ^ j.val) (arthurEntry_weyl n) j i
    rw [hj, hi, mul_right_comm, ← pow_add, add_comm j.val, e] at hw
    exact hw.symm
  · rw [not_ne_iff.mp (fun h => e (support i j h)),not_ne_iff.mp (fun h =>
      e ((Nat.add_comm _ _).trans (support j i h))),mul_zero]

private theorem change_parity {Γ : Type t} [Group Γ] (D : ConjugationData Γ)
    {n k : ℕ} (P : Γ →* ComplexGL n) (Q : Γ →* ComplexGL k)
    (simple : (matrixObject Q).IsIrreducible) (χ : ℂ) (hp : HasParity D P χ)
    (l m : ℕ+) (f g : Γ →* SL₂) (hf : ∀ z, f (D.c z) = f z) (hg : ∀ z, g (D.c z) = g z)
    (df : f D.d = 1) (dg : g D.d = 1)
    (h : ∀ z, trace (Q z).val = trace (P z).val * trace (arthurHom l (f z)).val *
      trace (arthurHom m (g z)).val) :
    HasParity D Q (χ * (-1) ^ (l.val - 1) * (-1) ^ (m.val - 1)) := by
  have h₁ : HasParity D ((arthurHom l).comp f) ((-1 : ℂ) ^ (l.val-1)) :=
    (sym_sign l).pullback f 1 hf rfl (fun _ => Commute.one_left _) (by rw [df,one_mul,one_mul]; rfl)
  have h₂ : HasParity D ((arthurHom m).comp g) ((-1 : ℂ) ^ (m.val-1)) :=
    (sym_sign m).pullback g 1 hg rfl (fun _ => Commute.one_left _) (by rw [dg,one_mul,one_mul]; rfl)
  let T := tensorGL.comp ((tensorGL.comp (P.prod ((arthurHom l).comp f))).prod
    ((arthurHom m).comp g))
  have ht (z : Γ) : trace (Q z).val = trace (T z).val := by
    change _ = trace (tensorMatrix (tensorMatrix (P z).val (arthurHom l (f z)).val)
      (arthurHom m (g z)).val)
    rw [trace_tensorMatrix,trace_tensorMatrix,h]
  have hd := ht 1
  rw [map_one,map_one,trace_unit,trace_unit] at hd
  obtain ⟨e⟩ := irreducibleCharacterComparison (matrixObject Q) (matrixObject T) simple (by
    change Module.finrank ℂ (Fin k → ℂ) = Module.finrank ℂ (Fin (n*l.val*m.val) → ℂ)
    rw [Module.finrank_fin_fun,Module.finrank_fin_fun]
    exact_mod_cast hd) (by
      funext z
      rw [character_matrixObject,character_matrixObject,ht])
  exact HasParity.pull e ((hp.tensor h₁ parityMatrix).tensor h₂ parityMatrix)

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {Y : Type m} [Group Y] [TopologicalSpace Y] {ρ : ∀ b, ARep nonarchimedean Y (B.C.dim b)}
    (M : B.TensorCatalog ρ) (A : PacketCoordinates B)
    {block : W × ℕ+ × ℕ+ → B.C.Block} (tensor : TensorTraces c block)

open PacketCoordinates

private def clean (G : Index (Quadratic V)) (z : ASource nonarchimedean G.Weil) :
    ASource nonarchimedean G.Weil := ((z.1.1,1),1)

private theorem clean_conj (G : Index (Quadratic V)) (z : ASource nonarchimedean G.Weil) :
    clean G ((familyConj G).c z)⁻¹ = ((familyConj G).c (clean G z))⁻¹ := by
  cases G <;> exact Prod.ext (Prod.ext rfl (inv_one : (1 : SL₂)⁻¹ = 1).symm) (inv_one : (1 : SL₂)⁻¹ = 1).symm

private def fstSL (G : Index (Quadratic V)) : ASource nonarchimedean G.Weil →* SL₂ :=
  (MonoidHom.snd _ _).comp (MonoidHom.fst _ _)

private def sndSL (G : Index (Quadratic V)) : ASource nonarchimedean G.Weil →* SL₂ :=
  MonoidHom.snd _ _

include M A tensor in
omit [DecidableEq W] in
private theorem label (b : W) (n : ℕ) (hb : (b,n) ∈ c.X.φ₀) :
    B.C.dualConj (block (b,1,1)) = block (b,1,1) ∧
    ∀ l m : ℕ+, n % 2 = (l.val + m.val - 1) % 2 →
      B.C.goodType (B.P c.pres.residual).group (block (b,l,m)) := by
  have rel : Relevant c b := Or.inr ⟨n,hb⟩
  rw [c.blocks.blocks,CoTempered.ofFamily] at hb
  obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp hb
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hj
  let x := c.pres.residual
  let b := c.blocks.label j
  let n : ℕ+ := ⟨_,B.C.arthurPos ((B.P x).block j)⟩
  let a (l m : ℕ+) := block (b,l,m)
  let Q (l m : ℕ+) := (B.block x.G x.field_eq (a l m)).val
  let P := Q 1 1
  let D := familyConj x.G
  have old : B.C.goodType (B.P x).group (a 1 n) := by
    have e : a 1 n = (B.P x).block j :=
      original_of_tensor (starCatalog A M.toBlockModels M.compatible).1 tensor j
    rw [e]
    exact (B.P x).good j
  have tr (l m : ℕ+) (z : ASource nonarchimedean x.G.Weil) :
      trace (Q l m z).val = trace (P z).val * trace (arthurHom l (fstSL x.G z)).val *
        trace (arthurHom m (sndSL x.G z)).val := by
    rcases z with ⟨⟨w,d⟩,s⟩
    refine (tensor b rel l m x c.T.field₀ w d s).trans ?_
    have eq : trace (P ((w,d),s)).val = _ := tensor b rel 1 1 x c.T.field₀ w d s
    rw [eq,trace_arthurHom_one,trace_arthurHom_one,mul_one,mul_one]
    rfl
  have atOne (z : ASource nonarchimedean x.G.Weil) :
      trace (Q 1 n (clean x.G z)).val = trace (P z).val * (n.val : ℂ) := by
    rcases z with ⟨⟨w,d⟩,s⟩
    refine (tensor b rel 1 n x c.T.field₀ w 1 1).trans ?_
    have eq : trace (P ((w,d),s)).val = _ := tensor b rel 1 1 x c.T.field₀ w d s
    rw [eq, trace_arthurHom_one,trace_arthurHom_one,trace_arthurHom_one,map_one,trace_unit]
    simp only [mul_one]
  have fixed := M.good_fixed A x _ old
  have dual := M.dual x.G x.field_eq (a 1 n)
  rw [fixed] at dual
  have ht (z : ASource nonarchimedean x.G.Weil) : trace (P z).val = trace (P (D.c z)⁻¹).val := by
    apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr n.pos.ne' : (n.val : ℂ) ≠ 0)
    rw [← atOne, ← atOne, show clean x.G (D.c z)⁻¹ = (D.c (clean x.G z))⁻¹ from clean_conj _ z]
    exact dual.trace_eq _
  obtain ⟨χ,hχ⟩ := exists_hasParity (ρ := P) (D := D) (M.irreducible _ _ _) ht
  have par (l m : ℕ+) : HasParity D (Q l m) (χ * (-1) ^ (l.val-1) * (-1) ^ (m.val-1)) :=
    change_parity _ P _ (M.irreducible _ _ _) χ hχ l m (fstSL x.G) (sndSL x.G)
      (by intro z; exact (show ∀ (G : Index (Quadratic V)) z,
        fstSL G ((familyConj G).c z) = fstSL G z by intro G; cases G <;> intro <;> rfl) _ z)
      (by intro z; exact (show ∀ (G : Index (Quadratic V)) z,
        sndSL G ((familyConj G).c z) = sndSL G z by intro G; cases G <;> intro <;> rfl) _ z)
      ((show ∀ G : Index (Quadratic V), fstSL G (familyConj G).d = 1 by intro G; cases G <;> rfl) _)
      ((show ∀ G : Index (Quadratic V), sndSL G (familyConj G).d = 1 by intro G; cases G <;> rfl) _)
      (tr l m)
  constructor
  · apply (M.self_iff A x _).mpr
    obtain ⟨_,f,hf,_⟩ := hχ
    exact (conjugateDualityPairing _ _ _ _).mpr ⟨f,hf⟩
  intro l m hm
  change n.val % 2 = _ at hm
  apply (M.good x (a l m)).mpr
  have ho := HasParity.unique (M.irreducible x.G x.field_eq (a 1 n)) (par 1 n) ((M.good _ _).mp old)
  have e : ((-1 : ℂ) ^ (l.val - 1 + (m.val - 1))) = (-1) ^ (n.val - 1) := by
    have h := n.pos
    have h' := l.pos
    have h'' := m.pos
    have eq : (l.val - 1 + (m.val - 1)) % 2 = (n.val - 1) % 2 := by omega
    rw [← Nat.mod_add_div (l.val - 1 + (m.val - 1)) 2,← Nat.mod_add_div (n.val - 1) 2,
      pow_add,pow_add,pow_mul,pow_mul,eq]
    simp
  have h := par l m
  rw [mul_assoc,← pow_add,e] at h
  simp only [PNat.one_coe,tsub_self,pow_zero,mul_one] at ho
  rw [ho] at h
  exact h

end MixedTensorParity

theorem mixedTensorParity : MixedTensorParityStatement.{u,g,r,i,o,w,t,v,k,a,l,m} := by
  intro V grp top K B J Λ S R W dec ok c Y grpY topY ρ M A block tensor
  constructor
  · rintro b ⟨n,hb⟩
    exact (MixedTensorParity.label M A tensor b n hb).1
  · rintro b l m ⟨n,hb,h⟩
    exact (MixedTensorParity.label M A tensor b n hb).2 l m h

end Langlands.Endoscopy.CoTempered
