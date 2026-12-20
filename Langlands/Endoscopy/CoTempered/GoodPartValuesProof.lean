import Langlands.Endoscopy.CoTempered.GoodPartValues

/-! # Transfer of the marked character values and the equation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.GlobalGL
open Filter _root_.Topology Langlands.LocalFactor CommonClosure
open scoped Classical

universe u g r i o t v k

private theorem value_congr {m n : StarMember.{g,r,i,o}} {j : Option m.J} {k : Option n.J}
    (h : m = n) (e : HEq j k) : m.value j = n.value k := by
  subst n
  rw [eq_of_heq e]

private theorem value_none (m : StarMember.{g,r,i,o}) : m.value none = 1 :=
  AddChar.map_zero_eq_one _

private theorem value_ne (m : StarMember.{g,r,i,o}) (j : Option m.J) : m.value j ≠ 0 := by
  exact (AddChar.val_isUnit (m.packet.pairing m.occ)
    (match j with | none => 0 | some k => m.family.gen k)).ne_zero

private theorem equation_one (D : StarData.{u,g,r,i,o}) (hb : D.b = 1)
    (he : D.ambientValue = D.residualValue)
    (hg : D.factors.ratio =ᶠ[𝓝[≠] 0] (fun _ => 1)) : D.Equation := by
  refine ⟨fun _ => 1, analyticAt_const, ?_, hg⟩
  simp only [hb, Nat.not_even_one, ite_false, he]
  exact (div_self (value_ne D.residual D.eτ)).symm

private theorem ratio_zero (X : StarFactors.{u}) (h : X.n = 0) :
    X.ratio =ᶠ[𝓝[≠] 0] (fun _ => 1) := by
  have he : X.numerator = X.denominator := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro t
    apply Units.ext
    ext j k
    exact False.elim (by have := j.isLt; simp [h] at this)
  filter_upwards [normalizedGamma_eventually_ne_zero.{u,u} X.denominator X.ψE X.μ 0] with z hz
  exact (congrArg (fun Y => normalizedGamma.{u,u} X.F X.E Y X.ψE X.μ z /
    normalizedGamma.{u,u} X.F X.E X.denominator X.ψE X.μ z) he).trans (div_self hz)

private theorem entry_one (n : ℕ+) (z : SL₂) (h : z = 1 ∨ n.val = 1) (i : Fin n) :
    arthurEntry n z i i = 1 := by
  rcases h with rfl | h
  · simp [arthurEntry, Polynomial.coeff_X_pow]
  · have hi : i.val = 0 := by omega
    simp [arthurEntry, h, hi]

private theorem tensor_trace (X : StarFactors.{u}) (w : weilSubgroup X.F X.E) (d z : SL₂)
    (h : z = 1 ∨ X.b.val = 1) :
    Matrix.trace (X.gl.val ((w,d),z)).val = (X.b.val : ℂ) * Matrix.trace (X.δ.val (w,d)).val := by
  change Matrix.trace (X.gl.val ((w,d),z)).val =
    (X.b.val : ℂ) * ∑ j, (X.δ.val (w,d)).val j j
  change (∑ j, (X.gl.val ((w,d),z)).val j j) = _
  refine Eq.trans ((finProdFinEquiv (m := X.h.val * X.a.val) (n := X.b.val)).sum_comp
    (fun j => (X.gl.val ((w,d),z)).val j j)).symm ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hs (i : Fin X.b) :
      (X.gl.val ((w,d),z)).val (finProdFinEquiv (j,i)) (finProdFinEquiv (j,i)) =
        (X.δ.val (w,d)).val j j :=
    (X.arthur _ z j j i i).trans (by rw [entry_one _ _ h, mul_one]; rfl)
  simp [hs]

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x y : Key K} {p : B.Presentation x}
    {q : B.Presentation y} {D D' : StarData.{u,g,r,i,o}}

namespace StarKeyData
variable (T : StarKeyData D B p)

private def back (w : T.τ.G.Weil) := T.field.move.symm (T.fieldτ.move w)

private theorem ground_back (w : T.τ.G.Weil) :
    ground x.G (T.back w) = ground T.τ.G w := by
  apply T.base.injective
  rw [← T.field.agrees, ← T.fieldτ.agrees]
  simp [back]

private theorem recover (l : (B.P T.τ).I)
    (hl : ∀ w d a, Matrix.trace ((B.block T.τ.G T.τ.field_eq ((B.P T.τ).block l)).val
        ((w,d),a)).val = Matrix.trace (D.factors.δ.val (T.fieldτ.move w,d)).val)
    (w : T.τ.G.Weil) (d a z : SL₂) (hz : z = 1 ∨ D.b = 1) :
    Matrix.trace ((B.block x.G x.field_eq (p.gl T.j)).val ((T.back w,d),z)).val =
      (D.b : ℂ) * Matrix.trace ((B.block T.τ.G T.τ.field_eq ((B.P T.τ).block l)).val
        ((w,d),a)).val := by
  rw [T.gl, tensor_trace _ _ _ _ hz, hl]
  simp [back, StarData.b]

private theorem ambient_good (hg : B.C.goodType (B.P x).group (p.gl T.j)) :
    D.ambientValue =
      B.sign x T.ambientOcc (e (p.places (.inr (⟨T.j,hg⟩,false)))) := by
  rw [StarData.ambientValue, value_congr T.ambient T.su, starGenerator, dite_eq_left hg]
  rfl

private theorem ambient_other (hg : ¬ B.C.goodType (B.P x).group (p.gl T.j)) :
    D.ambientValue = 1 := by
  rw [StarData.ambientValue, value_congr T.ambient T.su, starGenerator, dite_eq_right hg]
  exact value_none _

private theorem residual_good {l : (B.P T.τ).I} (he : HEq D.eτ (some l)) :
    D.residualValue = B.sign T.τ T.residualOcc (e l) :=
  value_congr T.residual he

private theorem residual_other (ho : Odd D.b)
    (hg : ¬ B.C.goodType (B.P x).group (p.gl T.j)) : D.residualValue = 1 := by
  rw [StarData.residualValue, T.oddOther ho hg]
  exact value_none _

private theorem length_one (cat : BlockTraceCatalog B) (hb : D.b = 1)
    (hs : SamePairing B x T.τ T.ambientOcc T.residualOcc) :
    D.ambientValue = D.residualValue := by
  have ho : Odd D.b := hb.symm ▸ odd_one
  by_cases hg : B.C.goodType (B.P x).group (p.gl T.j)
  · obtain ⟨l,he,hl⟩ := T.oddGood ho hg
    rw [T.ambient_good hg, T.residual_good he]
    apply hs
    refine (p.inserts _ _).trans ((cat x T.τ _ _).mpr ?_)
    intro w w' hw d z
    have h₁ := (cat x x (p.gl T.j) _).mp rfl w (T.back w')
      (hw.trans (T.ground_back w').symm) d z
    rw [h₁, T.recover l hl w' d z z (.inr hb), hb, Nat.cast_one, one_mul]
  · rw [T.ambient_other hg, T.residual_other ho hg]

variable (U : StarKeyData D' B q)

private theorem values (cat : BlockTraceCatalog B) (h : GoodPart p q)
    (ha : SamePairing B x y T.ambientOcc U.ambientOcc)
    (hr : Odd D.b → SamePairing B T.τ U.τ T.residualOcc U.residualOcc) :
    D.b = D'.b ∧ D.ambientValue = D'.ambientValue ∧
      (Odd D.b → D.residualValue = D'.residualValue) := by
  have he := h.block T.j U.j
  have hb : D.b = D'.b := T.adim.symm.trans ((congrArg B.C.arthurDim he).trans U.adim)
  have hg : B.C.goodType (B.P x).group (p.gl T.j) ↔
      B.C.goodType (B.P y).group (q.gl U.j) := by rw [h.ambient, he]
  refine ⟨hb,?_⟩
  by_cases hx : B.C.goodType (B.P x).group (p.gl T.j)
  · have hy := hg.mp hx
    constructor
    · rw [T.ambient_good hx, U.ambient_good hy]
      exact ha _ _ ((p.inserts ⟨T.j,hx⟩ false).trans
        (he.trans (q.inserts ⟨U.j,hy⟩ false).symm))
    intro ho
    obtain ⟨l,hl,tl⟩ := T.oddGood ho hx
    obtain ⟨m,hm,tm⟩ := U.oddGood (hb ▸ ho) hy
    rw [T.residual_good hl, U.residual_good hm]
    apply hr ho
    apply (cat T.τ U.τ _ _).mpr
    intro w w' hw d z
    have ht := (cat x y _ _).mp he (T.back w) (U.back w')
      ((T.ground_back w).trans (hw.trans (U.ground_back w').symm)) d 1
    rw [T.recover l tl w d z 1 (.inl rfl), U.recover m tm w' d z 1 (.inl rfl),
      ← hb] at ht
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr D.factors.b.pos.ne') ht
  · have hy := hg.not.mp hx
    rw [T.ambient_other hx, U.ambient_other hy]
    exact ⟨rfl,fun ho => (T.residual_other ho hx).trans (U.residual_other (hb ▸ ho) hy).symm⟩

end StarKeyData

private theorem equation_iff (hb : D.b = D'.b) (ha : D.ambientValue = D'.ambientValue)
    (hr : Odd D.b → D.residualValue = D'.residualValue)
    (hg : D.factors.ratio =ᶠ[𝓝[≠] 0] D'.factors.ratio) : D.Equation ↔ D'.Equation := by
  unfold StarData.Equation
  rw [← hb, ← ha]
  have hv : (if Even D.b then D.ambientValue else D.ambientValue / D.residualValue) =
      (if Even D.b then D.ambientValue else D.ambientValue / D'.residualValue) := by
    split
    · rfl
    · rename_i h
      rw [hr (Nat.not_even_iff_odd.mp h)]
  rw [hv]
  constructor
  · rintro ⟨f,hf,h₀,h⟩
    exact ⟨f,hf,h₀,hg.symm.trans h⟩
  · rintro ⟨f,hf,h₀,h⟩
    exact ⟨f,hf,h₀,hg.trans h⟩

theorem goodPartValues : GoodPartValuesStatement.{u,g,r,i,o,t,v,k} := by
  constructor
  · intro V _ _ K B cat D x p T
    constructor
    · intro D' y q U h ha hr
      obtain ⟨hb,h₁,h₂⟩ := T.values U cat h ha hr
      exact ⟨hb,h₁,h₂,equation_iff hb h₁ h₂⟩
    · intro hb hs
      have he := T.length_one cat hb hs
      exact ⟨he,equation_one D hb he⟩
  · intro D hb hn hm he
    exact equation_one D hb (value_congr hm he) (ratio_zero _ hn)

end Langlands.Endoscopy.CoTempered
