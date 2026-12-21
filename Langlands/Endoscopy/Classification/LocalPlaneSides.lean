import Langlands.Endoscopy.Classification.SwapCatalog
import Langlands.LocalFactor.ConductorExponentStatement

/-! # Identifying the whole factor in the ordinary odd orthogonal splitting -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet Parameter Parameter.LocalKind Index Matrix
open Langlands.LocalFactor CommonClosure ConductorExponent Langlands.Weil.Local
open scoped Classical
universe u v w i g r o a

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W]
    {B : PacketTable.{u,v,w,i,g,r,o} (W := W) none}
    {x y : Key (W := W) none} (R : B.OrdinaryCatalog)

private theorem trivial_trace {m n : ℕ} (P : ARep nonarchimedean W m)
    (Q : ARep nonarchimedean W n) (χ : W →ₜ* ℂˣ) (hc : IsCompact (closure (Set.range χ)))
    (hχ : χ.toMonoidHom = 1)
    (h : (⟨_,aClassOf Q⟩ : Σ k, AClass nonarchimedean W k) =
      ⟨_, twistAClass χ hc (aClassOf P)⟩) (z : ASource nonarchimedean W) :
    trace (Q.val z).val = trace (P.val z).val := by
  have e : n = m := congrArg Sigma.fst h
  subst n
  have he : aClassOf (twistA χ hc P) = aClassOf Q := eq_of_heq (Sigma.mk.inj h).2.symm
  obtain ⟨u, hu⟩ := Quotient.exact he
  have hq : Q.val z = u * (twistA χ hc P).val z * u⁻¹ := by
    rw [hu, mul_inv_cancel_right]
  rw [hq, Units.val_mul, Units.val_mul, Matrix.trace_units_conj]
  have hone : χ z.1.1 = 1 := DFunLike.congr_fun hχ _
  change trace (GeneralLinearGroup.scalar _ (χ z.1.1) * P.val z).val = _
  rw [hone, map_one, one_mul]

theorem OrdinaryCatalog.trace_of_pullback_one (x : Key (W := W) none) (η)
    (hη : B.C.character η) (hs : ∀ z, η (B.C.conjugate z) = (η z)⁻¹)
    (h1 : η.comp R.toUnits = 1) (b : B.C.Block) (z : ASource nonarchimedean x.G.Weil) :
    trace ((B.block x.G x.field_eq (B.C.twist η b)).val z).val =
      trace ((B.block x.G x.field_eq b).val z).val := by
  obtain ⟨χ,hc,hχ,ht⟩ := R.twist η hη hs b
  obtain ⟨⟨w,d⟩,a⟩ := z
  obtain ⟨v,rfl⟩ := (R.models.weil x.G x.field_eq).symm.surjective w
  rw [R.models.trace, R.models.trace]
  exact trivial_trace _ _ χ hc (hχ.trans h1) ht _

theorem OrdinaryCatalog.key_of_pullback_one (ss : SemisimpleParameters (W := W) none)
    (hp : ∀ z, B.Presents z) (hg : y.G = x.G)
    (η) (hη : B.C.character η) (hs : ∀ z, η (B.C.conjugate z) = (η z)⁻¹)
    (h1 : η.comp R.toUnits = 1) (hb : (B.P y).blocks = (B.P x).blocks.map (B.C.twist η)) :
    y = x := by
  obtain ⟨G, hx, ψ⟩ := x
  obtain ⟨H, hy, φ⟩ := y
  change H = G at hg
  subst H
  obtain ⟨ρ, he, hρ⟩ := (hp ⟨G,hx,ψ⟩).1
  obtain ⟨τ, ht, hτ⟩ := (hp ⟨G,hx,φ⟩).1
  have eq : (matrixObject τ.val).representation.character =
      (matrixObject ρ.val).representation.character := by
    funext z
    change LinearMap.trace ℂ _ (toLin' (τ.val z).val) = LinearMap.trace ℂ _ (toLin' (ρ.val z).val)
    rw [trace_toLin'_eq, trace_toLin'_eq, hτ, hρ, hb, Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun b _ =>
      R.trace_of_pullback_one ⟨G,hx,ψ⟩ η hη hs h1 b z)
  obtain ⟨f⟩ := GaloisRepresentation.QuadraticFrobeniusPatching.equiv_of_character_eq
    (ss G hx τ) (ss G hx ρ) eq
  let m : ComplexGL G.degree := GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv f.toLinearEquiv)
  refine congrArg (fun a : G.Param => Key.mk G hx a) (Subtype.ext ?_)
  change φ.val = ψ.val
  rw [← ht, ← he]
  refine Quotient.sound ⟨m, fun z => ?_⟩
  change m * τ.val z = ρ.val z * m
  apply GeneralLinearGroup.toLin.injective
  rw [map_mul, map_mul, show GeneralLinearGroup.toLin m = _ from
    GeneralLinearGroup.toLin.apply_symm_apply _]
  exact Units.ext (f.isIntertwining' z)

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

theorem semisimpleParameters_base : SemisimpleParameters (W := localWeilGroup F) none := by
  let e : localWeilGroup F ≃ₜ* ↥(weilSubgroup F (base F)) :=
    { toFun := baseInclusion F
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := (baseInclusion F).continuous
      continuous_invFun := continuous_subtype_val }
  exact semisimpleParameters_of_key F (base F) ((oddSO 1).key (plane (localWeilGroup F) true)) e

variable {N : Multiset B.C.Block}

/-- Both groups in the ordinary splitting are odd orthogonal. The factor
carrying the whole parameter has trivial twisting character on the Weil group. -/
def Side.OrdinaryOdd (d : B.Side x N) (R : B.OrdinaryCatalog) : Prop :=
  d.key.G.kind = .oddSO ∧ (N = (B.P x).blocks → d.factor.eta.comp R.toUnits = 1)

private theorem odd_eq (G H : Index (Quadratic W)) (hG : G.kind = .oddSO) (hH : H.kind = .oddSO)
    (h : G.degree = H.degree) : G = H := by
  cases G <;> cases H <;> simp_all only [Index.kind, Index.degree, reduceCtorEq, oddSO.injEq]
  omega

theorem Side.whole_eq (d : B.Side x N) (hd : d.OrdinaryOdd R)
    (ss : SemisimpleParameters (W := W) none) (hp : ∀ z, B.Presents z)
    (hk : x.G.kind = .oddSO) (hN : N = (B.P x).blocks) : d.key = x := by
  have hb : (B.P d.key).blocks = (B.P x).blocks.map (B.C.twist d.factor.eta) := by
    rw [d.eq, d.factor.twisted]
    exact congrArg (Multiset.map (B.C.twist d.factor.eta)) hN
  have hdeg : d.key.G.degree = x.G.degree := by
    rw [← B.degree, ← B.degree, hb, ECR.Catalog.dimension, ECR.Catalog.dimension,
      Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun b _ =>
      B.twist_dim _ d.factor.isCharacter b)
  have he : d.key.G = x.G := odd_eq _ _ hd.1 hk hdeg
  exact R.key_of_pullback_one ss hp he _ d.factor.isCharacter d.factor.selfDual (hd.2 hN) hb

theorem Side.empty_odd (d : B.Side x N) (hd : d.OrdinaryOdd R)
    (hN : N = 0) : d.key.G = oddSO 0 := by
  apply odd_eq _ _ hd.1 rfl
  subst N
  rw [← B.degree, d.eq, d.factor.twisted]
  simp [ECR.Catalog.dimension, Index.degree]

theorem Swap.phi_zero (d : B.Swap x) (hx : x.G.degree = 0) : d.φ = x.ψ := by
  have aux {V : Type u} [Group V] [TopologicalSpace V] {n : ℕ} (hn : n = 0)
      (c c' : AClass nonarchimedean V n) : c = c' := by
    subst n
    induction c using Quotient.inductionOn with
    | _ ρ =>
      induction c' using Quotient.inductionOn with
      | _ τ =>
        have hh : ρ = τ := by
          apply Subtype.ext
          apply MonoidHom.ext
          intro z
          apply Units.ext
          ext j
          exact Fin.elim0 j
        rw [hh]
  exact Subtype.ext (aux hx _ _)

end PacketTable

namespace LocalSystem
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F)) (R : (L.table none).OrdinaryCatalog)

def OrdinaryPlane : Prop :=
  let x := (oddSO 1).key (plane (localWeilGroup F) true)
  ∀ s, let d := (L.transfer none).choice x s
       d.pos.OrdinaryOdd R ∧ d.neg.OrdinaryOdd R

theorem ordinaryPlane_keys (h : L.OrdinaryPlane R) :
    let x := (oddSO 1).key (plane (localWeilGroup F) true)
    ∀ s, let d := (L.transfer none).choice x s
         (s = 0 → d.pos.key = x ∧ d.neg.key.G = oddSO 0) ∧
         (s ≠ 0 → d.pos.key.G = oddSO 0 ∧ d.neg.key = x) := by
  intro x s d
  obtain ⟨_, _, _, _, _, _, hb⟩ := L.arthur_block
  obtain ⟨hz, hn⟩ := (L.table none).plus_minus hb s
  obtain ⟨hp, hm⟩ := h s
  have ss := PacketTable.semisimpleParameters_base F
  exact ⟨fun h0 => ⟨d.pos.whole_eq R hp ss (L.presents none) rfl (hz h0).1,
      d.neg.empty_odd R hm (hz h0).2⟩,
    fun h0 => ⟨d.pos.empty_odd R hp (hn h0).1,
      d.neg.whole_eq R hm ss (L.presents none) rfl (hn h0).2⟩⟩

end LocalSystem
end Langlands.Endoscopy.Classification
