import Langlands.Endoscopy.Classification.SwapCoordinates
import Langlands.Correspondence.HenniartGaloisPullback
import Langlands.Endoscopy.ECR.GoodParity

/-! # The Weil representations of swapped tempered blocks -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered.StarFieldModels
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Parameter.GlobalGL MainDiagram
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u v w i g r o t
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {P : StarPlace.{t,u} W} (M : StarFieldModels P B)
    {x : Key K}

private theorem entry_one {n : ℕ+} (hn : n.val = 1) (z : SL₂) (j k : Fin n) :
    arthurEntry n z j k = arthurEntry n 1 j k := by
  have hk : k.val = 0 := by omega
  simp only [arthurEntry, hk, hn, Nat.sub_self, pow_zero]

private theorem length_one {m n : ℕ+} {φ : LRep nonarchimedean (weilSubgroup P.F P.E) m}
    {ψ : ARep nonarchimedean (weilSubgroup P.F P.E) (m.val * n.val)}
    (h : TensorFormula m n φ ψ.val) (hn : n.val = 1) : TemperedA ψ := by
  intro z
  suffices ψ.val (1,z) = ψ.val (1,1) by exact this.trans (map_one ψ.val)
  apply Units.ext
  ext i j
  obtain ⟨⟨i,l⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j,k⟩,rfl⟩ := finProdFinEquiv.surjective j
  rw [h, h, entry_one hn z]

private theorem swap_tempered {b d : B.C.Block} (h : M.Swapped b d)
    (hd : B.C.arthurDim d = 1) : TemperedA (swapRep (M.rep b)) := by
  have ha : TemperedAClass (aClassOf (swapRep (M.rep b))) := by
    apply (show TemperedAClass (aClassOf (M.rep d)) =
      TemperedAClass (aClassOf (swapRep (M.rep b))) from
      congrArg (fun p : Σ n, AClass nonarchimedean (weilSubgroup P.F P.E) n =>
        TemperedAClass p.2) h).mp
    exact ⟨_,rfl,length_one (M.tensor d) hd⟩
  obtain ⟨ψ,hψ,ht⟩ := ha
  obtain ⟨m,hm⟩ := Quotient.exact hψ
  intro z
  have he : m * ψ.val (1,z) = (swapRep (M.rep b)).val (1,z) * m := hm (1,z)
  rw [ht z, mul_one] at he
  exact mul_right_cancel (he.symm.trans (one_mul m).symm)

/-- Triviality on the Deligne group for every occurrence, including paired blocks. -/
def TrivialDeligne (x : Key K) : Prop :=
  ∀ b ∈ (B.P x).blocks, ∀ z : SL₂, (M.first b).val (1,z) = 1

theorem trivialDeligne (d : B.Swap x) (A : PacketCoordinates B)
    (catalog : StarCatalogStatement.{u,v,w,i,g,r,o,t})
    (labels : SwapLabelsStatement.{u,v,w,i,g,r,o})
    (exchange : FieldExchangeStatement.{t,u,v,w,i,g,r,o})
    (closed : ∀ b, ∃ c, M.Swapped b c) (hp : ∀ y, B.Presents y) : M.TrivialDeligne x := by
  obtain ⟨σ,hσ,_,hx,_⟩ := exchange M A closed
  have hg : GroundCompatible M.models := by
    intro y z u v
    rw [← P.base.injective.eq_iff, ← M.agrees y, ← M.agrees z, Subtype.val_inj]
  obtain ⟨_,_,ht,_⟩ := labels x d.φ σ d.swapped (hp x) (hp _) (hx x) ((catalog A _ hg).2 x)
  intro b hb z
  have hmem : σ b ∈ (B.P d.original).blocks := ht ▸ Multiset.mem_map_of_mem σ hb
  have ha := M.swap_tempered (hσ b) ((hp d.original).2.mp d.tempered _ hmem)
  have hz : (M.rep b).val ((1,z),1) = (M.rep b).val ((1,1),1) :=
    (ha z).trans (ha 1).symm
  let l : Fin (B.C.arthurDim b) := ⟨0,B.C.arthurPos b⟩
  refine Eq.trans ?_ (show (M.first b).val (1,1) = 1 from map_one _)
  apply Units.ext
  ext j k
  have he := M.tensor b (1,z) 1 j k l l
  have he' := he.symm.trans (congrArg (fun m : ComplexGL (B.C.dim b) =>
    m.val (finProdFinEquiv (j,l)) (finProdFinEquiv (k,l))) hz)
  have het := he'.trans (M.tensor b (1,1) 1 j k l l)
  simp [arthurEntry, l] at het
  exact het

variable {M} (h : M.TrivialDeligne x) {b : B.C.Block} (hb : b ∈ (B.P x).blocks)

include h hb in
theorem first_eq (w : weilSubgroup P.F P.E) (z : SL₂) :
    (M.first b).val (w,z) = wdWeil (artinNorm P.F P.E) (M.first b) w := by
  have he (a : SL₂) : (M.first b).val (w,a) = (M.first b).val (w,1) := by
    calc
      _ = (M.first b).val ((w,1) * (1,a)) := by simp
      _ = _ := by rw [map_mul, h b hb a, mul_one]
  exact (he z).trans (he _).symm

/-- The first factor remains irreducible upon restriction to the norm graph. -/
def weilBlock (h : M.TrivialDeligne x) (hb : b ∈ (B.P x).blocks) :
    WeilArthurBlock P.F P.E ⟨_,B.C.lPos b⟩ ⟨_,B.C.arthurPos b⟩ where
  φ := M.first b
  A := M.rep b
  tensor := M.tensor b
  simple := by
    apply (Henniart.LocalNumerical.isIrreducible_comp_iff_of_forall_exists
      (matrixObject (M.first b).val).representation
      ((MonoidHom.id _).prod (artinNorm P.F P.E).diagonal) ?_).mpr (M.simple b)
    rintro ⟨w,z⟩
    refine ⟨w,?_⟩
    change Matrix.toLin' (wdWeil (artinNorm P.F P.E) (M.first b) w).val =
      Matrix.toLin' ((M.first b).val (w,z)).val
    rw [first_eq h hb w z]

include h hb in
theorem weil_parity (hg : B.C.goodType (B.P x).group b) :
    HasParity (weilAction P.lift) (wdWeil (artinNorm P.F P.E) (M.first b))
      (M.sign (B.P x).group * (-1) ^ (B.C.arthurDim b - 1)) := by
  have hp := (M.tensor b).parity_first (G := weilSubgroup P.F P.E) (k := nonarchimedean)
    (D := (weilAction P.lift).prodTrivial SL₂)
    ((M.good _ _).mp hg)
  let f : weilSubgroup P.F P.E →* weilSubgroup P.F P.E × SL₂ := (MonoidHom.id _).prod 1
  have he : wdWeil (artinNorm P.F P.E) (M.first b) = (M.first b).val.comp f := by
    exact MonoidHom.ext fun w => (first_eq h hb w 1).symm
  rw [he]
  exact hp.pullback f 1 (fun _ => rfl) (map_one _) (fun _ => Commute.one_left _)
    (by rw [one_mul, one_mul]; rfl)

/-- Good blocks with a common Weil base have the same length parity.
The conjugation may be trivial or given by the quadratic lift. -/
theorem even_iff {c : B.C.Block} (h : M.TrivialDeligne x)
    (hb : b ∈ (B.P x).blocks) (hc : c ∈ (B.P x).blocks)
    (gb : B.C.goodType (B.P x).group b) (gc : B.C.goodType (B.P x).group c)
    (he : (weilBlock h hb).base = (weilBlock h hc).base) :
    Even (B.C.arthurDim b) ↔ Even (B.C.arthurDim c) := by
  obtain ⟨e⟩ := (weilBlock h hb).equiv_of_base_eq (weilBlock h hc) he
  have hn : M.sign (B.P x).group ≠ 0 := by
    rcases ((M.good _ _).mp gb).1 with h | h <;> rw [h] <;> norm_num
  have heq := mul_left_cancel₀ hn (HasParity.unique (weilBlock h hb).simple
    (weil_parity h hb gb) (HasParity.pull e (weil_parity h hc gc)))
  have hd := congrArg (fun z : ℂ => z * (-1)) heq
  rw [← pow_succ, ← pow_succ, Nat.sub_add_cancel (B.C.arthurPos b),
    Nat.sub_add_cancel (B.C.arthurPos c)] at hd
  have ht : (-1 : ℂ) ≠ 1 := by norm_num
  rw [← neg_one_pow_eq_one_iff_even ht, hd, neg_one_pow_eq_one_iff_even ht]

end Langlands.Endoscopy.CoTempered.StarFieldModels
