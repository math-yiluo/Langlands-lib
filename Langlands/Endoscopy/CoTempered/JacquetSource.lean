import Langlands.Endoscopy.CoTempered.JacquetMembership
import Langlands.Endoscopy.CoTempered.JacquetRetained

/-! # The ordinary source with the original GL parameters -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.JacquetSource
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil StandardParameter
open scoped Classical

universe u g r i o w t v k a l s
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {y : Key K} {q : B.Presentation y}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {z : Key K}
    {I J : StarInducing.{u,g,r,i,o,t,v,k} q}

/-- The Weil coordinates and the ordinary parameter of a tempered key
only require the place, independently of the inducing GL parameters. -/
structure Tail (P : StarPlace.{u,t} V) (z : Key K) where
  move : z.G.Weil ≃ₜ* ↥(weilSubgroup P.F P.E)
  agrees : ∀ w, (move w).val = P.base (ground z.G w)
  φ : LRep nonarchimedean (weilSubgroup P.F P.E) z.G.degree
  parameter : ∃ ψ, aClassOf ψ = z.ψ.val ∧ ∀ w d a,
    Matrix.trace (ψ.val ((w,d),a)).val = Matrix.trace (φ.val (move w,d)).val

private theorem trace_one (X : StarFactors.{u}) (w : weilSubgroup X.F X.E) (d : SL₂) :
    Matrix.trace (X.gl.val ((w,d),1)).val = (X.b.val : ℂ) * Matrix.trace (X.δ.val (w,d)).val := by
  change (∑ j, (X.gl.val ((w,d),1)).val j j) = (X.b.val : ℂ) * ∑ j, (X.δ.val (w,d)).val j j
  refine Eq.trans ((finProdFinEquiv (m := X.h.val * X.a.val) (n := X.b.val)).sum_comp
    (fun j => (X.gl.val ((w,d),1)).val j j)).symm ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he (i : Fin X.b) : (X.gl.val ((w,d),1)).val (finProdFinEquiv (j,i))
      (finProdFinEquiv (j,i)) = (X.δ.val (w,d)).val j j := by
    refine (X.arthur (w,d) 1 j j i i).trans ?_
    have h : GlobalGL.arthurEntry X.b 1 i i = 1 := by
      simp [GlobalGL.arthurEntry, Polynomial.coeff_X_pow]
    rw [h,mul_one]
    rfl
  simp [he]

private theorem read (A : StarInducing.{u,g,r,i,o,t,v,k} q) (x : Key K)
    (c : StarCoordinates A.F x.G A.base) (w : x.G.Weil) (w' : y.G.Weil)
    (hw : ground y.G w' = ground x.G w) (d : SL₂) :
    Matrix.trace ((B.block y.G y.field_eq (q.gl A.j)).val ((w',d),1)).val =
      (A.F.b.val : ℂ) * Matrix.trace (A.F.δ.val (c.move w,d)).val := by
  have he : A.field.move w' = c.move w := Subtype.ext (by rw [A.field.agrees,c.agrees,hw])
  rw [A.gl,he,trace_one]

private theorem length (hj : I.j = J.j) : I.F.b = J.F.b :=
  Subtype.ext (I.adim.symm.trans ((congrArg (fun j => B.C.arthurDim (q.gl j)) hj).trans J.adim))

/-- Changing the parameter representatives of the same GL block preserves
all the tempered alternatives, including the odd-length generator. -/
theorem tempered (hp : I.F.place I.base = J.F.place J.base) (hj : I.j = J.j)
    (T : StarTempered I z) : Nonempty (StarTempered J z) := by
  have ex : Nonempty (Tail (J.F.place J.base) z) := by
    rw [← hp]
    exact ⟨⟨T.field.move,T.field.agrees,T.φ,T.parameter⟩⟩
  obtain ⟨P⟩ := ex
  let c : StarCoordinates J.F z.G J.base := ⟨P.move,P.agrees⟩
  have hb := length hj
  refine ⟨⟨T.same,T.temp,c,P.φ,P.parameter,T.gen,?_,?_,?_⟩⟩
  · intro j h
    rw [T.dim j h,← I.ldim,← J.ldim,hj]
  · intro odd good
    rw [← hj] at good
    obtain ⟨j,hj',ht⟩ := T.oddGood (hb.symm ▸ odd) good
    refine ⟨j,hj',fun w d a => ?_⟩
    let w' := J.field.move.symm (c.move w)
    have hw : ground y.G w' = ground z.G w := by
      apply J.base.injective
      rw [← J.field.agrees,← c.agrees]
      simp [w']
    have h := read I z T.field w w' hw d
    rw [hj,read J z c w w' hw d,hb] at h
    rw [ht]
    exact (mul_left_cancel₀ (show (J.F.b.val : ℂ) ≠ 0 by exact_mod_cast J.F.b.ne_zero) h).symm
  · intro odd other
    rw [← hj] at other
    exact T.oddOther (hb.symm ▸ odd) other

/-- The parameter data of a standard module, indexed by the common place
and the degree of the inducing classical group. -/
structure Reading (P : StarPlace.{u,t} V) (S : StandardModules.{g,r,l} Λ)
    (m : HalfMultisegment Λ) (z : Key K) (n : ℕ) extends Tail P z where
  weil : ∀ b : Λ, weilSubgroup P.F P.E →* ComplexGL (S.deg b)
  simple : ∀ b, (matrixObject (weil b)).IsIrreducible
  continuous : ∀ b, (matrixObject (weil b)).IsContinuous
  segment : ∀ s : HalfSegment Λ, LRep nonarchimedean (weilSubgroup P.F P.E) (S.size s)
  formula : ∀ s ∈ m, ∀ w d j k r t,
    ((segment s).val (w,d)).val (finProdFinEquiv (j,r)) (finProdFinEquiv (k,t)) =
      ((artinNorm P.F P.E).half w : ℂ) ^ s.mid *
        (weil s.ρ w).val j k * GlobalGL.arthurEntry s.len d r t
  φ₀ : LRep nonarchimedean (weilSubgroup P.F P.E) n
  decomposes : Realizes φ₀ (⟨_,φ⟩ ::ₘ paired P.lift (m.map fun s => ⟨_,segment s⟩))

variable {x : Key K} {p : B.Presentation x} {D : StarData.{u,g,r,i,o}}
    {T : StarKeyData D B p} {d : (B.packet q.residual).Occ}

private theorem readSource (Q : StarSource I S d) (hp : I.F.place I.base = D.factors.place T.base) :
    ∃ U : Reading (D.factors.place T.base) S Q.m₀ Q.key q.residual.G.degree,
      HEq U.weil Q.weil ∧ HEq U.segment Q.segment := by
  rw [← hp,I.degree₀]
  exact ⟨⟨⟨Q.coord.move,Q.coord.agrees,Q.φ,Q.parameter⟩,Q.weil,Q.simple,Q.continuous,
    Q.segment,Q.formula,I.F.φπ₀,Q.decomposes⟩,HEq.rfl,HEq.rfl⟩

set_option maxHeartbeats 800000 in
/-- Read the standard module at a restored one-block presentation in the
original field coordinates. Keep the ordinary parameter decomposition and
all possible central inductions while retaining the original GL block. -/
theorem restore (cat : BlockTraceCatalog B) (change : RankChange x.G y.G)
    (hj : q.gl I.j = p.gl T.j) (hp : I.F.place I.base = D.factors.place T.base)
    (ha : I.F.a = D.factors.a) (Q : StarSource I S d)
    (weil : ∀ b : Λ, weilSubgroup D.factors.F D.factors.E →* ComplexGL (S.deg b))
    (he : HEq Q.weil weil) (marked : matrixConstituents (weil Q.ρ) = matrixConstituents D.factors.ρ) :
    ∃ (R : JacquetRank T q) (U : StarSource (R.inducing cat) S d),
      U.ρ = Q.ρ ∧ U.m₀ = Q.m₀ ∧ U.key = Q.key ∧ HEq U.occ Q.occ ∧
      HEq U.weil Q.weil ∧ HEq U.segment Q.segment := by
  obtain ⟨P,hw,hs⟩ := readSource Q hp
  let R := JacquetRank.ofResidual T q change I.one I.j hj P.φ₀
  let J := R.inducing cat
  have eq : I.j = J.j := rfl
  have hb : I.F.b = D.factors.b := length eq
  have hw' : P.weil = weil := eq_of_heq (hw.trans he)
  subst weil
  let U : StarSource J S d := {
    ρ := Q.ρ
    m₀ := Q.m₀
    key := Q.key
    same := Q.same
    temp := Q.temp
    occ := Q.occ
    standard := Q.standard
    coord := ⟨P.move,P.agrees⟩
    φ := P.φ
    parameter := P.parameter
    weil := P.weil
    simple := P.simple
    continuous := P.continuous
    marked := marked
    segment := P.segment
    formula := P.formula
    decomposes := P.decomposes
    tempered := by
      intro H τ h
      change S.HNTTempered Q.ρ D.factors.a D.factors.b _ _ at h
      rw [← ha,← hb] at h
      obtain ⟨z,c,hc,⟨A⟩⟩ := Q.tempered H τ h
      exact ⟨z,c,hc,tempered (J := J) hp eq A⟩ }
  exact ⟨R,U,rfl,rfl,rfl,HEq.rfl,hw,hs⟩

end Langlands.Endoscopy.CoTempered.JacquetSource

namespace Langlands.Endoscopy.CoTempered.JacquetRetained.Smaller
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind PacketCoordinates
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u g r i o w t v k a l
variable {V : Type t} [Group V] [TopologicalSpace V]
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S}
    {W : Type w} {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension)))}
    {τ : TableOcc (L.table G.extension)} (D : Smaller c.T τ)

local notation "B₀" => L.table G.extension

/-- The range test uses only the retained block and the residual Arthur
parameter, so it is available before choosing the new standard module. -/
theorem inRange (swap : (B₀).Swap D.q.residual) : InRange G D.y := by
  let e := ((c.T.field.atRank D.change.same).atRank D.q.same).move
  let R := D.rank (associatedArtinRep (JacquetRank.transportA e D.q.residual.ψ.val.out))
  exact ⟨.inr ((R.ambient_lt D.strict).trans_le c.inRange.1.bound),
    R.ambient_co A.M (L.presents _) c.inRange.1.2 swap⟩

set_option maxHeartbeats 1200000 in
/-- Use a standard row on the retained cuspidal line at the smaller
inducing occurrence. The source has the specified standard module and
the original segment representatives and GL factors. -/
theorem source (src : StarSourceFieldStatement.{u,g,max g r,i,o,t,v,k,l})
    (coord : PacketCoordinates B₀) (Z : StarRowLabels c) (swap : (B₀).Swap D.q.residual)
    {j : Fin D.q.t} {d : ((B₀).packet D.q.residual).Occ}
    (X : StarStandardRow A.M A.E D.q j d) (line : X.ρ = c.mark.ρ)
    {N : D.q.Counts} (inputs : ExistenceInputs N S X.ρ 1 ⟨_, (B₀).C.arthurPos (D.q.gl j)⟩) :
    ∃ (R : JacquetRank c.T D.q) (Q : StarSource (R.inducing Z.catalog) S d),
      Q.ρ = c.mark.ρ ∧ Q.m₀ = X.m ∧ Q.key = X.y ∧ HEq Q.occ X.c ∧
      R.FieldSource (Z := Z) Q ∧ ExistenceInputs N S Q.ρ c.X.D.factors.a c.X.D.factors.b := by
  obtain ⟨I,Q,_,hp,ha,_,_,hρ,hm,hk,ho,hw,hs⟩ :=
    src A.M coord A.C A.rep A.ext A.base A.ψF A.μ A.selfDual A.E D.q
      (L.presents _ _) (D.inRange swap).2 D.one j d X
  have fix := c.inRange.2.1
  obtain ⟨R,U,hρ',hm',hk',ho',hw',hs'⟩ :=
    JacquetSource.restore Z.catalog D.change (D.block I.j) (hp.trans fix.1.symm)
      (ha.trans fix.2.1.symm) Q c.mark.ordinary.weil (hw.trans c.inRange.2.2.1.symm)
      (by rw [hρ,line]; exact c.mark.ordinary.marked)
  refine ⟨R,U,hρ'.trans (hρ.trans line),hm'.trans hm,hk'.trans hk,ho'.trans ho,
    ⟨hw'.trans hw,hs'.trans hs⟩,?_⟩
  have hb : (⟨_,(B₀).C.arthurPos (D.q.gl j)⟩ : ℕ+) = c.X.D.factors.b :=
    Subtype.ext ((congrArg (B₀).C.arthurDim (D.block j)).trans c.T.adim)
  rw [hρ',hρ,fix.2.1,← hb]
  exact inputs

end Langlands.Endoscopy.CoTempered.JacquetRetained.Smaller
