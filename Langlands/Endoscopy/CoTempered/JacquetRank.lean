import Langlands.Endoscopy.CoTempered.JacquetSelect
import Langlands.Endoscopy.CoTempered.GoodPartKeys

/-! # Fixed GL and tempered coordinates across a Jacquet step -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical

universe u g r i o t v k a l
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x y : Key K} {p : B.Presentation x}
    {q : B.Presentation y} {D : StarData.{u,g,r,i,o}} {T : StarKeyData D B p}

/-- Within a family the same Weil coordinates are available at every rank. -/
def StarCoordinates.atRank {F : StarFactors.{u}} {G H : Index (Quadratic V)}
    {base : V ≃ₜ* localWeilGroup F.F} (c : StarCoordinates F G base) (h : G.SameFamily H) :
    StarCoordinates F H base := by
  cases G <;> cases H <;> simp only [Index.SameFamily] at h
  all_goals try cases h
  all_goals exact ⟨c.move, c.agrees⟩

/-- The smaller presentation retains the GL block. The two parameters of the
new inducing member are given in the original common closure. -/
structure JacquetRank (T : StarKeyData D B p) (q : B.Presentation y) where
  change : RankChange x.G y.G
  one : q.t = 1
  j : Fin q.t
  block : q.gl j = p.gl T.j
  ψ₀ : ARep nonarchimedean (weilSubgroup D.factors.F D.factors.E) q.residual.G.degree
  φπ₀ : LRep nonarchimedean (weilSubgroup D.factors.F D.factors.E) q.residual.G.degree
  inducingParam : ∃ ψ, aClassOf ψ = q.residual.ψ.val ∧ ∀ w d a,
    Matrix.trace (ψ.val ((w,d),a)).val = Matrix.trace
      (ψ₀.val ((((T.field.atRank change.same).atRank q.same).move w,d),a)).val

namespace JacquetRank
variable (A : JacquetRank T q)

/-- The same measure, additive character and GL parameters, with the new
Arthur and ordinary parameters of the inducing member. -/
def factors : StarFactors.{u} :=
  { D.factors with n := q.residual.G.degree, ψ₀ := A.ψ₀, φπ₀ := A.φπ₀ }

/-- The common catalog identifies the GL block in the two ambient keys. -/
def inducing (cat : BlockTraceCatalog B) : StarInducing.{u,g,r,i,o,t,v,k} q where
  F := A.factors
  one := A.one
  j := A.j
  base := T.base
  extension := T.extension
  field := ⟨(T.field.atRank A.change.same).move, (T.field.atRank A.change.same).agrees⟩
  field₀ := ⟨((T.field.atRank A.change.same).atRank q.same).move,
    ((T.field.atRank A.change.same).atRank q.same).agrees⟩
  degree₀ := rfl
  ldim := by rw [A.block]; exact T.ldim
  adim := by rw [A.block]; exact T.adim
  gl := by
    intro w d a
    let c := T.field.atRank A.change.same
    let w' := T.field.move.symm (c.move w)
    have hw : T.field.move w' = c.move w := T.field.move.apply_symm_apply _
    have he : ground y.G w = ground x.G w' := by
      apply T.base.injective
      rw [← c.agrees, ← T.field.agrees, hw]
    refine ((cat y x _ _).mp A.block w w' he d a).trans ((T.gl w' d a).trans ?_)
    rw [hw]
    rfl
  inducingParam := A.inducingParam

/-- Good type is unchanged, also in the unitary case. -/
theorem good (range : StandardRange B) :
    B.C.goodType (B.P x).group (p.gl T.j) ↔ B.C.goodType (B.P y).group (q.gl A.j) := by
  rw [A.block]
  exact range.sign x y A.change _

private theorem sameTail {G H L : Index (Quadratic V)} (h : G.SameFamily H) (e : G.SameFamily L) :
    H.SameFamily L := by
  cases G <;> cases H <;> cases L <;> simp_all [Index.SameFamily]

private theorem tailParameter {n : ℕ} (h : T.τ.G.degree = n)
    (φ : LRep nonarchimedean (weilSubgroup D.factors.F D.factors.E) n)
    (hp : ∃ ψ, aClassOf ψ = T.τ.ψ.val ∧ ∀ w d a,
      Matrix.trace (ψ.val ((w,d),a)).val = Matrix.trace (φ.val (T.fieldτ.move w,d)).val) :
    ∃ φ' : LRep nonarchimedean (weilSubgroup D.factors.F D.factors.E) T.τ.G.degree,
      ∃ ψ, aClassOf ψ = T.τ.ψ.val ∧ ∀ w d a,
        Matrix.trace (ψ.val ((w,d),a)).val = Matrix.trace (φ'.val (T.fieldτ.move w,d)).val := by
  subst n
  exact ⟨φ,hp⟩

private theorem memberGenerator (X Y : StarMember.{g,r,i,o}) (h : X = Y) (e : Option X.J)
    (n : ℕ) (d : ∀ j, e = some j → X.family.dim j = n) :
    ∃ e' : Option Y.J, HEq e e' ∧ (∀ j, e' = some j → Y.family.dim j = n) ∧
      (e = none → e' = none) := by
  subst Y
  exact ⟨e, HEq.rfl, d, id⟩

/-- Reuse the tempered occurrence of the original datum, including its
chosen generator, without requiring uniqueness of the central constituent. -/
theorem tempered (cat : BlockTraceCatalog B) (range : StandardRange B) :
    ∃ C : StarTempered (A.inducing cat) T.τ, HEq D.eτ C.gen := by
  obtain ⟨φ,hφ⟩ := tailParameter (T := T) T.degreeτ D.φτ T.residualParam
  obtain ⟨e,he,hd,hn⟩ := memberGenerator _ _ T.residual D.eτ _ D.dim_eτ
  refine ⟨⟨sameTail A.change.same T.same, T.temp, ⟨T.fieldτ.move,T.fieldτ.agrees⟩,
    φ, hφ, e, hd, ?_, ?_⟩, he⟩
  · intro odd good
    obtain ⟨j,hj,ht⟩ := T.oddGood odd ((A.good range).mpr good)
    exact ⟨j,eq_of_heq (he.symm.trans hj),ht⟩
  · intro odd other
    exact hn (T.oddOther odd (fun good => other ((A.good range).mp good)))

variable {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} {Λ : Type l}
  {S : StandardModules.{g,r,l} Λ} {R : J.Operators} {N : q.Counts}
  {d : (B.packet q.residual).Occ} {cat : BlockTraceCatalog B}

/-- The smaller marked occurrence and its two standard module descriptions.
The embedding distinguishes it even when the ambient induction is reducible. -/
structure Selected (R : J.Operators) (N : q.Counts) (Q : StarSource (A.inducing cat) S d) where
  s : N.Summand ((B.packet q.residual).label d)
  Y : StarData.{u,g,r,i,o}
  U : StarKeyData Y B q
  mark : StarMarked R S U N ⟨d,s⟩
  factors : Y.factors = A.factors
  residual : Y.residual = D.residual
  generator : HEq Y.eτ D.eτ
  place : U.j = A.j
  base : HEq U.base T.base
  key : U.τ = T.τ
  occurrence : HEq U.residualOcc T.residualOcc
  line : mark.ρ = Q.ρ
  head : mark.hnt.m₀ = Q.m₀
  tail : mark.ordinary.key = Q.key
  member : HEq mark.ordinary.occ Q.occ
  weil : HEq mark.ordinary.weil Q.weil
  segments : HEq mark.ordinary.segment Q.segment
  embeds : ∀ s' : N.Summand ((B.packet q.residual).label d),
    S.Embeds (N.label _ s') (Q.m₀.hnt Q.ρ D.factors.a D.factors.b)
      ((B.packet T.τ).label T.residualOcc) ↔ s' = s

/-- Select at the original residual occurrence after the standard module
comparison identifies the cuspidal label and the tempered tail downstairs. -/
theorem select (sel : JacquetSelectStatement.{u,g,r,i,o,t,v,k,a,l}) (range : StandardRange B)
    (realization : R.Realizes q N) (Q : StarSource (A.inducing cat) S d)
    (inputs : ExistenceInputs N S Q.ρ D.factors.a D.factors.b) {ρ : Λ}
    (H : HNTRealization D S ρ) (line : Q.ρ = ρ)
    (tail : (⟨B.group Q.key,(B.packet Q.key).label Q.occ⟩ : Σ L : LocalGroup.{g}, L.Irr.{g,r}) =
      ⟨H.K₀,H.τ₀⟩) : Nonempty (A.Selected R N Q) := by
  obtain ⟨C,gen⟩ := A.tempered cat range
  obtain ⟨s,Y,U,M,f,r,g,j,b,z,c,l,h,k,o,w,t,e⟩ := sel R N realization S d (A.inducing cat) Q
    inputs D ρ H line rfl rfl tail T.τ T.residualOcc C T.residual gen
  exact ⟨⟨s,Y,U,M,f,r,g,j,b,z,c,l,h,k,o,w,t,e⟩⟩

end JacquetRank
end Langlands.Endoscopy.CoTempered
