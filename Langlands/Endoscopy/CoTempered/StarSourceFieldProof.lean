import Langlands.Endoscopy.CoTempered.StarSourceField
import Langlands.Endoscopy.CoTempered.StarCentralFieldProof
import Langlands.Endoscopy.CoTempered.ParameterSumProof
import Langlands.Endoscopy.CoTempered.StandardBlockSum

/-! # Realizing the source of the scalar calculation on a fixed field -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardParameter
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne NonabelianSystem.DeligneHenniart
open Langlands.VirtualRepresentation.Weil
universe u g r i o t v k l

/-- Membership in the same family of classical groups is transitive. -/
private theorem family_trans {V : Type t} [Group V] [TopologicalSpace V]
    (G H I : Index (Quadratic V)) (a : G.SameFamily H) (b : H.SameFamily I) :
    G.SameFamily I := by
  cases G <;> cases H <;> cases I <;> simp [Index.SameFamily] at * <;> grind

/-- A realization of a multiset of pieces transports along an equality of
degrees and a heterogeneous equality of the realized parameters. -/
private theorem realizes_heq {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {n n' : ℕ} {U : LRep nonarchimedean (weilSubgroup F E) n}
    {U' : LRep nonarchimedean (weilSubgroup F E) n'} {m : Multiset (Piece F E)}
    (e : n = n') (h : HEq U U') (hr : Realizes U m) : Realizes U' m := by
  subst n'
  rwa [← eq_of_heq h]

/-- Heterogeneously equal Weil representations of equal degrees have the same
irreducible constituents. -/
private theorem constituents_heq {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {n n' : ℕ} {U : weilSubgroup F E →* ComplexGL n} {U' : weilSubgroup F E →* ComplexGL n'}
    (e : n = n') (h : HEq U U') : matrixConstituents U = matrixConstituents U' := by
  subst n'
  rw [eq_of_heq h]

/-- The inducing data and the source of the scalar calculation exist at the
prescribed residual occurrence, with the full ordinary parameter realized as
the tempered parameter plus the paired segment parameters. -/
theorem starSourceField : StarSourceFieldStatement.{u,g,r,i,o,t,v,k,l} := by
  intro V _ _ K B P M coord C he ext base ψF μ hμ Λ S E x p hx hc hone j d X
  obtain ⟨φ,ψ,hψ,ht⟩ := M.tempered_param X.y X.temp
  let m : Multiset (Piece P.F P.E) :=
    ⟨_,φ⟩ ::ₘ paired P.lift (X.m.map fun s => ⟨S.size s,E.segment s⟩)
  have hm : (m.map Sigma.fst).sum = p.residual.G.degree := by
    unfold m
    rw [Multiset.map_cons, Multiset.sum_cons, degree_paired, Multiset.map_map]
    exact X.degree
  obtain ⟨φ₀,hφ₀⟩ := realizes_of_degree hm
  obtain ⟨A,hj,hP,ha,hψF,hmeasure,hφ,hδ,_,hρ⟩ :=
    starInducingField M coord C he ext base ψF μ hμ p hx hc hone j φ₀
  subst P
  subst j
  have hdim : B.C.lDim (p.gl A.j) = A.F.h.val := by simpa [ha] using A.ldim
  let Q : StarSource A S d := {
    ρ := X.ρ
    m₀ := X.m
    key := X.y
    same := X.same
    temp := X.temp
    occ := X.c
    standard := X.standard
    coord := ⟨M.move X.y,M.agrees X.y⟩
    φ := φ
    parameter := ⟨ψ,hψ,ht⟩
    weil := E.weil
    simple := E.simple
    continuous := E.continuous
    marked := X.marked.trans (constituents_heq hdim hρ.symm)
    segment := E.segment
    formula := fun s _ => E.coord.formula s
    decomposes := realizes_heq A.degree₀ hφ.symm hφ₀
    tempered := starCentralField A M ha hδ S X.ρ X.y X.c (family_trans _ _ _ p.same X.same)
      X.temp (fun odd => X.central (A.adim.symm ▸ odd)) }
  exact ⟨A,Q,rfl,rfl,ha,hψF,hmeasure,rfl,rfl,rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩

end Langlands.Endoscopy.CoTempered
