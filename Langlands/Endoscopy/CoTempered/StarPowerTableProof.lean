import Langlands.Endoscopy.CoTempered.StarPowerTable

/-! # Constructing the bounded table of actual powers -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR Packet.BlockProjection
open scoped Classical
universe t v k i g r o a w u z

private theorem kind_of_family {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} (B : PacketTable.{t,v,k,i,g,r,o} K)
    {x y : Key K} (h : x.G.SameFamily y.G) : B.C.kind (B.P x).group = B.C.kind (B.P y).group := by
  rw [B.kind,B.kind,B.group_eq,B.group_eq]
  generalize x.G = X, y.G = Y at h ⊢
  cases X <;> cases Y <;> simp_all [Index.SameFamily,Index.kind]

set_option maxHeartbeats 2000000 in
/-- The bounded table on the given labels, with actual operators and the
previous derivative at a vanishing odd power. -/
theorem starPowerTable : StarPowerTableStatement.{t,v,k,i,g,r,o,a,w,u,z} := by
  intro lem criterion V _ _ L G K temp pair spec B E _ _ W _ F base basis M D cat labels A
  have code := (lem.spectral L G K temp spec).1
  have paired (x : Key K) (bound : x.G.degree ≤ G.degree) (t : x.G.Tempered x.ψ) :
      B.PairingBijection x := by
    obtain ⟨J,rfl,ψ⟩ := x
    obtain ⟨hi,hs⟩ := pair J bound ψ t
    refine ⟨fun _ _ h => Subtype.ext (hi h),fun χ => ?_⟩
    obtain ⟨j,hj⟩ := hs χ
    exact ⟨⟨j,bound⟩,hj⟩
  obtain ⟨jac,actual⟩ := (lem.operators D A.tower A.finite A.nonzero).1
  have top (σ : TableOcc B) (ρ : W) (d : ℕ) (hd : 2 ≤ d) (hm : (ρ,d) ∈ σ.param M) :
      Nonempty ((tableSpectrum B M code jac).Top.{w,max o t,max (r+1) g v,i,o,max g (r+1)} σ ρ d) := by
    obtain ⟨y,ty,good,same,low⟩ := A.lower σ ρ d hd hm
    obtain ⟨e,⟨source⟩⟩ := labels _ σ.tempered
    obtain ⟨e',⟨target⟩⟩ := labels y ty
    obtain ⟨C,rfl,deg,route⟩ := lem.cut D A.tower cat basis M σ ρ d hd (A.rank ρ)
      y ty good same source target low
    have left : σ.key.G.degree ≤ G.degree := σ.occ.property
    have right : C.key.G.degree ≤ G.degree := le_trans (by rw [deg]; exact Nat.le_add_right _ _) left
    have twist (he : B.C.kind (B.P C.key).group = .evenO) :
        B.S.TwistComparison (B.packet σ.key) (B.packet C.key) (C.matrix jac) := by
      apply Classical.choice
      have hl := (kind_of_family B same).trans he
      obtain ⟨_,s,_,_,⟨hs⟩⟩ := A.action _ left σ.tempered hl
      obtain ⟨_,t',_,_,⟨ht⟩⟩ := A.action _ right ty he
      exact (lem.twist D A.signs jac actual _ _ (A.regular _ left σ.tempered hl)
        (A.regular _ right ty he) s t' ρ d ((σ.param M).count (ρ,d))).2 hs ht
    obtain ⟨Z,recur,diagrams⟩ := A.diagrams jac actual σ ρ d hd hm C same
    refine (lem.power C code D jac actual route (paired _ left σ.tempered).1
      (paired _ right ty) (lem.independence.2 B _) twist ?_).2
    apply recur.supported (copies := Finset.univ.filter fun j => C.row.label j = (ρ,d))
    intro x
    obtain ⟨n,hn,m,hm,⟨H⟩⟩ := diagrams x
    exact ⟨n,hn,m,hm,H.comparison⟩
  let T : JacquetTable B W := ⟨M,code,jac,top⟩
  refine ⟨T,rfl,actual,T.previous_of_restrict ?_ (A.restrictions jac actual code)⟩
  exact criterion T.spectrum (fun σ ρ d _ _ => TableOcc.gen_sq T.L σ ρ d) T.top

end Langlands.Endoscopy.CoTempered
