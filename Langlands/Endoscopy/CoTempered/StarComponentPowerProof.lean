import Langlands.Endoscopy.CoTempered.StarComponentPower
import Langlands.Endoscopy.Generic.DescentProof
import Mathlib.Logic.Equiv.Fintype

/-! # Component packet labels and the positive powers of Jacquet operators -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
namespace StarComponentPower
section
open Langlands.Endoscopy.Classification StarSpectral
open scoped Classical
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}

/-- ECR1 at a key with tempered blocks: the ordinary rows sum to the twisted row
times the index `[G : G°]`. -/
private theorem row_sum (x : Key K) (h : D.ECR1 x) (ht : Generic.TemperedBlocks (B.P x)) :
    (∑ j : (B.packet x).Occ, vec D x (some j)) =
      (↑(B.C.kind (B.P x).group).index : ℂ) • vec D x none := by
  apply Subtype.ext
  funext p
  have hn : (↑(B.C.kind (B.P x).group).index : ℂ) ≠ 0 := by
    cases B.C.kind (B.P x).group <;> norm_num [ECR.Kind.index]
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, vec, row, smul_eq_mul]
  rw [h _ _ p.property, ECR.Spectrum.connectedValue, ECR.Spectrum.distribution,
    ← mul_assoc, mul_inv_cancel₀ hn, one_mul, ht.sArthur_eq_zero]
  simp

/-- Under the comparison and ECR1 at both keys, no group and irreducible class
occurs at both keys. -/
private theorem disjoint {x y : Key K} (hc : Comparison D x y)
    (hx : D.ECR1 x) (hy : D.ECR1 y) (tx : Generic.TemperedBlocks (B.P x))
    (ty : Generic.TemperedBlocks (B.P y)) (j : (B.packet x).Occ) (k : (B.packet y).Occ) :
    (⟨(B.P x).group, (B.packet x).label j⟩ : TableIrr B) ≠
      ⟨(B.P y).group, (B.packet y).label k⟩ := by
  intro he
  obtain ⟨F,hF,hn,hp⟩ := hc
  have hz : F (∑ i : (B.packet x).Occ, vec D x (some i))
      (∑ l : (B.packet y).Occ, vec D y (some l)) = 0 := by
    rw [row_sum x hx tx, row_sum y hy ty, map_smul, map_smulₛₗ, LinearMap.smul_apply, hF,
      smul_zero, smul_zero]
  have hr := congrArg Complex.re hz
  simp only [map_sum, LinearMap.sum_apply, Complex.re_sum, Complex.zero_re] at hr
  apply (ne_of_gt _) hr
  rw [Finset.sum_comm]
  apply Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun l _ => hn i l)
  exact ⟨j,Finset.mem_univ _,Finset.sum_pos' (fun l _ => hn j l) ⟨k,Finset.mem_univ _,hp j k he⟩⟩

/-- The component tempered input gives ECR1 and injective labels at a tempered
key in range. -/
private theorem atKey (L : LocalSystem.{u,v,w,i,g,r,o,a} W) {G : Index (Quadratic W)}
    (ht : L.ComponentTemperedInput G) (x : Key K) (hx : x.G.degree ≤ G.degree)
    (tx : x.G.Tempered x.ψ) : (L.transfer K).ECR1 x ∧
      Function.Injective ((L.table K).packet x).label := by
  obtain ⟨H,rfl,φ⟩ := x
  obtain ⟨h,s⟩ := ht H hx φ tx
  exact ⟨h.2.1, fun _ _ e => s.2.1.1 (Subtype.ext e)⟩

set_option maxHeartbeats 1200000 in
/-- The conclusions of `StarSpectralStatement` under the component tempered
input: table codes are injective, and a tempered packet sharing a code with a
table occurrence has good parity. -/
private theorem spectral :
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)) (K : Option (Quadratic W)),
    L.ComponentTemperedInput G → StarSpectral.InRange (L.transfer K) G.degree →
    let B := (StarBounded.cut G.degree L).table K
    Function.Injective (TableOcc.code (B := B)) ∧
    ∀ (x : TableOcc B) (y : Key K) (j : (B.packet y).Occ), y.G.Tempered y.ψ →
      x.code = ⟨(B.P y).group, (B.packet y).label j⟩ → (B.P y).bad = 0 := by
  intro W _ _ L G K ht hs
  let B := (StarBounded.cut G.degree L).table K
  have eq (x : TableOcc B) (y : Key K) (j : (B.packet y).Occ) (ty : y.G.Tempered y.ψ)
      (he : x.code = ⟨(B.P y).group, (B.packet y).label j⟩) : x.key = y := by
    have hg : x.key.G = y.G := (B.group_eq x.key).symm.trans
      ((congrArg B.index (congrArg Sigma.fst he)).trans (B.group_eq y))
    by_contra h
    exact disjoint (hs x.key y hg x.occ.property x.tempered ty x.good h)
      (atKey L ht x.key x.occ.property x.tempered).1 (atKey L ht y j.property ty).1
      ((L.presents _ _).2.mp x.tempered) ((L.presents _ _).2.mp ty) x.occ.val j.val he
  constructor
  · rintro ⟨x,tx,gx,i⟩ ⟨y,ty,gy,j⟩ e
    have h : x = y := eq ⟨x,tx,gx,i⟩ y j ty e
    subst y
    have hij : i = j := Subtype.ext ((atKey L ht x i.property tx).2 (eq_of_heq (Sigma.mk.inj e).2))
    subst j
    rfl
  · intro x y j ty e
    rw [← eq x y j ty e]
    exact x.good

end

section
open Langlands.Endoscopy.Classification PacketCoordinates StarBounded
open scoped Classical
universe u g r i o w t v k a l s

set_option maxHeartbeats 3000000 in
/-- Labels chosen before the table, and the matched row of every table on them. -/
private theorem makeRow : Row.{u,g,r,i,o,w,t,v,k,a,l,s} := by
  intro lem V _ _ L G ht bij spec Λ S A U H W _ names R F c surj
  have hgood := (spectral L G G.extension ht spec).2
  have paired : StarTablePairings R G := by
    intro J hj ψ temp
    obtain ⟨hi,hs⟩ := bij J hj ψ temp
    refine ⟨fun _ _ h => Subtype.ext (hi h),fun χ => ?_⟩
    obtain ⟨j,hj'⟩ := hs χ
    exact ⟨⟨j,hj⟩,hj'⟩
  let U' := family U
  have assigned : U'.Assigned := (lem.family U).1.mpr H.assigned
  obtain ⟨⟨X,_⟩,inj⟩ := lem.bases (labels H.labels)
  obtain ⟨M,Z,cat,temp,marked,ordinary,swaps⟩ := lem.swap lem.comparisons R G paired U'
    assigned X (coordinates G.degree H.coordinates) F H.closed H.component (inj H.full W names) c surj
  let Y : StarRowLabels (L := R) (G := G) (A := F) c :=
    ⟨M,Z,cat,fun x => (temp x).1,fun x => (temp x).2,marked,ordinary⟩
  refine ⟨Y,?_⟩
  intro T hM prev
  obtain ⟨co,D,hI,hA,hJ,hG,hπ,hb⟩ := swaps T hM
  let perm : Equiv.Perm (TableIrr (R.table G.extension)) :=
    (Equiv.sigmaCongrRight fun J => Equiv.ofBijective (U'.J.dual J)
      ⟨U'.J.injective J,H.onto J⟩).symm
  have act : JacquetHead.Action D.dual perm := by
    rw [hJ]
    exact fun _ _ => rfl
  exact ⟨⟨T,hM,prev,hgood,co,D,hI,hA,hJ,perm,act,hG,hπ,hb⟩,rfl⟩

end

section
open Langlands.Endoscopy.Classification Packet ECR Packet.BlockProjection
open scoped Classical
universe t v k i g r o a w u z

/-- Groups of keys in the same family have the same kind. -/
private theorem kind_of_family {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} (B : PacketTable.{t,v,k,i,g,r,o} K)
    {x y : Key K} (h : x.G.SameFamily y.G) : B.C.kind (B.P x).group = B.C.kind (B.P y).group := by
  rw [B.kind,B.kind,B.group_eq,B.group_eq]
  generalize x.G = X, y.G = Y at h ⊢
  cases X <;> cases Y <;> simp_all [Index.SameFamily,Index.kind]

set_option maxHeartbeats 2000000 in
/-- The bounded table on the given labels, with actual operators and the
previous derivative at a vanishing odd power. -/
private theorem makeTable : Table.{t,v,k,i,g,r,o,a,w,u,z} := by
  intro lem criterion V _ _ L G K temp pair spec B E _ _ W _ F base basis M D cat labels A
  have code := (spectral L G K temp spec).1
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

end

section
open Langlands.Endoscopy.Classification Parameter PacketCoordinates
open Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open scoped Classical
universe u g r i o w t v k a l s q f₁ q₁ j₂ z₁ s₂ s₃ h j p z z₂

set_option maxHeartbeats 8000000 in
/-- The packet induction steps on the bounded system, from the table of
`makeTable` and the row of `makeRow` on that same table. -/
private theorem makeSteps :
    Steps.{u,g,r,i,o,w,t,v,k,a,l,s,q,f₁,q₁,j₂,z₁,s₂,s₃,h,j,p,z,z₂} := by
  intro lem power initial mvw moves packing bounded V _ _ L G ht pair spec Λ S A U rows W _ names R F models
  let scope : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (R.ops G.extension) S :=
    starScope R G (F.domain (R.ops G.extension))
  let Case := StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (R.ops G.extension) S W scope
  let X := StarPacketCase.X (R := R.ops G.extension) (S := S) (W := W) (ok := scope)
  have complete (c : Case) :
      ∃ R : StarCaseRealization c.X c.T, Function.Surjective R.basis := by
    have equiv : Nonempty (W ≃ (c.X.D.factors.place c.T.base).Label) := by
      rw [c.inRange.2.1.1]
      exact names
    obtain ⟨a⟩ := equiv
    let F := insert c.X.block (Finset.univ.image c.blocks.label)
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun j : F => a j)
      (fun j : F => c.blocks.basis j) (a.injective.comp Subtype.val_injective)
      (c.blocks.basis.injective.comp Subtype.val_injective)
    let b := a.trans σ
    have gl : b c.X.block = c.blocks.basis c.X.block := hσ ⟨_, by simp [F]⟩
    have kept (j) : b (c.blocks.label j) = c.blocks.basis (c.blocks.label j) :=
      hσ ⟨_,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
    exact ⟨{ c.blocks with
      basis := b.toEmbedding
      gl := c.blocks.gl.trans (congrArg (fun v => ({v} : Multiset _)) gl.symm)
      weil := fun j => (kept j).trans (c.blocks.weil j) },b.surjective⟩
  have step (c : Case) : ∃ P : c.X.Parabolics,
      (c.X.Almost P → c.X.D.Equation) ∧
      (¬ c.X.Almost P → StarCaseData.Derivatives.{u,g,max g r,i,o,w,max o t} c.X P) ∧
      (¬ c.X.Almost P → ∀ C : StarChain c.X.φ₀ c.X.p₀, C.CaseA → c.X.Smaller X) ∧
      (¬ c.X.Almost P → ∀ C : StarChain c.X.φ₀ c.X.p₀, C.CaseB → c.X.Smaller X) ∧
      (¬ c.X.Almost P → ∀ C : StarChain c.X.φ₀ c.X.p₀, C.CaseC → StarPacketMixed (R.ops G.extension) c.X) := by
    obtain ⟨B,onto⟩ := complete c
    let d : Case := { c with blocks := B }
    obtain ⟨Z,matchRow⟩ := makeRow lem.rows L G ht pair spec A U rows names d onto
    let _ := (fieldData d.X.D.factors.F d.X.D.factors.E).topology
    obtain ⟨J,⟨geometry⟩,branch⟩ := models d onto Z
    obtain ⟨T₀,labels,actual,prev⟩ := makeTable power lem.rules.criterion L G G.extension ht pair spec
      (F := d.X.D.factors) (base := d.T.base) d.blocks.basis Z.M J Z.catalog
      (fun x tx => ⟨(Z.coordinates x).some,Z.tempered x tx _⟩) geometry
    obtain ⟨H,rfl⟩ := matchRow T₀ labels prev
    obtain ⟨P,init,first,recurs,mixed⟩ := branch H actual
    let M := lem.models
    let T := H.T
    let D := H.D
    refine ⟨P,?_,?_,?_,?_,mixed⟩
    · intro ha
      obtain ⟨R₀⟩ := init ha
      let N := R₀.N
      let I := R₀.I
      have compare := (initial mvw moves packing M.projection bounded d P T D Z.Z H.perm N I
        R₀.Y R₀.parabolics R₀.moves R₀.bounded H.nobad R₀.line R₀.zero R₀.gaps).2
      obtain ⟨I₀,⟨O⟩,same⟩ := lem.initialBranch d P T D Z.Z H.perm N I (R.presents _)
        H.previous Z.catalog H.action (by
          intro x temp coord
          unfold InitialTemperedLabels
          dsimp only [T]
          rw [H.labels]
          exact Z.tempered x temp coord) (by
          intro good
          obtain ⟨ambient,_⟩ := H.ambient good
          exact ⟨ambient⟩) (fun _ => compare) ha
      exact lem.initial lem.shape lem.direct lem.spectrum d P T D (R.presents _ _) H.previous I₀ O same ha
    · intro hn
      obtain ⟨J⟩ := first hn
      refine ⟨T.system,D.occ,lem.rules.criterion T.spectrum
        (fun σ b n _ _ => TableOcc.gen_sq T.L σ b n) T.top,?_,D.values d.lengthParity⟩
      exact ⟨FirstWitnessRealization.ofSpectrum T.spectrum D.occ J.F J.rep D.param J.attached J.twist
        J.aubert J.casselman J.parity J.support (fun ρ n hd hm _ => T.top _ ρ n hd hm) J.detects⟩
    · intro hn C hc
      apply lem.packetA lem.rules.criterion lem.rules.ascend lem.stepA lem.initialZeta lem.raw
        lem.zeta lem.expansion lem.tensor lem.spectrum lem.block lem.segment d C hc T D
      refine JacquetModelA.even.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,max g r,s₂}
        (V := V) (K := G.extension) (B := R.table G.extension)
        (J := R.transfer G.extension) (R := R.ops G.extension) (S := S) (W := W) (ok := scope)
        M.select M.trace M.good M.marks M.word M.insert lem.direct M.ordinary
        M.matchWeil M.sum lem.shape M.projection lem.rules.criterion M.ambient d P T D ?_ hn C hc
      intro h C' ha τ hit param
      rcases recurs.even h C' ha τ hit param with ⟨⟨J⟩,⟨O⟩,off⟩ | boundary
      · exact Or.inl ⟨JacquetInduction.modelA.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,max g r,s₂}
          lem.inductionRules lem.cancel lem.lambda M.matchWeil lem.direct M.ordinary O J ha hit off⟩
      · exact Or.inr boundary
    · intro hn C hc
      apply lem.packetB lem.rules.criterion lem.rules.odd lem.stepB lem.sum d C hc T D H.previous
      refine JacquetModelB.odd.{u,g,max g r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,max g r,s₂,s₃}
        (V := V) (K := G.extension) (B := R.table G.extension)
        (J := R.transfer G.extension) (R := R.ops G.extension) (S := S) (W := W) (ok := scope)
        M.select M.trace M.good M.marks M.word M.insert M.matchWeil lem.direct
        M.ordinary lem.shape d P T D H.previous ?_ hn C hc
      intro h C' hb τ hit param
      obtain ⟨⟨J⟩,off⟩ := recurs.odd h C' hb τ hit param
      exact ⟨JacquetInduction.modelB.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃}
        lem.inductionRules d.blocks.weilFamily J hb H.previous hit off⟩
  choose P init first even odd mixed using step
  exact ⟨⟨P,init,first,even,odd,mixed⟩⟩

end

end StarComponentPower
open StarComponentPower
universe u g r i o w t v k a l s q f₁ q₁ j₂ z₁ s₂ s₃ h j p z z₂

/-- Row matching, the actual Jacquet table and the packet induction steps under
the component tempered input. -/
theorem starComponentPower :
    StarComponentPowerStatement.{u,g,r,i,o,w,t,v,k,a,l,s,q,f₁,q₁,j₂,z₁,s₂,s₃,h,j,p,z,z₂} :=
  ⟨makeRow,makeTable,makeSteps⟩

end Langlands.Endoscopy.CoTempered
