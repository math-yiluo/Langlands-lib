import Langlands.Endoscopy.Classification.LocalAubertEndpoint

/-! # The connected value on a selected tempered factor -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.AubertFamily
open Packet HarmonicAnalysis
open private principal_cast from Langlands.Endoscopy.Classification.LocalAubertSelected
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
universe u v w i g r o a t l b d e
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {n : ℕ}
    (U : B.AubertFamily.{u,v,w,i,g,r,o,l} n)
    (D : B.Transfers.{u,v,w,i,g,r,o,a}) {x : Key K}

/-- The connected test comparison needs just the zero split. Its
negative factor has degree zero. -/
structure ConnectedOverlap (x : Key K) (h : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ) : Prop where
  chart : ∃ C : Transfers.ReferenceChart.{u,v,w,i,g,r,o,a,b,d,e} D x 0, C.ProductTests
  principal : U.NormalizedPrincipal D (D.choice x 0).pos.key
  comparison :
    let q := D.choice x 0
    ∃ (p : q.pos.key.G.degree ≤ n ∧ q.pos.key.G.CoTempered q.pos.key.ψ)
      (m : q.neg.key.G.degree ≤ n ∧ q.neg.key.G.CoTempered q.neg.key.ψ),
      ∀ f, B.S.Support (B.P x) 0 f → ∀ z, (D.E x 0).Matches f z →
        (U.source x h c).sum U.J 0 f = U.sideSum q.pos p z.1 * U.sideSum q.neg m z.2

private def reading (Q : B.S.PacketAt.{u,v,w,i,g,max g (r+1),o} (B.P x)) :
    SchwartzBruhat (B.group x).X →ₗ[ℂ] ℂ :=
  (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ •
    ∑ j, Q.pairing j ((B.P x).family.centralRelations.mkQ (0 + (B.P x).sArthur)) •
      (B.group x).theta (Q.label j)

private theorem reading_apply (Q : B.S.PacketAt.{u,v,w,i,g,max g (r+1),o} (B.P x))
    (f : SchwartzBruhat (B.group x).X) :
    reading (B := B) (x := x) Q f = B.S.distribution (B.P x) Q 0 f := by
  simp [reading,ECR.Spectrum.distribution,LinearMap.sum_apply,PacketTable.S,Points.spectrum]

theorem connected_of_characters (hp : ∀ y, B.Presents y)
    (ht : ∀ y : Key K, y.G.degree ≤ x.G.degree → y.G.Tempered y.ψ → D.ECR1 y ∧ D.ECR2 y)
    (h : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ) (temp : x.G.Tempered x.ψ)
    (star : (U.source x h c).Star U.J) (virt : (U.source x h c).Virtual U.J)
    (data : U.ConnectedOverlap.{u,v,w,i,g,r,o,a,l,b,d,e} D x h c)
    (neg : U.NormalizedPrincipal D (D.choice x 0).neg.key)
    (z : B.S.ConnectedTest (B.P x).group) :
    B.S.connectedValue (B.P x) (B.packet x) z =
      U.R.beta (B.P x).blocks * (U.source x h c).sum U.J 0 z.val := by
  let X := U.source x h c
  let q := D.choice x 0
  obtain ⟨⟨C,prod⟩,pos,p,m,ord⟩ := data
  have supp : B.S.Support (B.P x) 0 z.val :=
    fun _ => ⟨fun _ => z.property,fun a => (a (B.P x).family.plus.zero_mem).elim⟩
  have gen := C.generates (C.generated_of_productTests prod) supp
  have split := Generic.split_blocks (P := B.P x) 0
  have tp := q.pos.tempered_of_le (by rw [← split]; exact le_self_add) hp temp
  have tn := q.neg.tempered_of_le (by rw [← split]; exact le_add_self) hp temp
  have betaP : U.R.beta (B.P q.pos.key).blocks = U.R.beta ((B.P x).plus 0) := by
    rw [q.pos.eq]
    exact X.beta_factor U.J star virt _
  have betaN : U.R.beta (B.P q.neg.key).blocks = U.R.beta ((B.P x).minus 0) := by
    rw [q.neg.eq]
    exact X.beta_factor U.J star virt _
  refine Eq.trans ?_ ((X.data U.J star virt).connectedValue z)
  unfold ECR.Spectrum.connectedValue
  rw [← reading_apply, ← reading_apply]
  apply LinearMap.eqOn_span _ gen
  rintro f ⟨support,t,matchT,matchP,matchN⟩
  rw [reading_apply, reading_apply, ← (ht x le_rfl temp).2 0 f support t matchT]
  have deg : q.pos.key.G.degree + q.neg.key.G.degree = x.G.degree :=
    ((localFactors B).2.2 D x 0).1
  have vp := principal_cast U D p pos (ht _ (Nat.le.intro deg) tp).1 q.pos.eq t.1 matchP
  have vn := principal_cast U D m neg (ht _ ((Nat.le_add_left _ _).trans deg.le) tn).1
    q.neg.eq t.2 matchN
  rw [betaP] at vp
  rw [betaN] at vn
  refine (congrArg₂ (· * ·) vp vn).trans ?_
  refine Eq.trans ?_ ((X.data U.J star virt).distribution 0 f support).symm
  rw [mul_mul_mul_comm]
  exact congrArg₂ (· * ·) (X.correction_mul U.J star virt 0).symm (ord f support t matchT).symm

theorem connected_of_overlap (hp : ∀ y, B.Presents y) (ht : D.TemperedThrough n)
    (h : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ) (temp : x.G.Tempered x.ψ)
    (star : (U.source x h c).Star U.J) (virt : (U.source x h c).Virtual U.J)
    (data : U.ConnectedOverlap.{u,v,w,i,g,r,o,a,l,b,d,e} D x h c)
    (neg : U.NormalizedPrincipal D (D.choice x 0).neg.key)
    (z : B.S.ConnectedTest (B.P x).group) :
    B.S.connectedValue (B.P x) (B.packet x) z =
      U.R.beta (B.P x).blocks * (U.source x h c).sum U.J 0 z.val :=
  U.connected_of_characters D hp (fun y le t =>
    ⟨(ht y (le.trans h) t).1,(ht y (le.trans h) t).2.1⟩) h c temp star virt data neg z

private theorem cast_value {y : Key K} (hy : y.G.degree ≤ n ∧ y.G.CoTempered y.ψ)
    {Q : ECR.Parameter.{u,v,w,i} B.C} (eq : B.P y = Q)
    (val : ∀ z, B.S.connectedValue (B.P y) (B.packet y) z =
      U.R.beta (B.P y).blocks * (U.source y hy.1 hy.2).sum U.J 0 z.val)
    (z : B.S.ConnectedTest Q.group) :
    B.S.connectedValue Q (eq ▸ B.packet y) z =
      U.R.beta (B.P y).blocks * (U.source y hy.1 hy.2).sum U.J 0
        ((show Q.group = (B.P y).group from congrArg ECR.Parameter.group eq.symm) ▸ z.val) := by
  subst eq
  exact val z

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {B' : PacketTable.{u,v,w,i,g,max g (t+1) r,o} K}
    (R : B'.GeometricOperators.{u,v,w,i,g,r,o,t} F)
    (V : B'.AubertFamily.{u,v,w,i,g,max g (t+1) r,o,l} n)
    (T : B'.Transfers.{u,v,w,i,g,max g (t+1) r,o,a})

/-- A side needs no determinant action, occurrence recovery or
nonzero-component comparison of its own. -/
theorem side_of_characters (he : V.J = B'.duality R.operators.models)
    (ranks : ∀ y : Key K, y.G.degree = 0 → R.ZeroRank y)
    (hp : ∀ y, B'.Presents y)
    (out : V.AssignedOutside) (hs : V.Star)
    (h : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ) {M : Multiset B'.C.Block}
    (q : B'.Side x M) (hq : q.key.G.degree ≤ n ∧ q.key.G.CoTempered q.key.ψ)
    (ht : 0 < q.key.G.degree → q.key.G.Tempered q.key.ψ →
      ∀ y : Key K, y.G.degree ≤ q.key.G.degree → y.G.Tempered y.ψ → T.ECR1 y ∧ T.ECR2 y)
    (data : 0 < q.key.G.degree → q.key.G.Tempered q.key.ψ →
      V.ConnectedOverlap.{u,v,w,i,g,max g (t+1) r,o,a,l,b,d,e} T q.key hq.1 hq.2) :
    V.SideIdentity q hq := by
  have hv := R.virtual V he
  rcases Nat.eq_zero_or_pos q.key.G.degree with zero | pos
  · have ass := (V.zero_assignment R he zero (ranks _ zero) hq.1 hq.2).2.1
    exact V.sideIdentity q hq h c (hs _ _ _) (hv _ _ _) ass (hs _ _ _) (hv _ _ _)
  by_cases temp : q.key.G.Tempered q.key.ψ
  · have z := (B'.side_zero R.endpoint (T.choice q.key 0).neg
      (by simp [ECR.Parameter.minus])).1
    have neg := V.zero_principal_of_character R he z (ranks _ z) T
      (fun _ t => (ht pos temp _ (z.le.trans (Nat.zero_le _)) t).1)
    have val := V.connected_of_characters T hp (ht pos temp) hq.1 hq.2 temp (hs _ _ _) (hv _ _ _)
      (data pos temp) neg
    have beta : V.R.beta (B'.P q.key).blocks = V.R.beta M := by
      rw [q.eq]
      exact (V.source x h c).beta_factor V.J (hs _ _ _) (hv _ _ _) _
    intro z
    rw [← beta]
    exact V.cast_value hq q.eq val z
  · exact V.sideIdentity q hq h c (hs _ _ _) (hv _ _ _) (out _ _ _ temp) (hs _ _ _) (hv _ _ _)

theorem side_of_connected (he : V.J = B'.duality R.operators.models)
    (ranks : ∀ y : Key K, y.G.degree = 0 → R.ZeroRank y)
    (hp : ∀ y, B'.Presents y) (ht : T.TemperedThrough n)
    (out : V.AssignedOutside) (hs : V.Star)
    (h : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ) {M : Multiset B'.C.Block}
    (q : B'.Side x M) (hq : q.key.G.degree ≤ n ∧ q.key.G.CoTempered q.key.ψ)
    (data : 0 < q.key.G.degree → q.key.G.Tempered q.key.ψ →
      V.ConnectedOverlap.{u,v,w,i,g,max g (t+1) r,o,a,l,b,d,e} T q.key hq.1 hq.2) :
    V.SideIdentity q hq :=
  V.side_of_characters R T he ranks hp out hs h c q hq
    (fun _ _ y le t => ⟨(ht y (le.trans hq.1) t).1,(ht y (le.trans hq.1) t).2.1⟩) data

/-- Recover the ambient packet from the two connected identities. The
determinant action is needed only at the ambient tempered overlap. -/
theorem at_connected (he : V.J = B'.duality R.operators.models)
    (ranks : ∀ y : Key K, y.G.degree = 0 → R.ZeroRank y)
    (hp : ∀ y, B'.Presents y) (ht : T.TemperedThrough n)
    (out : V.AssignedOutside) (hs : V.Star)
    (h : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ)
    {W₀ : Twisted T x} (pr : V.Principal T x h c W₀) (norm : V.Normalized T x W₀)
    {cl : Closed (n := n) T x} (ord : V.Endoscopic T x h c cl)
    (refs : ∀ s, ∃ C : Transfers.ReferenceChart.{u,v,w,i,g,max g (t+1) r,o,a,b,d,e} T x s,
      C.ProductTests)
    (act : 0 < x.G.degree → x.G.Tempered x.ψ → B'.C.kind (B'.P x).group = .evenO →
      ∃ t : B'.S.DetTwist (B'.P x).group, Nonempty (B'.Action x t))
    (sides : ∀ s,
      let q := T.choice x s
      (0 < q.pos.key.G.degree → q.pos.key.G.Tempered q.pos.key.ψ →
        V.ConnectedOverlap.{u,v,w,i,g,max g (t+1) r,o,a,l,b,d,e} T q.pos.key
          (cl s).1.1 (cl s).1.2) ∧
      (0 < q.neg.key.G.degree → q.neg.key.G.Tempered q.neg.key.ψ →
        V.ConnectedOverlap.{u,v,w,i,g,max g (t+1) r,o,a,l,b,d,e} T q.neg.key
          (cl s).2.1 (cl s).2.2)) :
    (V.source x h c).Prescribed V.J ∧ (B'.Paired x ∧ T.ECR1 x ∧ T.ECR2 x) ∧
      (B'.packet x).MultiplicityFree := by
  let X := V.source x h c
  have hv := R.virtual V he
  have free := (ht X.swap.original h X.swap.tempered).2.2
  have both (s) : V.SideIdentity (T.choice x s).pos (cl s).1 ∧
      V.SideIdentity (T.choice x s).neg (cl s).2 :=
    ⟨V.side_of_connected R T he ranks hp ht out hs h c _ _ (sides s).1,
      V.side_of_connected R T he ranks hp ht out hs h c _ _ (sides s).2⟩
  have ass : X.Assigned V.J := by
    rcases Nat.eq_zero_or_pos x.G.degree with zero | pos
    · exact (V.zero_assignment R he zero (ranks _ zero) h c).2.1
    by_cases temp : x.G.Tempered x.ψ
    · have span : B'.S.SpansSupport (B'.P x) (T.OverlapTest x) := by
        apply Transfers.spansSupport_of_image.{u,v,w,i,g,max g (t+1) r,o,a,b,d,e}
        intro s
        obtain ⟨C,p⟩ := refs s
        exact ⟨C,C.generated_of_productTests p⟩
      refine B'.S.matches_of_reference (X.packet V.J) (B'.packet x) (X.packet_free V.J free)
        (ht x h temp).2.2 (localIndependence.2 B' x)
        (fun e => ⟨B'.splitComponentTests x,act pos temp e⟩) span ?_
      rintro s f ⟨supp,z,m,_,_⟩
      refine ((X.data V.J (hs _ _ _) (hv _ _ _)).distribution s f supp).trans ?_
      symm
      rw [← (ht x h temp).2.1 s f supp z m]
      refine (congrArg₂ (· * ·) ((both s).1 z.1) ((both s).2 z.2)).trans ?_
      rw [mul_mul_mul_comm]
      exact congrArg₂ (· * ·) (X.correction_mul V.J (hs _ _ _) (hv _ _ _) s).symm
        (ord s f supp z m).symm
    · exact out x h c temp
  exact ⟨X.prescribed_of_assignment V.J ass (hs _ _ _) (hv _ _ _),
    V.character_at T h c (hp x) ass (hs _ _ _) (hv _ _ _) pr norm ord both,
    X.free_of_assignment V.J ass free⟩

end Langlands.Endoscopy.Classification.PacketTable.AubertFamily
