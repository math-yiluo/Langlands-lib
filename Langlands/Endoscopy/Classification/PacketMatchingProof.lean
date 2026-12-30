import Langlands.Endoscopy.Classification.OrderedTorusRows
import Langlands.Endoscopy.Classification.LocalIndexProof
import Langlands.Endoscopy.Transfer.MatchingProof

/-! # Orbital specialization on a fixed packet assignment -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.Classification.PacketTable.Orbital
open Langlands.GroupScheme HarmonicAnalysis SimultaneousTransfer Packet PrincipalCuts
open scoped PointInstances

universe u v w i g r o a b
variable {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

namespace Datum
variable (m : Datum F)

theorem coefficient_eq :
    Transfer.coefficient m.N m.E m.terms.prime m.scalar = Transfer.rawFactor m.A := by
  funext δ p
  unfold Transfer.coefficient Transfer.rawFactor
  apply congrArg (fun z : ℂ => z * Transfer.deltaIV m.X.α m.E δ p)
  by_cases h : p.val ∈ m.N.locus m.E δ
  · simp only [NormData.extend, dite_eq_left h]
    exact (m.normalized ⟨(δ,p.val),h⟩).symm
  · simp only [NormData.extend, dite_eq_right h, mul_zero]

theorem raw_iff (f : m.SourceTest) (h : m.TargetTest) :
    m.Whittaker f h ↔ Transfer.Matches m.A f (Rational.test m.ordinary h) := by
  unfold Whittaker Transfer.MatchesPrime Transfer.Matches
  rw [m.coefficient_eq]

theorem equations_iff [CharZero F] (f : m.SourceTest) (h : m.TargetTest) :
    m.Equations f h ↔ m.Whittaker f h := by
  rw [m.raw_iff]
  exact ((Transfer.matching m.X.G m.H m.H m.X.α (Iso.refl m.H) (Iso.refl m.H)
    m.N m.X.D m.E m.S m.A m.measures).2.2 m.X.d m.conv m.reps).2.1 f
      (Rational.test m.ordinary h) |>.symm

end Datum

namespace Ordered
variable {L P M : LocalGroup.{g}} (C : Ordered F L P M)

theorem source_apply (f : SchwartzBruhat L.X) (z : rationalPoints C.m.X.G) :
    C.source f z = f ((C.point z).val * C.rep) := rfl

theorem target_apply (p : SchwartzBruhat P.X) (n : SchwartzBruhat M.X) (z : rationalPoints C.m.H) :
    C.target p n z = p (C.product z).1.val * n (C.product z).2.val := rfl

theorem matches_tensor [CharZero F] (f : SchwartzBruhat L.X) (p : SchwartzBruhat P.X)
    (n : SchwartzBruhat M.X) :
    C.Matches f (fun z => p z.1 * n z.2) ↔ C.m.Whittaker (C.source f) (C.target p n) := by
  rw [← C.m.equations_iff]
  constructor
  · rintro ⟨h,hval,hrows⟩
    have eq : h = C.target p n := Subtype.ext (funext hval)
    exact eq ▸ hrows
  · exact fun h => ⟨_,C.target_apply p n,h⟩

end Ordered

theorem Principal.matches_iff [CharZero F] {L P : LocalGroup.{g}} {θ : MulAut L.X}
    (C : Principal F L P θ) (f : SchwartzBruhat L.X) (h : SchwartzBruhat P.X) :
    C.Matches f h ↔ C.m.Whittaker (C.source f) (C.target h) :=
  (Rational.matches_rows C.m.A C.m.trivial C.m.X.d C.m.ordinary C.m.conv C.m.reps
    (C.source f) (C.target h)).trans (C.m.equations_iff _ _)

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} {c : B.Choice D.transfer x s}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem ZeroAction.endpoint (A : ZeroAction F B) : B.TrivialEndpoint := by
  intro H h
  obtain ⟨e⟩ := A H h
  exact ⟨fun z w => e.injective (LinearEquiv.ext fun _ => Subsingleton.elim _ _)⟩

theorem connectedConversion (B : PacketTable.{u,v,w,i,g,r,o} K) : ConnectedConversion B := by
  intro H
  let L := B.Y.group H
  constructor
  · intro f g h
    refine Subtype.ext (Subtype.ext (funext fun z => ?_))
    by_cases hz : z ∈ L.identity
    · exact congrArg (fun k : SchwartzBruhat (connected L).X => k ⟨z,hz⟩) h
    · exact (f.property z hz).trans (g.property z hz).symm
  · intro f
    refine ⟨⟨SchwartzBruhat.extendZero L.identity.isOpen f,
      fun _ hz => SchwartzBruhat.extendZero_apply_of_not_mem L.identity.isOpen f hz⟩, ?_⟩
    exact Subtype.ext (funext fun z =>
      SchwartzBruhat.extendZero_apply_subtype L.identity.isOpen f z)

namespace Charts
variable (C : Charts F D c)

/-- The indicated coset is exactly the support allowed by the representative. -/
theorem support_iff (ep : B.TrivialEndpoint) (f : B.S.Test (B.P x).group) :
    B.S.Support (B.P x) s f ↔
      ∀ z, z * C.ord.rep⁻¹ ∉ (B.group x).identity → f.val z = 0 := by
  let H := (B.group x).identity.toSubgroup
  let G := (B.P x).group
  by_cases he : B.C.kind G = .evenO
  · by_cases hp : s ∈ (B.P x).family.plus
    · have hr : C.ord.rep ∈ H := (C.component he).mpr hp
      have hm (z : (B.group x).X) : z * C.ord.rep⁻¹ ∈ H ↔ z ∈ H :=
        H.mul_mem_cancel_right (H.inv_mem hr)
      exact ⟨fun h z hz => (h he).1 hp z (mt (hm z).mpr hz),
        fun h _ => ⟨fun _ z hz => h z (mt (hm z).mp hz),fun h' => (h' hp).elim⟩⟩
    · have hr : C.ord.rep ∉ H := mt (C.component he).mp hp
      have hn : B.index G ≠ Index.splitEven 0 := by
        intro heq
        have : Subsingleton (B.group x).X := ep G heq
        apply hr
        rw [Subsingleton.elim C.ord.rep 1]
        exact H.one_mem
      have hidx : H.index = 2 := by
        have eq := (localIndex.{u,v,w,i,g,r,o,a} ep).1 G
        rw [he, correction, ite_eq_right hn, one_mul] at eq
        exact Nat.cast_injective (R := ℂ) (show (H.index : ℂ) = ((2 : ℕ) : ℂ) from eq.symm)
      have hm (z : (B.group x).X) : z * C.ord.rep⁻¹ ∉ H ↔ z ∈ H := by
        rw [Subgroup.mul_mem_iff_of_index_two hidx, H.inv_mem_iff]
        simp only [hr, iff_false, not_not]
      exact ⟨fun h z hz => (h he).2 hp z ((hm z).mp hz),
        fun h _ => ⟨fun h' => (hp h').elim, fun _ z hz => h z ((hm z).mpr hz)⟩⟩
  · exact ⟨fun _ z hz => (hz (B.Y.connected G he _)).elim,fun _ h => (he h).elim⟩

/-- Restrict and translate, with inverse translation of the zero extension. -/
theorem source_bijective (ep : B.TrivialEndpoint) :
    Function.Bijective (fun f : {f : B.S.Test (B.P x).group // B.S.Support (B.P x) s f} =>
      C.ord.source f.val) := by
  let L := B.group x
  let r := C.ord.rep
  constructor
  · intro f g h
    refine Subtype.ext (Subtype.ext (funext fun z => ?_))
    by_cases hz : z * r⁻¹ ∈ L.identity
    · obtain ⟨y,hy⟩ := C.ord.point.surjective ⟨z * r⁻¹,hz⟩
      have eq : (C.ord.point y).val * C.ord.rep = z := by
        rw [hy]
        exact inv_mul_cancel_right z r
      have hfg := congrArg (fun k : C.ord.m.SourceTest => k y) h
      change C.ord.source f.val y = C.ord.source g.val y at hfg
      rw [Ordered.source_apply, Ordered.source_apply, eq] at hfg
      exact hfg
    · exact ((C.support_iff ep _).mp f.property z hz).trans
        ((C.support_iff ep _).mp g.property z hz).symm
  · intro k
    let h := Hecke.TestFunction.pullback C.ord.point.symm.toHomeomorph k
    let f := Hecke.TestFunction.rightTranslate r⁻¹ (SchwartzBruhat.extendZero L.identity.isOpen h)
    have hf : B.S.Support (B.P x) s f :=
      (C.support_iff ep f).mpr fun _ hz =>
        SchwartzBruhat.extendZero_apply_of_not_mem L.identity.isOpen h hz
    refine ⟨⟨f,hf⟩,Subtype.ext (funext fun z => ?_)⟩
    change SchwartzBruhat.extendZero L.identity.isOpen h ((C.ord.point z).val * r * r⁻¹) = k z
    rw [mul_inv_cancel_right]
    refine (SchwartzBruhat.extendZero_apply_subtype L.identity.isOpen h (C.ord.point z)).trans ?_
    exact congrArg k (C.ord.point.symm_apply_apply z)

variable [CharZero F]

theorem select_eq (D : B.Transfers.{u,v,w,i,g,r,o,a}) (q : B.Choice D.transfer x s) :
    (select D q).E x s = B.endoscopic q := by
  change B.endoscopic (T := D.transfer)
    (Function.update D.choice x (Function.update (D.choice x) s q) x s) = _
  rw [Function.update_self, Function.update_self]

theorem datum_eq : C.table.E x s = C.datum :=
  select_eq C.atlas.table (C.atlas.lift c)

theorem gl_iff (f : SchwartzBruhat (D.gl x).glGroup.X) (h : B.S.ConnectedTest (B.P x).group) :
    (C.table.L x).matching (C.table.L x).principal f h ↔ C.glMatch f h := by
  change C.atlas.glRelation ⟨x,(D.gl x).principal⟩ f h ↔ _
  unfold Atlas.glRelation
  rw [C.principalAt]
  exact C.gl.matches_iff f h.val

theorem ord_iff (f : B.S.Test (B.P x).group) (h : (B.endoscopic c).Tests) :
    C.datum.Matches f h ↔ C.ordMatch f h := by
  change C.atlas.ordRelation
    ⟨(B.P x).group,c.pos.factor.param.group,c.neg.factor.param.group,c.xi⟩
    f (B.S.tensor h.1 h.2) ↔ _
  unfold Atlas.ordRelation
  rw [C.orderedAt]
  exact C.ord.matches_tensor f h.1.val h.2.val

theorem usesMatchingData :
    C.atlas.table.UsesMatchingData x C.gl.m.principalData C.gl.sourceChart C.gl.targetChart := by
  intro f h
  exact (C.gl_iff f h).trans (C.gl.m.equations_iff _ _).symm

theorem embedding (f : B.S.Test (B.P x).group) (h : (B.endoscopic c).Tests) :
    C.datum.Matches f h ↔ Transfer.Matches C.ord.m.A (C.ord.source f)
      (Rational.test C.ord.m.ordinary (C.ord.target h.1.val h.2.val)) :=
  (C.ord_iff f h).trans (C.ord.m.raw_iff _ _)

private theorem cast_matches {E E' : ECR.Endoscopic.{u,v,w,i,g,max g (r+1),a,o,o}
    B.S (B.P x) s} (e : E = E') (f : B.S.Test (B.P x).group) (h : E.Tests) :
    E.Matches f h ↔ E'.Matches f (cast (congrArg ECR.Endoscopic.Tests e) h) := by
  subst E'
  rfl

/-- Read the target pair after evaluating the choice function at the prescribed entry. -/
def tableTarget (t : (C.table.E x s).Tests) : (C.ord.m.S.tests C.ord.m.conv).Test :=
  let h : C.datum.Tests := cast (congrArg ECR.Endoscopic.Tests C.datum_eq) t
  Rational.test C.ord.m.ordinary (C.ord.target h.1.val h.2.val)

theorem embeddingAt (f : B.S.Test (B.P x).group) (t : (C.table.E x s).Tests) :
    (C.table.E x s).Matches f t ↔ Transfer.Matches C.ord.m.A (C.ord.source f) (C.tableTarget t) :=
  (cast_matches (B := B) (x := x) C.datum_eq f t).trans (C.embedding f _)

/-- Construct the ordered comparison once the class lists, quotient integrands
and their measures have been identified on these coordinate maps. -/
def groupChart (Y : C.table.OrderedCuts x s)
    (central : C.ord.m.S.CentralMeasures) (tori : C.ord.m.S.TorusMeasures)
    (R : Y.groupOrbits.Classes (C.ord.m.localMatching central tori))
    (hS : ∀ f, B.S.Support (B.P x) s f → R.SourceTest f (C.ord.source f))
    (hT : ∀ t : (C.table.E x s).Tests,
      R.TargetTest (Transfers.OrderedCuts.pair (D := C.table) (x := x) (s := s) t)
        (C.tableTarget t)) :
    Y.GroupChart (C.ord.m.localMatching central tori) where
  classes := R
  source := C.ord.source
  target := C.tableTarget
  onSource := hS
  onTarget := hT
  embedding f _ t := C.embeddingAt f t

theorem principal_iff (ep : B.TrivialEndpoint) : C.atlas.table.row.ECR1 x ↔ C.PrincipalIdentity := by
  rw [← ((localIndex ep).2.2.2 C.atlas.table x).1]
  exact forall_congr' fun f => forall_congr' fun h => imp_congr (C.gl_iff f h) Iff.rfl

theorem ordered_of_choice (ep : B.TrivialEndpoint) (hc : D.choice x s = c)
    (h : C.atlas.table.row.ECR2 x) : C.OrderedIdentity := by
  subst c
  have hs := ((localIndex ep).2.2.2 C.atlas.table x).2.1.mpr h s
  exact fun f hf t ht => hs f hf t ((C.ord_iff f t).mpr ht)

theorem ordered_of_row (ep : B.TrivialEndpoint) (h : C.table.row.ECR2 x) : C.OrderedIdentity := by
  have hs := ((localIndex ep).2.2.2 C.table x).2.1.mpr h s
  rw [C.datum_eq] at hs
  exact fun f hf t ht => hs f hf t ((C.ord_iff f t).mpr ht)

end Charts

namespace Atlas
variable [CharZero F] (U : Atlas F D)

/-- Transport a dependent application to a table identified with the installed
one. It suffices to treat lifts of choices on the template. -/
theorem allChoices {V : B.Transfers.{u,v,w,i,g,r,o,a}} (e : V = U.table)
    (Q : ∀ T : B.Transfers.{u,v,w,i,g,r,o,a}, B.Choice T.transfer x s → Prop)
    (h : ∀ c : B.Choice D.transfer x s, Q U.table (U.lift c)) :
    ∀ q : B.Choice V.transfer x s, Q V q := by
  subst V
  exact fun q => h (U.lower q)

/-- Read a prescribed choice in the test types of the installed table. -/
theorem atChoice (ep : B.TrivialEndpoint) (q : B.Choice U.table.transfer x s)
    (P : Principal F (D.gl x).glGroup (B.group x) (D.gl x).twist)
    (O : Ordered F (B.group x) (B.Y.group q.pos.factor.param.group)
      (B.Y.group q.neg.factor.param.group))
    (hp : U.principal ⟨x,(D.gl x).principal⟩ = some P)
    (ho : U.ordered ⟨(B.P x).group,q.pos.factor.param.group,q.neg.factor.param.group,q.xi⟩ =
      some O)
    (hr : B.C.kind (B.P x).group = .evenO →
      (O.rep ∈ (B.group x).identity ↔ s ∈ (B.P x).family.plus)) :
    let C : Charts F D (U.lower q) := ⟨U,P,O,hp,ho,hr⟩
    (∀ f h, (U.table.L x).matching (U.table.L x).principal f h ↔ C.glMatch f h) ∧
    (∀ f, B.S.Support (B.P x) s f → ∀ t : (B.endoscopic q).Tests,
      (B.endoscopic q).Matches f t ↔ C.ordMatch f t) ∧
    (U.table.row.ECR1 x ↔ C.PrincipalIdentity) ∧
    ((select U.table q).row.ECR2 x → C.OrderedIdentity) := by
  intro C
  exact ⟨C.gl_iff,fun f _ t => C.ord_iff f t,C.principal_iff ep,C.ordered_of_row ep⟩

end Atlas

theorem packetMatching : PacketMatchingStatement.{u,v,w,i,g,r,o,a,b} := by
  intro F _ _ _ _ _ W _ _ K B A
  have ep := A.endpoint
  refine ⟨ep, connectedConversion B, ?_⟩
  intro D x s
  refine ⟨fun _ _ => rfl, ?_⟩
  intro c C
  refine ⟨C.datum_eq,C.source_bijective ep,C.gl_iff,C.ord_iff,C.usesMatchingData,
    C.principal_iff ep,C.ordered_of_choice ep,?_⟩
  intro h
  have eq := C.ordered_of_row ep h
  exact ⟨eq,fun f hf t v ht hv => (eq f hf t ht).trans (eq f hf v hv).symm⟩

section Padic
open LocalField Correspondence EllipticSL2
open scoped MatrixGroups
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {p : ℕ} [Fact p.Prime]
private local instance (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
private local instance (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
private local instance (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
private local instance (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier

attribute [local instance] LocalGalois.localNormedField torus_isTopologicalGroup
attribute [local instance high] torusTopology

/-- The nonzero unit transfer is a match for the installed embedding whenever the
ordered chart has the indicated stable evaluations, classes, factors and quotients. -/
theorem Charts.torus_unit {K : PadicField.{0} p}
    (d : K.Carrier) [Fact (¬ IsSquare d)] (ψ : NontrivialAdditiveCharacter K) (t : K.Carrierˣ)
    [MeasurableSpace (SL(2, K.Carrier))] [BorelSpace (SL(2, K.Carrier))]
    [MeasurableSpace (Torus d)] [BorelSpace (Torus d)]
    (dg : Measure (SL(2, K.Carrier))) [dg.IsHaarMeasure] (dt : Measure (Torus d)) [dt.IsHaarMeasure] :
    ∃ c : K.Carrierˣ, c ∉ normSubgroup d ∧ ∃ m : RegularMeasures d c,
      (∀ z hz, CompatibleOrbits dg dt (m z hz)) ∧ ∃ φ : SchwartzBruhat (SL(2, K.Carrier)),
      φ ≠ 0 ∧ (∃ z : Torus d, ∃ hz : z.val.val.im ≠ 0, orbitalDifference (m z hz) φ ≠ 0) ∧
      ∀ {W : Type u} [Group W] [TopologicalSpace W] {A₀ : Option (Quadratic W)}
        {B : PacketTable.{u,v,w,i,g,r,o} A₀} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
        {x : Key A₀} {s : A (B.P x).I} {b : B.Choice D.transfer x s} (C : Charts K.Carrier D b),
        B.C.kind (B.P x).group = .symplectic →
        Subsingleton (B.Y.group C.datum.split.pos.param.group).X →
        ∀ (α : SL(2, K.Carrier) ≃ₜ* (B.group x).X)
          (β : Torus d ≃ₜ* (B.Y.group C.datum.split.neg.param.group).identity.toSubgroup)
          (z : C.ord.m.N.rows C.ord.m.E → Torus d) (hz : ∀ δ, (z δ).val.val.im ≠ 0)
          (e : ∀ δ, ↥(C.ord.m.reps δ).reps ≃ Bool),
          (∀ δ (p : SchwartzBruhat (B.Y.group C.datum.split.pos.param.group).X)
              (n : SchwartzBruhat (B.Y.group C.datum.split.neg.param.group).X),
            (C.ord.m.S.tests C.ord.m.conv).orbital δ.val
              (Rational.test C.ord.m.ordinary (C.ord.target p n)) =
            p 1 * n (β (z δ)).val) →
          (∀ δ (q : ↥(C.ord.m.reps δ).reps),
            C.ord.m.N.twistRoot * C.ord.m.N.extend C.ord.m.E C.ord.m.A.Δ δ.val q.val.val *
              sqrtDiscriminant C.ord.m.X.α q.val.val =
            normWeight d (t : K.Carrier) *
              factor (residueNormalizedAbsoluteValue K.Carrier) (padicLambda d ψ) (z δ)
                (orbitRep (z δ) c (e δ q))) →
          (∀ δ (q : ↥(C.ord.m.reps δ).reps) (f : SchwartzBruhat (B.group x).X),
            orbital (rationalTwist C.ord.m.X.α) q.val.val le_rfl (C.ord.m.X.D.full q.val)
              C.ord.m.X.D.ω (C.ord.source f) =
            orbitValue (m (z δ) (hz δ)) (fun y => f (α y)) (e δ q)) →
          ∃ (f : B.S.Test (B.P x).group) (h : C.datum.Tests),
            B.S.Support (B.P x) s f ∧ (∀ y, f.val (α y) = φ y) ∧
            (∀ y, B.S.tensor h.1 h.2 (1, (β y).val) = 1) ∧
            C.ordMatch f h ∧ C.datum.Matches f h ∧
            (ZeroAction K.Carrier B → C.table.row.ECR2 x →
              B.pointProduct C.datum h = B.pointDistribution (B.P x) (B.packet x) s f) := by
  obtain ⟨c,hc,m,hm,φ,_,_,hφ,_,_,_,hd,_,ht⟩ :=
    orderedUnitMatch.{u,v,w,i,g,r,o,a} d ψ t dg dt
  refine ⟨c,hc,m,hm,φ,hφ,hd,?_⟩
  intro W _ _ A₀ B D x s b C hkind hpoint α β z hz e hstable hfactor horbit
  have hreal := ht C.table x s hkind
  dsimp only at hreal
  rw [C.datum_eq] at hreal
  obtain ⟨⟨f,h,hs,hf,hh,hM⟩,_⟩ := hreal hpoint α β
  have hrow := C.ord.equations_of_torus m (residueNormalizedAbsoluteValue K.Carrier)
    (padicLambda d ψ) t α (fun y => (β y).val) z hz e hstable hfactor horbit f h.1.val h.2.val hM
  have hw : C.ordMatch f h := (C.ord.m.equations_iff _ _).mp hrow
  exact ⟨f,h,hs,hf,hh,hw,(C.ord_iff f h).mpr hw,
    fun A hr => C.ordered_of_row A.endpoint hr f hs h hw⟩

end Padic

end Langlands.Endoscopy.Classification.PacketTable.Orbital
