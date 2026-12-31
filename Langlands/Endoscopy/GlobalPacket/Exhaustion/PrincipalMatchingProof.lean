import Langlands.Endoscopy.GlobalPacket.Exhaustion.PrincipalMatching

/-! # Construction of the unramified principal transfer -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Filter
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

local notation "Fr" => Langlands.Stabilization.Global.frobenius

private theorem principalSection (L : TwistedMatrixLGroup UnramifiedWeil)
    (x : ComplexGL L.n) (hx : (x, Fr) ∈ L.group) :
    ∃ c : UnramifiedWeil →* ComplexGL L.n × UnramifiedWeil,
      Continuous c ∧ ∀ w, c w ∈ L.group ∧ (c w).2 = w := by
  let c : UnramifiedWeil →* ComplexGL L.n × UnramifiedWeil := {
    toFun := fun w => (x, Fr) ^ w.toAdd
    map_one' := zpow_zero _
    map_mul' := fun a b => zpow_add _ a.toAdd b.toAdd }
  refine ⟨c, continuous_of_discreteTopology, fun w => ⟨L.group.zpow_mem hx _,?_⟩⟩
  change MonoidHom.snd _ _ ((x, Fr) ^ w.toAdd) = w
  rw [map_zpow]
  change (Multiplicative.ofAdd (1 : ℤ)) ^ w.toAdd = w
  rw [← ofAdd_zsmul]
  simp

private def principalDatum (L : TwistedMatrixLGroup UnramifiedWeil) (ht : L.twist = 1)
    (x : ComplexGL L.n) (hx : (x, Fr) ∈ L.group) : EndoscopicDatum L 1 where
  group := L.group
  le := le_rfl
  isClosed := by
    convert isClosed_univ
    ext z
    simp
  s := 1
  s_mem := by simp [ht]
  semisimple := by
    rw [Units.val_one,Matrix.toLin'_one]
    exact Module.End.isSemisimple_id
  dual_eq := by
    simp only [one_mul,mul_one,and_true]
    exact (IsPreconnected.connectedComponentIn L.connected.isPreconnected L.group.one_mem).symm
  split := principalSection L x hx
  cocycle := 1
  isCocycle := ⟨continuous_const,fun _ => (Data.center _).one_mem,fun _ _ _ => by simp⟩
  cohomologous := ⟨1,(Data.center _).one_mem,fun _ _ => by simp⟩
  conj := fun _ _ => by simp

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}

private theorem principalEmbedding (h : PrincipalPlaces X) (v : FinitePlace F) (hv : v ∉ X.V) :
    ∃ E : FrobeniusEmbedding X.U X.U v, ∀ a b, E.Matches a b ↔ a = b := by
  obtain ⟨ht,hω,x,hx⟩ := h v hv
  let E : FrobeniusEmbedding X.U X.U v := {
    a := 1
    cocycle := ⟨continuous_const,fun _ => (Data.center _).one_mem,fun _ _ _ => by simp⟩
    char_value := hω.symm
    datum := principalDatum (X.U.L v) ht x hx
    ξ := MonoidHom.id _
    continuous := continuous_id
    injective := Function.injective_id
    overWeil := fun _ => rfl }
  refine ⟨E,fun a b => ⟨?_,?_⟩⟩
  · rintro ⟨g,y,z,hy,hz,rfl,rfl⟩
    have e : y = z := Subtype.ext (congrArg Prod.fst (hy.symm.trans hz))
    rw [e]
  · rintro rfl
    obtain ⟨y,rfl⟩ := Quotient.exists_rep a
    exact ⟨⟨(y.val,Fr),y.property.1⟩,y,y,rfl,rfl,rfl,rfl⟩

private theorem principalTransfer (h : PrincipalPlaces X) :
    ∃ T : HeckeTransfer X.U X.D X.U X.D, T.bad = X.V ∧
      (∀ v hv g, T.pull v hv g = Finsupp.single g 1) ∧
      (∀ v hv a b, (T.embedding v hv).Matches a b ↔ a = b) := by
  choose E hE using principalEmbedding h
  let T : HeckeTransfer X.U X.D X.U X.D := {
    bad := X.V
    source := X.good
    target := X.good
    embedding := E
    pull := fun _ _ g => Finsupp.single g 1
    satake := by
      intro v hv a b hab g
      rw [(hE v hv a b).mp hab,Finsupp.sum_single_index (by simp),one_mul]
    central := fun ζ => ⟨ζ,Eventually.of_forall fun v hv a ha =>
      ⟨a,(hE v hv a a).mpr rfl,ha⟩⟩ }
  exact ⟨T,rfl,fun _ _ _ => rfl,hE⟩

theorem principalMatching : PrincipalMatchingStatement := by
  intro F _ _ X hp hs I R hR
  obtain ⟨T,hb,hp',he⟩ := principalTransfer hp
  let M : HeckeMatching X X := ⟨T,X.stable⟩
  refine ⟨M,rfl,hb,hp',he,?_,?_,?_⟩
  · funext a
    apply (T.transfer.property a a).mpr
    obtain ⟨S,c,_,hc⟩ := a.property
    exact ⟨S,S,c,c,hc,hc,Eventually.of_forall fun v hv _ _ => (he v hv _ _).mpr rfl⟩
  · exact fun v hv b _ => ⟨b,(he v hv _ _).mpr rfl⟩
  · intro S hS
    refine ⟨hS, hb.symm ▸ hS,fun b => ⟨b,fun f hf => ⟨f,hf,rfl⟩⟩,?_⟩
    intro b f u g hfg hu
    let k : X.U.SphericalTest S := [(1,[b])]
    have apply_eq (l : X.Level S) : convolve k l.val = b.apply l.val := by
      simp [k,convolve]
    obtain ⟨w,hw,_⟩ := hR.eigen S hS g k
    refine ⟨w,?_,hs S hS k f g u w hfg (hu.trans (apply_eq f).symm) hw⟩
    unfold HeckeMatching.Pulled
    dsimp only [M]
    rw [hp']
    refine ⟨fun _ => b.reps,?_,?_⟩
    · intro y hy
      have e : y = b.g := by simpa using hy
      exact e.symm ▸ b.transversal
    · rw [Finsupp.sum_single_index (by simp),one_smul]
      exact hw.trans (apply_eq g)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
