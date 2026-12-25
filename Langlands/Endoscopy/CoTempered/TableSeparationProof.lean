import Langlands.Endoscopy.CoTempered.TableSeparation
import Langlands.Endoscopy.CoTempered.InitialWeilMatchProof
import Langlands.Endoscopy.Classification.SwapCatalog
import Langlands.Endoscopy.Packet.CharacterExtension

/-! # Identifying a tempered key and its occurrence by the labeled blocks -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients Matrix
open scoped Classical

universe u g r i o w t v k

namespace TableOcc
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} {L : TableLabels B W}
    {F : StarFactors.{u}} {base : V ≃ₜ* Langlands.Weil.Local.localWeilGroup F.F}
    {basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)}
    {x y : TableOcc B}

set_option maxHeartbeats 500000 in
private theorem identify {a b : Key K} {e : StarCoordinates F a.G base}
    {e' : StarCoordinates F b.G base} (cat : BlockTraceCatalog B)
    (X : TemperedBlockLabels L basis a e) (Y : TemperedBlockLabels L basis b e')
    (j : (B.P a).I) (l : (B.P b).I) (h : L.label a j = L.label b l) :
    (B.P a).block j = (B.P b).block l := by
  apply (cat a b _ _).mpr
  intro w w' hw d z
  have he : e.move w = e'.move w' := Subtype.ext (by rw [e.agrees,e'.agrees,hw])
  obtain ⟨A,Q,hA,hQ,ht⟩ :=
    (initialWeilMatch basis (X.simple j) (Y.simple l) (X.label j) (Y.label l)).mpr
      (congrArg Prod.fst h.symm)
  rw [X.trace_eq,Y.trace_eq,h,he]
  congr 1
  calc
    _ = trace (Q * (A * (X.base j (e'.move w')).val)) := by
      rw [← Matrix.mul_assoc,hQ,Matrix.one_mul]
    _ = _ := by rw [trace_mul_comm,ht,Matrix.mul_assoc,hA,Matrix.mul_one]

private theorem match_blocks {α β γ δ : Type*} [Fintype α] [Fintype β]
    (f : α → γ) (g : β → γ) (p : α → δ) (q : β → δ)
    (h : Finset.univ.val.map f = Finset.univ.val.map g)
    (hp : ∀ i j, f i = g j → p i = q j) :
    Finset.univ.val.map p = Finset.univ.val.map q := by
  have hc (c : γ) : Fintype.card {a // f a = c} = Fintype.card {b // g b = c} := by
    have hh := congrArg (Multiset.count c) h
    rw [Multiset.count_map,Multiset.count_map] at hh
    simpa [Fintype.card_subtype,Finset.card_def,eq_comm] using hh
  let E := fun c => Fintype.equivOfCardEq (hc c)
  let e := Equiv.ofFiberEquiv E
  rw [← Multiset.map_univ_val_equiv e,Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ => hp i (e i) (Equiv.ofFiberEquiv_map E i).symm

private theorem class_eq {G : Index (Quadratic V)} {ρ τ : ARep nonarchimedean G.Weil G.degree}
    (ss : PacketTable.SemisimpleParameters K) (hg : G.extension = K)
    (h : ∀ z, trace (ρ.val z).val = trace (τ.val z).val) : aClassOf ρ = aClassOf τ := by
  have he : (matrixObject ρ.val).representation.character =
      (matrixObject τ.val).representation.character := by
    funext z
    change LinearMap.trace ℂ _ (toLin' (ρ.val z).val) = LinearMap.trace ℂ _ (toLin' (τ.val z).val)
    rw [trace_toLin'_eq,trace_toLin'_eq,h]
  obtain ⟨f⟩ := GaloisRepresentation.QuadraticFrobeniusPatching.equiv_of_character_eq
    (ss G hg ρ) (ss G hg τ) he
  let m : ComplexGL G.degree := GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv f.toLinearEquiv)
  refine Quotient.sound ⟨m,fun z => ?_⟩
  change m * ρ.val z = τ.val z * m
  apply GeneralLinearGroup.toLin.injective
  rw [map_mul,map_mul,show GeneralLinearGroup.toLin m = _ from
    GeneralLinearGroup.toLin.apply_symm_apply _]
  exact Units.ext (f.isIntertwining' z)

private theorem key_eq {a b : Key K} (ss : PacketTable.SemisimpleParameters K)
    (pa : B.Presents a) (pb : B.Presents b)
    (hf : a.G.SameFamily b.G) (hb : (B.P a).blocks = (B.P b).blocks) : a = b := by
  have hd : a.G.degree = b.G.degree := by rw [← B.degree a,← B.degree b,hb]
  have hg : a.G = b.G := by
    revert hf hd
    generalize a.G = G
    generalize b.G = H
    cases G <;> cases H <;> simp [Index.SameFamily,Index.degree]
    · exact fun he hn => ⟨hn,he⟩
    · exact fun he hn => ⟨he,hn⟩
  obtain ⟨G,h,ψ⟩ := a
  obtain ⟨H,_,φ⟩ := b
  change G = H at hg
  subst H
  obtain ⟨ρ,he,hρ⟩ := pa.1
  obtain ⟨τ,ht,hτ⟩ := pb.1
  have hψ : ψ = φ := by
    apply Subtype.ext
    change aClassOf ρ = ψ.val at he
    change aClassOf τ = φ.val at ht
    rw [← he,← ht]
    apply class_eq ss h
    intro z
    rw [hρ,hτ,hb]
  subst φ
  rfl

private theorem occurrence_eq (hk : x.key = y.key)
    (hs : ∀ i j, L.label x.key i = L.label x.key j → (B.P x.key).block i = (B.P x.key).block j)
    (hi : Function.Injective (B.packet x.key).pairing)
    (hg : ∀ b d, (b,d) ∈ x.param L → x.gen L b d = y.gen L b d) : x = y := by
  obtain ⟨a,ht,hb,i⟩ := x
  obtain ⟨b,_,_,j⟩ := y
  change a = b at hk
  subst b
  have ge (n : (B.packet a).Occ) (l : (B.P a).I) :
      gen L ⟨a,ht,hb,n⟩ (L.label a l).1 (L.label a l).2 =
      (B.packet a).pairing n ((B.P a).family.gen l) := by
    refine gen_of_label L (z := ⟨a,ht,hb,n⟩) ?_ l
    intro p q he
    exact congrArg ((B.packet a).pairing n)
      ((B.P a).family.gen_eq (i := p) (j := q) (hs p q he))
  have hij : i = j := by
    apply hi
    apply (B.P a).family.addChar_ext
    intro l
    rw [← ge i l,← ge j l]
    exact hg _ _ ((mem_param L).mpr ⟨l,rfl⟩)
  subst j
  rfl

set_option maxHeartbeats 600000 in
/-- Equality of the good block labels within a family determines the key
without requiring a member of either packet. -/
theorem key_of_labels (a b : Key K) {e : StarCoordinates F a.G base}
    {e' : StarCoordinates F b.G base} (cat : BlockTraceCatalog B)
    (pa : B.Presents a) (pb : B.Presents b)
    (X : TemperedBlockLabels L basis a e) (Y : TemperedBlockLabels L basis b e')
    (ga : (B.P a).bad = 0) (gb : (B.P b).bad = 0) (hf : a.G.SameFamily b.G)
    (hp : Finset.univ.val.map (L.label a) = Finset.univ.val.map (L.label b)) : a = b := by
  have hb : (B.P a).blocks = (B.P b).blocks := by
    simp only [ECR.Parameter.blocks,ECR.Catalog.expand,ga,gb,Multiset.map_zero,
      zero_add,add_zero]
    exact match_blocks _ _ _ _ hp (identify cat X Y)
  exact key_eq (PacketTable.semisimpleParameters_of_key F.F F.E a e.move) pa pb hf hb

end TableOcc

set_option maxHeartbeats 600000 in
theorem tableSeparation : TableSeparationStatement.{u,g,r,i,o,w,t,v,k} := by
  intro V _ _ K B W L F base basis x y e e' cat px py X Y hf hp
  have hk := TableOcc.key_of_labels x.key y.key cat px py X Y x.good y.good hf hp
  exact ⟨hk,TableOcc.occurrence_eq hk (TableOcc.identify cat X X)⟩

end Langlands.Endoscopy.CoTempered
