import Langlands.Endoscopy.Classification.BinaryTable
import Langlands.Endoscopy.Classification.BinaryPairingProof
import Langlands.Endoscopy.Classification.BinaryParameterProof
import Langlands.Endoscopy.Classification.BinaryTransferProof

/-! # Recovering the two occurrences from transfer -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Correspondence Langlands.Weil.Local Langlands.Hecke Parameter LocalKind
open Langlands.Aubert.Twisted Packet LocalGroup BinaryPairing

universe u v w i g r o a
namespace BinaryTable

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {e : ReciprocityCandidate F}
    {ψ : (binaryIndex F).Param} {χ : QuasiCharacter F}

private theorem scalar (hχ : BinaryWeight F e ψ χ) (hs : χ = χ⁻¹)
    (A : ARep nonarchimedean (localWeilGroup F) 2) (hA : aClassOf A = ψ.val)
    (w : localWeilGroup F) (z : ℂ)
    (he : (wdCoordinates.{0} 2 (aWeil A.val w).val).HasEigenvalue z) :
    z = (χ (reciprocityHom F e w) : ℂ) := by
  obtain ⟨B,hB,hd⟩ := hχ
  obtain ⟨C,hC⟩ := Quotient.exact (hA.trans hB.symm)
  let a := (χ (reciprocityHom F e w) : ℂ)
  have hv : a = a⁻¹ := by
    have hh := congrArg (fun ρ : QuasiCharacter F => (ρ (reciprocityHom F e w) : ℂ)) hs
    change a = (↑((χ (reciprocityHom F e w))⁻¹) : ℂ) at hh
    exact hh.trans (Units.val_inv_eq_inv_val _)
  have hmat : (B.val ((w,1),1)).val = a • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hd]
    change !![a,0;0,a⁻¹] = _
    rw [← hv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hmul : C.val * (A.val ((w,1),1)).val = (B.val ((w,1),1)).val * C.val :=
    congrArg Units.val (show C * A.val ((w,1),1) = B.val ((w,1),1) * C from hC _)
  have hval : (A.val ((w,1),1)).val = a • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    apply C.isUnit.mul_left_cancel
    rw [hmul, hmat, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  obtain ⟨v,hv'⟩ := he.exists_hasEigenvector
  have hx := hv'.apply_eq_smul
  change wdCoordinates.{0} 2 (A.val ((w,1),1)).val v = z • v at hx
  rw [hval, map_smul, map_one, LinearMap.smul_apply, Module.End.one_apply] at hx
  exact (smul_left_injective ℂ hv'.2 hx).symm

variable {H : LocalGroup.{g}} {D : IndexTwo H.identity.toSubgroup}
    {μ : H.identity.toSubgroup →* ℂˣ}

private theorem level {j : H.Irr.{g,r}} (h : H.ContainsLine j μ) :
    IsOpen (μ.ker : Set H.identity.toSubgroup) ∧
    ∃ J : OpenSubgroup H.X, J ≤ H.identity ∧ ∀ t : H.identity.toSubgroup, t.val ∈ J → μ t = 1 := by
  obtain ⟨v,hv,he⟩ := h
  obtain ⟨K,hK⟩ := j.property.1 v
  have hfix (t : H.identity.toSubgroup) (ht : t.val ∈ K) : μ t = 1 := by
    apply Units.ext
    apply smul_left_injective ℂ hv
    change (μ t : ℂ) • v = ((1 : ℂˣ) : ℂ) • v
    rw [Units.val_one, one_smul, ← he]
    exact hK ⟨t.val, ht⟩
  refine ⟨?_, K ⊓ H.identity, inf_le_right, fun t ht => hfix t ht.1⟩
  apply μ.ker.isOpen_of_mem_nhds (g := 1)
  exact Filter.mem_of_superset ((K.isOpen.preimage continuous_subtype_val).mem_nhds K.one_mem)
    (fun t ht => hfix t ht)

private theorem trace {j : H.Irr.{g,r}} {s : ℂ} (ha : H.BinaryExtension D μ j s)
    {K : OpenSubgroup H.X} (hk : IsCompact (K : Set H.X)) (hle : K ≤ H.identity)
    (hm : ∀ t : H.identity.toSubgroup, t.val ∈ K → μ t = 1)
    (x : H.X) (a : ℂ) (hx : ∀ v, (H.model j).representation x v = a • v) :
    H.theta j (H.translateTest x K hk) = a := by
  obtain ⟨l⟩ := ha.1
  let ρ := (H.model j).representation
  have hfix (v : H.model j) : v ∈ fixedVectors ρ K.toSubgroup := by
    intro t
    let b : H.identity.toSubgroup := ⟨t.val, hle t.property⟩
    change (H.model j).representation b.val v = v
    rw [ha.2.1, hm b t.property, Units.val_one, one_smul]
  change Character.distribution H.haar ρ j.property _ = _
  let d : ℂ →ₗ[ℂ] H.model j := a • l.symm.toLinearMap
  rw [Character.distribution_apply, FiniteRankEnd.trace_eq_of_factorization _ l.toLinearMap d (by
    apply LinearMap.ext
    intro v
    have hg := integratedAction_leftTranslate H.haar ρ j.property.1 x
      (HeckeAlgebra.normalizedIndicator H.haar K hk) v
    refine hg.trans ?_
    change ρ x (heckeAction H.haar ρ j.property.1
      (HeckeAlgebra.normalizedIndicator H.haar K hk) v) = a • l.symm (l v)
    rw [heckeAction_normalizedIndicator_of_fixed H.haar ρ j.property.1 K hk (hfix v),
      LinearEquiv.symm_apply_apply]
    exact hx v)]
  have hd : l.toLinearMap.comp d = a • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := by
    apply LinearMap.ext
    intro z
    change l (a • l.symm z) = a • z
    rw [map_smul, LinearEquiv.apply_symm_apply]
  rw [hd, map_smul, LinearMap.trace_id, Module.finrank_self]
  simp

private theorem separate {I : Type*} [Fintype I] (hn : Fintype.card I = 2)
    (p : I → I) {Y : Type*} (f : I → Y) (h : ∀ j, f (p j) ≠ f j) : Function.Injective f := by
  let r : I ≃ Bool := Fintype.equivOfCardEq hn
  intro j k he
  by_contra hne
  have hd : p j ≠ j := fun hh => h j (congrArg f hh)
  have aux : ∀ a b c : Bool, a ≠ c → b ≠ c → a = b := by decide
  have hk := r.injective (aux _ _ _ (r.injective.ne hd) (r.injective.ne (Ne.symm hne)))
  exact h j ((congrArg f hk).trans he.symm)

section Table
variable {W : Type u} [Group W] [TopologicalSpace W] {K₀ : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K₀) (x : Key K₀)
    (D : IndexTwo (B.group x).identity.toSubgroup)

private theorem outside {K : OpenSubgroup (B.group x).X}
    (hk : IsCompact (K : Set (B.group x).X)) (hle : K ≤ (B.group x).identity) :
    B.S.OnComponent (G := (B.P x).group) 1 ((B.group x).translateTest D.ε K hk) := by
  classical
  intro y hy
  have hm : y ∈ (B.group x).identity := by
    by_contra hn
    exact hy (ite_eq_right hn)
  have hn : D.ε⁻¹ * y ∉ (K : Set (B.group x).X) := by
    intro h
    have hh := (B.group x).identity.mul_mem (hle h) ((B.group x).identity.inv_mem hm)
    rw [mul_inv_cancel_right] at hh
    exact D.not_mem ((B.group x).identity.inv_mem_iff.mp hh)
  change HeckeAlgebra.normalizedIndicator (B.group x).haar K hk (D.ε⁻¹ * y) = 0
  rw [HeckeAlgebra.normalizedIndicator_apply, Set.indicator_of_notMem hn, mul_zero]

private theorem indexing (hd : DoubleBlock (B.P x).family)
    (ha : B.C.kind (B.P x).group = .evenO) (he : B.EvenAction x)
    (hn : Fintype.card (B.packet x).Occ = 2) (f : B.S.Test (B.P x).group)
    (hf : B.S.OnComponent 1 f)
    (ht : ∀ j, B.S.theta (B.P x).group ((B.packet x).label j) f ≠ 0) :
    (B.packet x).MultiplicityFree ∧ B.PairingBijection x := by
  classical
  obtain ⟨-,d,-,-,⟨a⟩⟩ := he ha
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp (hd.1.symm ▸ (by decide : 0 < 2))
  have hc : (B.P x).family.det (Packet.e c) = 1 := by
    simp [GoodFamily.det,dimParity,Packet.e,hd.2.1]
  have hneg {z : ℂ} (h : z ≠ 0) : (-1 : ℂ) * z ≠ z := by
    intro hh
    have h1 := mul_right_cancel₀ h (hh.trans (one_mul z).symm)
    norm_num at h1
  have hp : parityCharacter 1 = -1 := by simp [parityCharacter]
  constructor
  · apply separate hn a.perm
    intro j h
    have hsig := d.trace ((B.packet x).label j) 1 f hf
    rw [← a.label j,h,hp] at hsig
    exact hneg (ht j) hsig.symm
  · have hi : Function.Injective (B.packet x).pairing := by
      apply separate hn a.perm
      intro j h
      have hsig := a.weight j (Packet.e c)
      rw [h,hc,hp] at hsig
      apply hneg _ hsig.symm
      rcases GoodFamily.addChar_sign ((B.packet x).pairing j)
        ((B.P x).family.centralRelations.mkQ (Packet.e c)) with he | he <;> rw [he] <;> norm_num
    obtain ⟨r,-⟩ := pairing _ hd
    let q : (B.packet x).Occ ≃ Bool := Fintype.equivOfCardEq hn
    let := Fintype.ofEquiv Bool r
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,Fintype.card_congr (q.trans r)⟩

private theorem value (hd : DoubleBlock (B.P x).family)
    (ha : B.C.kind (B.P x).group = .evenO) (hs : (B.P x).sArthur = 0)
    (hn : Fintype.card (B.packet x).Occ = 2)
    {μ : (B.group x).identity.toSubgroup →* ℂˣ} {k : Bool}
    (h : Signed (B.P x).family (B.group x) D μ (B.packet x) k)
    {K : OpenSubgroup (B.group x).X}
    (hk : IsCompact (K : Set (B.group x).X)) (hle : K ≤ (B.group x).identity)
    (hm : ∀ t : (B.group x).identity.toSubgroup, t.val ∈ K → μ t = 1) (c : (B.P x).I) :
    let f := (B.group x).translateTest D.ε K hk
    B.S.Support (B.P x) (Packet.e c) f ∧
    B.S.distribution (B.P x) (B.packet x) (Packet.e c) f = reflectionSign k := by
  classical
  let f := (B.group x).translateTest D.ε K hk
  have hc : (B.P x).family.det (Packet.e c) = 1 := by
    simp [GoodFamily.det,dimParity,Packet.e,hd.2.1]
  refine ⟨B.S.support_of_component (by rw [hc]; exact outside B x D hk hle), ?_⟩
  have hsum := B.S.distribution_shift (B.packet x) (Packet.e c) f
  have hval (j : (B.packet x).Occ) :
      (B.packet x).pairing j ((B.P x).family.centralRelations.mkQ (Packet.e c)) *
      B.S.theta (B.P x).group ((B.packet x).label j) f = reflectionSign k := by
    have he := (h c).1 j
    change (B.packet x).pairing j ((B.P x).family.gen c) *
      (B.group x).theta ((B.packet x).label j) f = _
    rw [show (B.group x).theta ((B.packet x).label j) f = _ from
      trace he hk hle hm D.ε _ he.2.2]
    change (B.packet x).pairing j ((B.P x).family.gen c) *
      (reflectionSign k * (B.packet x).pairing j ((B.P x).family.gen c)) = _
    rcases GoodFamily.addChar_sign ((B.packet x).pairing j) ((B.P x).family.gen c) with h' | h' <;>
      rw [h'] <;> ring
  rw [hs, add_zero, ha, Finset.sum_congr rfl (fun j _ => hval j), Finset.sum_const,
    Finset.card_univ, hn] at hsum
  change (↑(2 : ℕ) : ℂ) * _ = (2 : ℕ) • _ at hsum
  rw [nsmul_eq_mul] at hsum
  exact mul_left_cancel₀ (by norm_num : (↑(2 : ℕ) : ℂ) ≠ 0) hsum

end Table

private theorem count {I : Type o} [Fintype I] (label : I → H.Irr.{g,r})
    (hl : ∀ j, H.ContainsLine (label j) μ) (hi : ∀ t, μ (D.conjugation t) = μ t)
    (h : ∀ J : OpenSubgroup H.X, ∃ (K : OpenSubgroup H.X)
      (hk : IsCompact (K : Set H.X)), K ≤ J ∧ ∑ j, H.theta (label j) (H.translateTest 1 K hk) = 2) :
    IsOpen (μ.ker : Set H.identity.toSubgroup) ∧ Fintype.card I = 2 ∧
      ∃ J : OpenSubgroup H.X, J ≤ H.identity ∧ (∀ t : H.identity.toSubgroup, t.val ∈ J → μ t = 1) ∧
        ∃ (K : OpenSubgroup H.X) (hk : IsCompact (K : Set H.X)), K ≤ J ∧
          ∀ j, H.theta (label j) (H.translateTest D.ε K hk) ≠ 0 := by
  have hn : Nonempty I := by
    by_contra! he
    obtain ⟨K,hk,-,h2⟩ := h H.identity
    simp at h2
  obtain ⟨j⟩ := hn
  obtain ⟨ho,J,hJ,hμ⟩ := level (hl j)
  obtain ⟨K,hk,hle,h2⟩ := h J
  have hsub : K ≤ H.identity := le_trans hle hJ
  have hm (t : H.identity.toSubgroup) (ht : t.val ∈ K) : μ t = 1 := hμ t (hle ht)
  obtain ⟨L,-,hL⟩ := (binaryDouble.{g,r,o} H D μ ho hi).1
  have hv (i : I) : H.theta (label i) (H.translateTest 1 K hk) = 1 ∧
      H.theta (label i) (H.translateTest D.ε K hk) ≠ 0 := by
    obtain ⟨b,hb⟩ := classify H D μ hi L hL (hl i)
    rw [← hb]
    refine ⟨trace (hL b) hk hsub hm 1 1 (fun v => by rw [map_one, one_smul]; rfl), ?_⟩
    rw [trace (hL b) hk hsub hm D.ε _ (hL b).2.2]
    cases b <;> norm_num [reflectionSign]
  refine ⟨ho, ?_, J, hJ, hμ, K, hk, hle, fun i => (hv i).2⟩
  rw [Finset.sum_congr rfl (fun i _ => (hv i).1), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at h2
  exact_mod_cast h2

private theorem recover (hχ : BinaryWeight F e ψ χ) (hs : χ = χ⁻¹)
    (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F))
    (hl : L.BinaryLines F e ψ) :
    let B := L.table none
    let x := (binaryIndex F).key ψ
    ∃ R : BinaryCoordinate F (B.group x),
      ∀ j, (B.group x).ContainsLine ((B.packet x).label j) (R.weight F χ) := by
  obtain ⟨R,A,hA,h⟩ := hl
  refine ⟨R, fun j => ?_⟩
  obtain ⟨ν,hν,he⟩ := h j
  have heq : ν = R.weight F χ := by
    ext t
    obtain ⟨b,rfl⟩ := (R.chart.trans R.identify).surjective t
    obtain ⟨w,rfl⟩ := reciprocityHom_surjective F e b
    change (ν _ : ℂ) = (χ ((R.chart.trans R.identify).symm
      ((R.chart.trans R.identify) (reciprocityHom F e w))) : ℂ)
    rw [MulEquiv.symm_apply_apply]
    exact scalar hχ hs A hA w _ (he w)
  exact heq ▸ hν

end BinaryTable
open BinaryTable

set_option maxHeartbeats 1200000 in
theorem binaryTable : BinaryTableStatement.{u,v,w,i,g,r,o,a} := by
  intro p hp F e ψ χ hχ hs L B x H T hd he h1 ht D hD
  have ha : B.C.kind (B.P x).group = .evenO := by
    exact (B.kind _).trans (congrArg Index.kind (B.group_eq x))
  have hab : H.AbelianIndexTwo := by
    obtain ⟨R,-⟩ := ht
    refine ⟨(B.components (B.P x).group ?_).trans (by rw [ha]; rfl), ?_⟩
    · exact lt_of_lt_of_eq (by decide : 0 < 2) (congrArg Index.degree (B.group_eq x)).symm
    · intro s t
      let q := R.chart.trans R.identify
      obtain ⟨z,rfl⟩ := q.surjective s
      obtain ⟨y,rfl⟩ := q.surjective t
      exact (map_mul q z y).symm.trans ((congrArg q (mul_comm z y)).trans (map_mul q y z))
  have htemp := (binaryParameter F e ψ).1
  have hz : (B.P x).sArthur = 0 := PacketTable.sArthur_eq_zero (L.presents none x) htemp
  obtain ⟨R,hR⟩ := recover hχ hs L (binaryTransfer F L e ψ htemp hab h1 ht).1
  let μ := R.weight F χ
  have hi (t : H.identity.toSubgroup) : μ (D.conjugation t) = μ t := by
    rw [hD, map_inv]
    exact congrArg (fun ρ : QuasiCharacter F => ρ ((R.chart.trans R.identify).symm t)) hs.symm
  have hsum (J : OpenSubgroup H.X) :
      ∃ (K : OpenSubgroup H.X) (hk : IsCompact (K : Set H.X)), K ≤ J ∧
        ∑ j, H.theta ((B.packet x).label j) (H.translateTest 1 K hk) = 2 := by
    obtain ⟨R',A,hA,h⟩ := ht
    obtain ⟨K,hk,hle,hK,hgl⟩ := h J
    obtain ⟨f,hf,hθ⟩ := hgl 1
    rw [h1 _ _ hf, hχ.trace_value A hA] at hθ
    have hχ₁ : χ 1 = 1 := by
      let _ := F.canonicalTopologicalData.topology
      exact map_one χ
    simp only [map_one, hχ₁, Units.val_one, inv_one, one_add_one_eq_two] at hθ
    have hshift := B.S.distribution_shift (B.packet x) 0 (H.torusTest K hk hle 1).val
    simp only [hz, zero_add, map_zero, AddChar.map_zero_eq_one, one_mul] at hshift
    exact ⟨K,hk,hK,hshift.symm.trans hθ⟩
  obtain ⟨ho,hn,J,hJ,hμ,K,hk,hK,hf⟩ := count (B.packet x).label hR hi hsum
  obtain ⟨hm,hb⟩ := indexing B x hd ha he hn (H.translateTest D.ε K hk)
    (outside B x D hk (le_trans hK hJ)) hf
  obtain ⟨⟨k,hk'⟩,hu⟩ := (binaryPairing.{g,r,i,o} _ hd H D μ ho hi).2
    (B.packet x) ⟨hm,hb,hR⟩
  refine ⟨hn,hm,hb,hu (fun _ => ((binaryParameter F e ψ).2.2.2 χ hχ).1 _),R,k,hk',J,hJ,?_⟩
  intro K' hk₀ hle c
  obtain ⟨hsup,hval⟩ := value B x D hd ha hz hn hk' hk₀ (le_trans hle hJ)
    (fun t ht => hμ t (hle ht)) c
  exact ⟨hsup,hval,fun h2 h hh => (h2 _ _ hsup h hh).trans hval⟩

end Langlands.Endoscopy.Classification
