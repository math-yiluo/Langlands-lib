import Langlands.Endoscopy.MW.LeviTransport
import Langlands.Endoscopy.MW.ReverseLeviProof
import Langlands.Endoscopy.MW.PairEquivalenceProof

/-! # Conjugation on embedded endoscopic Levis -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Parameter Generic Data
open scoped Pointwise

universe u
variable {W : Type u} [Group W] {n : ℕ}

namespace DatumLevi
section Conjugation
variable {H K : Subgroup (ComplexGL n × W)} {x : ComplexGL n}

private theorem conjPair (x g : ComplexGL n) (w : W) :
    MulAut.conj (x, (1 : W)) (g, w) = (MulAut.conj x g, w) := by
  simp [MulAut.conj_apply, Prod.mk_mul_mk]

private theorem conjMem {G : Type*} [Group G] {A B : Subgroup G} {z : G}
    (h : ConjAct.toConjAct z • A = B) (y : G) :
    MulAut.conj z y ∈ B ↔ y ∈ A := by
  rw [← h]
  exact Subgroup.smul_mem_pointwise_smul_iff (a := ConjAct.toConjAct z)

private theorem conjEq {G : Type*} [Group G] {A B : Subgroup G} {z : G}
    (h : ∀ y, MulAut.conj z y ∈ B ↔ y ∈ A) : ConjAct.toConjAct z • A = B := by
  ext v
  obtain ⟨y, rfl⟩ := (MulAut.conj z).surjective v
  exact (conjMem rfl y).trans (h y).symm

private theorem dualMem (h : ConjAct.toConjAct (x, (1 : W)) • H = K) (g : ComplexGL n) :
    (MulAut.conj x g, (1 : W)) ∈ K ↔ (g, (1 : W)) ∈ H := by
  rw [← conjPair]
  exact conjMem h _

private theorem conjContinuous (x : ComplexGL n) : Continuous (MulAut.conj x) :=
  (continuous_const.mul continuous_id).mul continuous_const

private def fixedSet (H : Subgroup (ComplexGL n × W)) : Set (ComplexGL n) :=
  {g | (g, (1 : W)) ∈ H ∧ ∀ v ∈ H, v.1 * g = g * v.1}

private theorem fixedMap (h : ConjAct.toConjAct (x, (1 : W)) • H = K) :
    Set.MapsTo (MulAut.conj x) (fixedCenterComponent H) (fixedCenterComponent K) := by
  have ho : 1 ∈ fixedSet H := ⟨H.one_mem, fun v _ => by simp⟩
  have hs : MulAut.conj x '' fixedSet H ⊆ fixedSet K := by
    rintro _ ⟨g, ⟨hg, hc⟩, rfl⟩
    refine ⟨(dualMem h g).mpr hg, ?_⟩
    intro y hy
    obtain ⟨⟨v, w⟩, rfl⟩ := (MulAut.conj (x, (1 : W))).surjective y
    have e : v * g = g * v := hc _ ((conjMem h _).mp hy)
    rw [conjPair]
    exact (map_mul (MulAut.conj x) v g).symm.trans ((congrArg _ e).trans (map_mul _ g v))
  have hc := (conjContinuous x).continuousOn.mapsTo_connectedComponentIn ho
  rw [map_one] at hc
  exact fun _ hg => connectedComponentIn_mono 1 hs (hc hg)

theorem fixedCenter_image (h : ConjAct.toConjAct (x, (1 : W)) • H = K) :
    fixedCenterComponent K = MulAut.conj x '' fixedCenterComponent H := by
  have hi : ConjAct.toConjAct (x⁻¹, (1 : W)) • K = H := by
    rw [show (x⁻¹, (1 : W)) = (x, (1 : W))⁻¹ by simp, map_inv, ← h, inv_smul_smul]
  refine Set.Subset.antisymm ?_ (Set.image_subset_iff.mpr (fixedMap h))
  intro y hy
  exact ⟨_, fixedMap hi hy, by rw [map_inv, MulAut.apply_inv_self]⟩

private theorem commMem (h : ConjAct.toConjAct (x, (1 : W)) • H = K) (g : ComplexGL n) :
    MulAut.conj x g ∈ Subgroup.centralizer (fixedCenterComponent K) ↔
      g ∈ Subgroup.centralizer (fixedCenterComponent H) := by
  rw [fixedCenter_image h, Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro hc y hy
    apply (MulAut.conj x).injective
    rw [map_mul, map_mul, hc _ ⟨y, hy, rfl⟩]
  · rintro hc _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, hc y hy]

private theorem dualImage (h : ConjAct.toConjAct (x, (1 : W)) • H = K) :
    {g | (g, (1 : W)) ∈ K} = MulAut.conj x '' {g | (g, (1 : W)) ∈ H} := by
  ext y
  constructor
  · obtain ⟨v, rfl⟩ := (MulAut.conj x).surjective y
    exact fun hy => ⟨v, (dualMem h v).mp hy, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact (dualMem h v).mpr hv

end Conjugation

variable [TopologicalSpace W] {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {E F : EndoscopicDatum L a} {x : ComplexGL L.n}

theorem ext_group {C D : DatumLevi E} (h : C.group = D.group) : C = D := by
  cases C; cases D; congr

/-- Transport along a conjugation of endoscopic subgroups. -/
def transport (h : ConjAct.toConjAct (x, (1 : W)) • E.group = F.group) (C : DatumLevi E) :
    DatumLevi F where
  group := ConjAct.toConjAct (x, (1 : W)) • C.group
  le := by
    intro y hy
    obtain ⟨z, rfl⟩ := (MulAut.conj (x, (1 : W))).surjective y
    exact (conjMem h z).mpr (C.le ((conjMem rfl z).mp hy))
  split := by
    obtain ⟨c, hc, hs⟩ := C.split
    refine ⟨(MulAut.conj (x, (1 : W))).toMonoidHom.comp c, ?_, ?_⟩
    · have he : (fun v : ComplexGL L.n × W => (MulAut.conj x v.1, v.2)) =
          MulAut.conj (x, (1 : W)) := funext fun v => (conjPair x v.1 v.2).symm
      have ht : Continuous (MulAut.conj (x, (1 : W))) := by
        rw [← he]
        exact ((conjContinuous x).comp continuous_fst).prodMk continuous_snd
      exact ht.comp hc
    · intro w
      exact ⟨Subgroup.smul_mem_pointwise_smul _ _ _ (hs w).1,
        (congrArg Prod.snd (conjPair x (c w).1 (c w).2)).trans (hs w).2⟩
  connected := by
    rw [dualImage (H := C.group) (x := x) rfl]
    exact C.connected.image _ (conjContinuous x).continuousOn
  dual := by
    intro y
    obtain ⟨z, rfl⟩ := (MulAut.conj x).surjective y
    rw [dualMem (H := C.group) (x := x) rfl, C.dual,
      commMem (H := C.group) (x := x) rfl]
    exact and_congr (dualMem h z).symm Iff.rfl

/-- Conjugation is a bijection of the sets of embedded Levis. -/
def transportEquiv (h : ConjAct.toConjAct (x, (1 : W)) • E.group = F.group) :
    DatumLevi E ≃ DatumLevi F where
  toFun := transport h
  invFun := transport (x := x⁻¹) (E := F) (F := E) (by
    rw [show (x⁻¹, (1 : W)) = (x, (1 : W))⁻¹ by simp, map_inv, ← h, inv_smul_smul])
  left_inv C := by
    apply ext_group
    simp only [transport, show (x⁻¹, (1 : W)) = (x, (1 : W))⁻¹ by simp,
      map_inv, inv_smul_smul]
  right_inv C := by
    apply ext_group
    simp only [transport, show (x⁻¹, (1 : W)) = (x, (1 : W))⁻¹ by simp,
      map_inv, smul_inv_smul]

variable {C : DatumLevi E} {D : DatumLevi F}

theorem reverse_conj (hx : x ∈ L.dual)
    (h : ConjAct.toConjAct (x, (1 : W)) • C.group = D.group) :
    ConjAct.toConjAct (x, (1 : W)) • C.reverseGroup = D.reverseGroup := by
  apply conjEq
  rintro ⟨g, w⟩
  have he := Subgroup.mem_normalizer_iff.mp (Subgroup.le_normalizer
    (show (x, (1 : W)) ∈ L.group from hx)) (g, w)
  change (g, w) ∈ L.group ↔ MulAut.conj (x, (1 : W)) (g, w) ∈ L.group at he
  rw [conjPair] at he ⊢
  exact and_congr he.symm (commMem h g)

theorem reverse_injective (E : EndoscopicDatum L a) :
    Function.Injective (reverseGroup (E := E)) := by
  intro C D h
  apply ext_group
  rw [← C.reverse_intersection, ← D.reverse_intersection, h]

theorem space_injective (E : EndoscopicDatum L a) :
    Function.Injective (reverseSpace (E := E)) := by
  intro C D h
  apply reverse_injective E
  ext y
  have he := Set.ext_iff.mp h (y * (E.s, (1 : W)))
  rwa [C.reverse_space_iff, D.reverse_space_iff, mul_inv_cancel_right] at he

theorem center_mem_reverse (C : DatumLevi E) {z : ComplexGL L.n}
    (hz : z ∈ center L.toMatrixLGroup) : (z, (1 : W)) ∈ C.reverseGroup := by
  refine ⟨hz.1, Subgroup.mem_centralizer_iff.mpr ?_⟩
  intro g hg
  have he : g ∈ fixedSet C.group := connectedComponentIn_subset (fixedSet C.group) 1 hg
  exact Subgroup.mem_centralizer_iff.mp hz.2 g (E.le (C.le he.1))

theorem space_conj (hx : E.IsEquivalence F x)
    (h : ConjAct.toConjAct (x, (1 : W)) • C.group = D.group) :
    MulAut.conj (x, (1 : W)) '' C.reverseSpace = D.reverseSpace := by
  obtain ⟨z, hz, he⟩ := hx.2.2
  let f := MulAut.conj (x, (1 : W))
  have hs : f (E.s, (1 : W)) = (z, (1 : W)) * (F.s, (1 : W)) := by
    unfold f
    rw [conjPair, MulAut.conj_apply, he, Prod.mk_mul_mk, one_mul]
  have hm (v : ComplexGL L.n × W) : v ∈ C.reverseSpace ↔ f v ∈ D.reverseSpace := by
    rw [C.reverse_space_iff, D.reverse_space_iff, ← conjMem (reverse_conj hx.1 h)]
    change f (v * (E.s, (1 : W))⁻¹) ∈ D.reverseGroup ↔ _
    rw [map_mul, map_inv, hs, mul_inv_rev, ← mul_assoc,
      D.reverseGroup.mul_mem_cancel_right (D.reverseGroup.inv_mem (D.center_mem_reverse hz))]
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (hm v).mp hv
  · obtain ⟨v, rfl⟩ := f.surjective y
    exact fun hy => ⟨v, (hm v).mpr hy, rfl⟩

theorem reversePair_iff (C : DatumLevi E) :
    IsConnected {g | (g, (1 : W)) ∈ C.reverseGroup} ↔ ∃ P : LeviPair L a, C.IsReversePair P := by
  constructor
  · intro hc
    let M : LeviEmbedding L := ⟨C.reverseGroup, inf_le_left, hc, E.s, E.s_mem,
      (C.reverse hc).stable, (C.reverse hc).stable_inv⟩
    let P : LeviPair L a := ⟨M, C.restriction hc⟩
    refine ⟨P, rfl, ?_, rfl, rfl, rfl, C.restriction_elliptic hc⟩
    exact Set.ext fun v => (C.reverse_space_iff v).symm
  · rintro ⟨P, hp⟩
    rw [← hp.1]
    exact P.levi.connected

theorem pair_iff (hx : E.IsEquivalence F x) {P Q : LeviPair L a}
    (hp : C.IsReversePair P) (hq : D.IsReversePair Q) :
    ConjAct.toConjAct (x, (1 : W)) • C.group = D.group ↔ P.IsEquivalence Q x := by
  constructor
  · intro h
    obtain ⟨z, hz, he⟩ := hx.2.2
    refine ⟨hx.1, ?_, ?_, z, ?_, ?_⟩
    · apply conjEq
      intro g
      change (MulAut.conj x g, (1 : W)) ∈ Q.levi.group ↔ (g, (1 : W)) ∈ P.levi.group
      rw [hp.1, hq.1]
      exact dualMem (reverse_conj hx.1 h) _
    · rw [hp.2.2.1, hq.2.2.1]
      exact h
    · refine ⟨?_, Subgroup.mem_centralizer_iff.mpr ?_⟩
      · change (z, (1 : W)) ∈ Q.levi.group
        rw [hq.1]
        exact D.center_mem_reverse hz
      · exact fun g hg => Subgroup.mem_centralizer_iff.mp hz.2 g (Q.levi.le hg)
    · rw [hp.2.2.2.1, hq.2.2.2.1, he]
  · intro h
    rw [← hp.2.2.1, ← hq.2.2.1]
    exact h.2.2.1

/-- Action on actual embedded subgroups, including those in one equivalence class. -/
def autAction (E : EndoscopicDatum L a) : E.aut →* Equiv.Perm (DatumLevi E) where
  toFun x := transportEquiv (x := x.val) x.property.2.1
  map_one' := by
    apply Equiv.ext
    intro C
    apply ext_group
    change ConjAct.toConjAct ((1 : ComplexGL L.n), (1 : W)) • C.group = C.group
    rw [show ((1 : ComplexGL L.n), (1 : W)) = 1 from rfl, map_one, one_smul]
  map_mul' x y := by
    apply Equiv.ext
    intro C
    apply ext_group
    change ConjAct.toConjAct (x.val * y.val, (1 : W)) • C.group =
      ConjAct.toConjAct (x.val, (1 : W)) • ConjAct.toConjAct (y.val, (1 : W)) • C.group
    rw [← mul_smul, ← map_mul, Prod.mk_mul_mk, one_mul]

theorem inner_action (x : E.aut) (hx : x.val ∈ E.outKernel) :
    ∃ y ∈ E.dual, ∀ C : DatumLevi E,
      (autAction E x C).group = ConjAct.toConjAct (y, (1 : W)) • C.group := by
  obtain ⟨_, y, hy, he⟩ := hx
  refine ⟨y, hy, ?_⟩
  intro C
  let D := transport (x := y) (E := E) (F := E) (E.dual_le_aut hy).2.1 C
  change (autAction E x C).group = D.group
  congr 1
  apply reverse_injective E
  have hf : fixedCenterComponent (autAction E x C).group = fixedCenterComponent D.group := by
    rw [fixedCenter_image (H := C.group) (x := x.val) (K := (autAction E x C).group) rfl,
      fixedCenter_image (H := C.group) (x := y) (K := D.group) rfl]
    apply Set.image_congr
    intro g hg
    have hc : g ∈ fixedSet C.group := connectedComponentIn_subset (fixedSet C.group) 1 hg
    exact he g (C.le hc.1)
  unfold reverseGroup
  rw [hf]

end DatumLevi

theorem leviTransport : LeviTransportStatement.{u} := by
  intro W _ _ L a E
  refine ⟨DatumLevi.reversePair_iff, ?_, ⟨DatumLevi.autAction E, fun _ _ => rfl,
    DatumLevi.inner_action⟩, ?_⟩
  · intro F x hx
    let t : DatumLevi E ≃ DatumLevi F :=
      DatumLevi.transportEquiv (x := x) hx.2.1
    refine ⟨t, ?_⟩
    intro C
    have h : ConjAct.toConjAct (x, (1 : W)) • C.group = (t C).group := rfl
    refine ⟨h.symm, DatumLevi.fixedCenter_image h, (DatumLevi.reverse_conj hx.1 h).symm,
      ?_, ?_⟩
    · intro D
      rw [DatumLevi.space_conj hx h]
      exact ⟨congrArg _, fun he => DatumLevi.space_injective F he⟩
    · intro D P Q hp hq
      rw [← DatumLevi.pair_iff hx hp hq, h]
      exact ⟨congrArg _, DatumLevi.ext_group⟩
  · intro P Q x hx y
    rw [LeviPair.mem_aut]
    refine ⟨fun hy => hx.symm.trans hy, fun hy => ?_⟩
    simpa using hx.trans hy

end Langlands.Endoscopy.MW
